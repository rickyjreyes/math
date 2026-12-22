"""Retrospective model discrimination. Uses historical samples, never prospective data."""
from pathlib import Path
import csv,json,re
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.ndimage import gaussian_filter1d
from scipy.special import iv
from scipy.optimize import minimize
from scipy.sparse import csr_matrix
import sympy as sp

D=Path("inputs")
O=Path("results")
O.mkdir(exist_ok=True)
def read(s):return json.loads((D/(s+'.json')).read_text())
def table(s):
    with (D/(s+".csv")).open() as f:return list(csv.DictReader(f))
def save(s,data):
    with (O/(s+".json")).open("w") as f:json.dump(data,f,indent=2,allow_nan=False,default=float)
def rows(s,head,arr):
    with (O/(s+".csv")).open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(head.split());w.writerows(arr)
F=read('nist_summary')
G=read('gwtc_v4_frozen_structured_null')
A=F["best"]["k_best"]
B=G["fixed_mode"]["k"]
h=G['kde_bandwidth_frozen_from_v3']
tau=2*np.pi
NR=tau/np.log(2*.95162)
s,z,m,p=sp.symbols("s z m p",positive=True)
assert sp.simplify(sp.diff(sp.log(s**p),s)-p/s)==0
assert sp.simplify(((s*m*s*z)**sp.Rational(3,5)/(s*m+s*z)**sp.Rational(1,5))/(m*z)**sp.Rational(3,5)*(m+z)**sp.Rational(1,5)-s)==0
assert sp.simplify(sp.diff((z**2-m**2)**2,z,2).subs(z,m)-8*m*m)==0
ci=table('peak_confidence_intervals')[0]
lo,hi=map(float,(ci['ci_lo'],ci['ci_hi']))
summary=dict(kA=A,kG=B,ratio=A/B,ratio_at_fixed_G=[lo/B,hi/B],lambdaA=np.exp(tau/A),
 lambdaG=np.exp(tau/B),pi_transfer=A/np.pi,pi_interval=[lo/np.pi,hi/np.pi],
 target_retention=np.exp(tau/B)/2,nr_k=NR,nr_range=[tau/np.log(2*r) for r in [.95164,.95160]],
 nr_ratio=A/NR,counts=[F['delta_ell']*A/tau,G["n_equiv_over_training_span"]])
# Conditional Fe II line probabilities. All masks keep the original log window.
spec=table('nist_binned_spectrum')
x,y,el,eh,base=np.array([list(map(float,r.values())) for r in spec]).T
edges=np.r_[el,eh[-1]]
def hist(a,w=None):return np.histogram(np.log(a),edges,weights=w)[0].astype(float)
raw=[{k:v.strip('="') for k,v in r.items()} for r in table("Fe_lines") if r["sp_num"]=="2"]
by={}
for r in raw:
    key=float(r["wn(cm-1)"])
    if key not in by or r['line_ref']=="L18349c139":by[key]=r
rr=list(by.values());wn=np.array(list(by))
assert len(wn)==9447 and np.array_equal(hist(wn),y)
def col(k):return np.array([r[k] for r in rr])
def jj(k):return np.array([float(Fraction(v)) for v in col(k)])
ei,ek=col("Ei(cm-1)").astype(float),col("Ek(cm-1)").astype(float)
dom=col("line_ref")=="L18349c139"
good=(np.abs(jj("J_k")-jj("J_i"))<=1)&(np.char.endswith(col("term_i"),"*")!=np.char.endswith(col("term_k"),"*"))
def mult(v):
    m=re.search('[0-9]+(?=[A-Z])',v)
    return int(m.group()) if m else -1
spin=np.array([mult(t) for t in col('term_i')])
spin2=np.array([mult(t) for t in col('term_k')])
ls=(spin==spin2)&(spin>0)
groups=Counter((r['conf_i'],r['term_i'],r['conf_k'],r['term_k']) for r in rr)
mp=np.array([1/groups[r['conf_i'],r['term_i'],r['conf_k'],r['term_k']] for r in rr])
summary.update(lines=len(raw),dominant=int(dom.sum()),multiplets=len(groups),gap_median=float(np.median(abs(ek-ei-wn))),
 gap_p99=float(np.quantile(abs(ek-ei-wn),.99)),e1_compatible=int(good.sum()),same_spin_e1=int((good&ls).sum()))
# Conditional bipartite null, exact margins by iterative proportional fitting.
# Preserve lower and upper level degrees in proxy E1 subsets, enforce gap window and J/parity.
def graph(mask,spin_rule):
    def levels(e,j,par,spin):
        labels=list(zip(e,j,par,spin))
        lv,ind,n=np.unique(np.array(labels)[mask],axis=0,return_inverse=True,return_counts=True)
        return (*lv.T,n)
    l,j,r,u,a=levels(ei,jj('J_i'),np.char.endswith(col('term_i'),'*'),spin)
    t,k,v,w,b=levels(ek,jj('J_k'),np.char.endswith(col('term_k'),'*'),spin2)
    diff=t[None,:]-l[:,None]
    ok=(np.abs(j[:,None]-k)<=1)&(r[:,None]!=v)&(diff>=np.exp(edges[0]))&(diff<=np.exp(edges[-1]))
    if spin_rule:ok&=u[:,None]==w
    ii,jj2=np.where(ok)
    M=csr_matrix(ok.astype(float));N=M.T.tocsr()
    d=np.ones(len(b))
    for _ in range(1000):
        c=a/(M@d);d=b/(N@c)
        if np.max(abs(c*(M@d)-a))<1e-7:break
    assert np.max(abs(c*(M@d)-a))<1e-4
    return hist(diff[ii,jj2],c[ii]*d[jj2]),len(ii)
def poisson(Y,ks,baseline):
    T=np.column_stack([np.ones(len(x)),x-x.mean()]+[f(k*x) for k in ks for f in (np.cos,np.sin)])
    co=np.zeros(T.shape[1]);co[0]=np.log(Y.sum()/baseline.sum())
    for _ in range(80):
        mu=baseline*np.exp(T@co)
        d=np.linalg.solve(T.T@(mu[:,None]*T),T.T@(Y-mu))
        co+=d
        if np.max(abs(d))<1e-11:break
    assert np.max(abs(d))<1e-8
    mu=baseline*np.exp(T@co)
    return 2*(Y@np.log(mu)-mu.sum()),co
lines=[]
models={}
for label,mask,weight in [('full',wn>0,None),('dominant',dom,None),('remaining',~dom,None),('multiplet_equal',wn>0,mp),('dipole',good,None),('LS',good&ls,None)]:
    Y=hist(wn[mask],weight)
    smooth=np.maximum(gaussian_filter1d(Y,6.,mode="nearest"),1e-10)
    models[label]=(Y,smooth)
    if label in ('dipole','LS'):
        bg,nn=graph(mask,label=='LS')
        summary[label+'_allowed_edges']=nn
        models[label+'_graph']=(Y,np.maximum(bg,1e-10))
for label,(Y,bg) in models.items():
    l0=poisson(Y,[],bg)[0]
    a=poisson(Y,[A],bg)[0];b=poisson(Y,[B],bg)[0]
    ab,c=poisson(Y,[A,B],bg)
    lines.append([label,Y.sum(),a-l0,b-l0,ab-b,ab-a,*[z for i in (2,4) for z in (np.hypot(*c[i:i+2]),np.arctan2(-c[i+1],c[i]))]])
assert abs(lines[0][2]-F['best']['deltaD'])<1e-5
rows("atomic","sample N gain_A gain_G gain_A_given_G gain_G_given_A amp_A phase_plus_A amp_G phase_plus_G",lines)
# Evaluate a training-fitted harmonic tilt against untouched historical splits.
# Gaussian KDE moments by the characteristic function, Bessel tail through order 32.
split={r['event_name']:r['split'] for r in table('gwtc_holdout_manifest')}
events=[r for r in table('gwtc_events_clean') if r['is_primary_entry']=='True' and r['M_chirp']]
tr,ho=[np.log([float(r['M_chirp']) for r in events if split.get(r['commonName'])==g]) for g in ('train','holdout')]
future=read('gwtc6_included_events')
va=np.log(future['M_chirp'])
assert (len(tr),len(ho),len(va))==(173,104,67)
def logz(k,c):
    m=np.arange(1,33)
    a=np.linalg.norm(c);phase=np.arctan2(c[1],c[0])
    return np.log(iv(0,a)+2*np.sum(iv(m,a)*np.exp(-.5*(h*k*m)**2)*np.cos(np.outer(m,k*tr-phase)).mean(axis=1)))
def score(X,k,c):
    return 2*(c@np.array([np.cos(k*X),np.sin(k*X)])-logz(k,c))
gw=[]
for label,k in [('frozen',B),('same',A),('pi',A/np.pi),('double',tau/np.log(2)),('NR',NR),('factor_two',A/2),('third',A/3)]:
    if label=='frozen':c=np.array([G['fixed_mode'][v] for v in ['a_cos','b_sin']])
    else:
        fit=minimize(lambda c:-score(tr,k,c).sum(),[0.,0.],method="BFGS")
        assert np.linalg.norm(fit.jac)<1e-4
        c=fit.x
    g=[score(v,k,c) for v in [tr,ho,va]]
    if label=='frozen':ref=g
    diff=g[-1]-ref[-1]
    gw.append([label,k,*c,*[v.sum() for v in g],diff.sum(),diff.std(ddof=1)*np.sqrt(len(va))])
assert abs(gw[0][6]-read('future_result_GWTC-6.0')['statistic_2loglr'])<1e-6
rows("gravity","model k cos sin training GW5 GW6 delta_GW6 paired_SE",gw)
save("summary",summary)
