"""Vector plots from archived results only."""
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
plt.rcParams.update({'font.size':9,'axes.spines.top':False,'axes.spines.right':False,
 'axes.edgecolor':'#8c99a4','axes.titleweight':'bold','axes.titlesize':10,'axes.titlepad':10,
 'axes.labelcolor':'#263d53','text.color':'#193850','axes.axisbelow':True,
 'xtick.color':'#30465a','ytick.color':'#30465a','pdf.fonttype':42,'legend.frameon':False})
def read(p):
    with open("results/"+p+".csv") as f:return list(csv.DictReader(f))
def save(fig,name):
    fig.savefig(name+'.pdf',metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)
navy,sea,red='#254c71','#068377','#bb5128'
fig,(a,b)=plt.subplots(1,2,figsize=(7.2,3.0),layout='constrained')
d=read('windows')
for j,v in enumerate(d):
    lo,hi=[float(v[t]) for t in ('k_lo','k_hi')]
    a.plot([lo,hi],[1-j]*2,lw=7,color=[sea,navy][j],solid_capstyle='round')
    a.text((lo+hi)/2,1-j+.14,f'{lo:.2f} – {hi:.2f}',ha='center')
a.set(yticks=[0,1],yticklabels=['GW  7','Fe  11'],ylim=(-.45,1.55),xlim=(5,38),xlabel='Preferred log frequency',title='A   Disjoint mode windows')
a.grid(axis='x',alpha=.2)
r=read('mergers')
b.axhspan(9.5,10,color='#d1ebe7',label='GW acceptance band')
b.axhline(9.7,ls='--',color=sea,lw=1)
b.plot([float(v['mass_ratio']) for v in r],[float(v['k']) for v in r],'o-',color=navy,label='Twin remnants')
b.set(ylim=(5.2,10.5),xlabel='Parent mass ratio (larger / smaller)',ylabel='Implied log frequency',title='B   One merger step')
b.legend(loc='lower left',fontsize=8)
save(fig,'mechanisms')
fig,(a,b)=plt.subplots(1,2,figsize=(7.2,3.2),layout='constrained')
d=read('correlation');y=np.arange(len(d))[::-1]
for j,r in zip(y,d):
    v=float(r['p'])
    a.plot([float(r['MC_lo']),float(r['MC_hi'])],[j,j],color=navy,lw=2)
    a.plot(v,j,'o',ms=5,color=red if j==3 else sea)
    a.text(v+.012,j,f'{v:.4f}',va='center',fontsize=8)
a.set(yticks=y,yticklabels=['Poisson','0.035','0.070','0.140'],xlabel='Fixed-frequency tail fraction',ylabel='Log correlation length',title='A   Fe II at 9.7 after 31.33',xlim=(-.01,.24),ylim=(-.6,3.55))
a.grid(axis='x',alpha=.2)
d=read('gravity')[1:]
b.axvline(0,color='#778899',ls='--')
for j,r in enumerate(d):
    b.errorbar(float(r['delta_GW6']),j,xerr=float(r['paired_SE']),fmt='o',color=navy,capsize=3)
b.set(yticks=range(len(d)),yticklabels=['Same k','Fe / π','Doubling','GR step','Fe / 2','Fe / 3'],xlabel='Change in twice log score',title='B   GWTC-6 vs. frozen 9.7',ylim=(5.7,-.7))
b.grid(axis='x',alpha=.2)
save(fig,'discrimination')
