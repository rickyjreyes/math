import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from pathlib import Path
mpl.rcParams.update({'font.size':9,'axes.spines.top':False,'axes.spines.right':False,
    'axes.edgecolor':'#91a1ae','axes.labelcolor':'#172f43','text.color':'#172f43',
    'xtick.color':'#31495d','ytick.color':'#31495d','pdf.fonttype':42,
    'axes.titlesize':10,'axes.titleweight':'bold','legend.fontsize':8,
    'legend.frameon':False,'axes.grid':True,'grid.alpha':.17,'axes.axisbelow':True})
navy,teal,rust='#183858','#00867a','#b84425'
def data(name):return np.genfromtxt('results/'+name+'.csv',delimiter=',',names=True)
def canvas():return plt.subplots(1,2,figsize=(7.1,2.86),layout='constrained')
def save(fig,name):
    fig.savefig('figures/'+name+'.pdf',metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)
fig,(a,b)=canvas()
t=np.linspace(0,1,401);z=t*(1-t)
w=z**2/((1-t)**2+t**2)**2
a.plot(t,3*z*z,color=navy,label='Straight segment')
a.plot(t,w/(1+2*w),color=teal,label='Radially optimized')
a.set(title='A   Two-mode paths',xlabel='Mixing parameter',ylabel='Normalized excess',ylim=(-.005,.235))
a.legend(loc='upper left',ncol=1,handlelength=1.2,borderpad=.1)
a.set_ylim(-.005,.255)
s=data('string');s=s[s['images']==121]
b.plot(s['delta'],1000*s['slope'],'o-',lw=1.4,ms=4,color=teal,label='Relaxed string')
b.axhline(1000/864,ls='--',color=navy,label='Limit 1000 / 864')
b.set(title='B   First correction near onset',xlabel=r'$\delta$  (log scale)',ylabel=r'$10^3(1/6 - F_{\rm peak})/\delta$',xscale='log')
b.legend(loc='lower left')
save(fig,'onset')
fig,(a,b)=canvas()
for r,label,color in [(data('tetra'),'Mixed tetrahedral FEM',navy),(data('fine3'),'Fourier collocation',teal)]:
    if 'delta' in r.dtype.names:r=r[r['delta']==1]
    a.plot(1/r['n'],r['node' if 'node' in r.dtype.names else 'scaled_energy'],'o-',lw=1.4,ms=4,label=label,color=color)
a.axhline(.165,ls='--',lw=1.3,color=rust,label='Reversal lower bound')
a.set(title='A   Point constraint in 3D',xlabel='Inverse resolution  1 / n',ylabel='Normalized excess',ylim=(.158,.177))
a.legend(loc='upper left',handlelength=1.5)
r=data('capacity4')
b.loglog(r['log_ratio'],r['excess'],'o-',color=teal,label='Radial quadrature',ms=4)
b.loglog(r['log_ratio'],129.35/r['log_ratio'],'--',color=navy,label=r'$129.35/R$ guide')
b.set(title='B   Logarithmic cutoff in 4D',xlabel=r'$R=\log(r_{\rm out}/r_{\rm in})$',ylabel='Total excess')
b.legend()
save(fig,'capacity')
fig,(a,b)=canvas()
s=data('flow')
for d,c in zip([1,2,3],[navy,teal,rust]):
    r=s[s['d']==d]
    a.loglog(r['steps'],r['rms_error'],'o-',lw=1.3,ms=4,color=c,label=str(d)+'D')
a.set(title='A   Time refinement',xlabel='Steps to time 0.5',ylabel='RMS error vs. 512 steps')
a.legend()
r=data('nodes')[18:28]  # The dedicated length sweep, in seed pairs.
for i,c,label in [(0,navy,'Odd start'),(1,teal,'Local hole start')]:
    sub=r[i::2]
    b.plot(sub['L'],sub['absolute_energy'],'o-',lw=1.4,ms=4,color=c,label=label)
b.set(title='B   Box length and initialization',xlabel=r'Length in units of $2\pi$',ylabel='Total point-constrained cost',ylim=(0,18))
b.legend()
save(fig,'refinement')
