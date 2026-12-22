from pathlib import Path
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
import csv
O=Path("results")
def load(p):return np.genfromtxt(O/(p+'.csv'),delimiter=',',names=True,dtype=None,encoding='utf-8')
navy,sea,red,gray='#173754','#067f76','#b34c24','#617387'
plt.rcParams.update({'font.size':8.8,'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':'#8c99a4',
 'text.color':navy,'xtick.color':navy,'ytick.color':navy,'axes.labelcolor':navy,'axes.titleweight':'bold',
 'axes.titlesize':10,'axes.axisbelow':True,'axes.titlepad':10,'legend.frameon':False,'pdf.fonttype':42})
def export(fig,p):
    fig.savefig(p+'.pdf',metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)
obs=load('observed')
K=obs['k']
ref=K[np.argmax(obs['gain'])]
fig,(a,b)=plt.subplots(1,2,figsize=(7.05,3.32),layout='constrained')
p=load('curves')
series=[('fock25_support','Pair support',navy),('fock25_weak','Square-root rate',sea),('fock25_photon','Photon proxy',red)]
for key,label,c in series:a.plot(K,p[key]/max(p[key]),label=label,color=c,lw=1.2)
a.plot(K,obs['gain']/max(obs['gain']),ls='--',color='black',lw=1.2,label='Fe II catalogue')
a.set(xlim=(0,80),ylim=(0,1.46),xlabel='Log frequency',ylabel='Gain / own maximum',title='A   Frozen-core calculation')
a.legend(loc='upper center',fontsize=7,ncol=2,columnspacing=.85,handlelength=1.6)
a.grid(axis='y',alpha=.21)
q=load('peaks')
for key,label,c in series:
    s=q[(q['response']==key.split('_')[-1]) & np.char.startswith(q['model'],'fock')]
    b.plot(np.arange(4),s['k'],color=c,marker='o',ms=4)
b.axhline(ref,color='black',ls='--',lw=1.2)
b.set(xticks=range(4),xticklabels=['20','10','5','2.5'],title='B   Radial resolution',ylabel='Selected log frequency',xlabel='Radial step (thousandths of a Bohr)')
b.grid(axis='y',alpha=.21)
export(fig,'atomic')
fig,(a,b)=plt.subplots(1,2,figsize=(7.05,3.05),layout='constrained')
g=load('graph_coherence')
for k,c in zip([ref,9.7],[navy,sea]):
    s=g[g['k']==k][:6]
    a.plot(s['n'],s['coherence'],'o-',ms=4,color=c,label=f'k = {k:.2f}')
a.plot(s['n'],s['survival'],'--',lw=1.3,color=red,label='Survival')
a.set(xticks=range(6),ylim=(0,1.06),xlabel='Consecutive photon steps',ylabel='Magnitude or probability',title='A   Recorded Fe II cascade')
a.legend(fontsize=8);a.grid(axis='y',alpha=.2)
g=load('tracks')
for name,v,c in [('adjacent',200,navy),('random',200,sea),('random',50,red)]:
    s=g[(g['pairing']==name)&(g['escape']==v)]
    b.plot(s['generation'],s['resultant'],'o-',ms=4,color=c,label=f'{name.capitalize()}, {v} km/s')
b.set(xticks=range(6),ylim=(0,1.06),xlabel='Binary generation',ylabel='Within-generation resultant',title='B   Chirp masses at k = 9.7')
b.legend(fontsize=7.7);b.grid(axis='y',alpha=.2)
export(fig,'transport')
