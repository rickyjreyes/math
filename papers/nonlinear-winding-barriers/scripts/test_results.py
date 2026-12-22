"""Regression tests for archived and regenerated data. Run after all three calculations."""
import csv, unittest, json
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
from math import isclose

def read(name):
    with open('results/'+name+'.csv') as f: return list(csv.DictReader(f))
class Checks(unittest.TestCase):
    def test_fourier(self):
        rows=read('spectral')
        self.assertEqual({int(v['d']) for v in rows},{1,2,3})
        for r in rows:
            for k in ['segment_error','ground_error','real_factor_error']: self.assertLess(float(r[k]),1e-12)
    def test_logistic(self):
        self.assertLess(max(float(v['error']) for v in read('logistic')),1e-8)
    def test_time(self):
        for d in '123':
            rows=[v for v in read('flow') if v['d']==d]
            for a,b in zip(rows,rows[1:]):
                self.assertGreater(float(a['rms_error'])/float(b['rms_error']),3.6)
            for v in rows:
                self.assertLess(float(v['winding_error']),1e-10)
                self.assertGreater(float(v['min_modulus']),.7)
                self.assertLess(float(v['max_increase']),1e-10)
                self.assertLess(float(v['max_edge_rad']),1.)
    def test_mesh(self):
        for s in ('hermite','fem','tetra'):
            r=read(s)
            self.assertLess(float(r[-1]['ground']),float(r[0]['ground'])/50)
            self.assertLess(abs(float(r[-1]['midpoint'])-3/16),.00005)
        self.assertLess(float(read('tetra')[-1]['node']),.165)
    def test_stationary(self):
        for name in ('nodes','fine3','tetra'):
            for v in read(name):
                self.assertLess(float(v['residual']),1e-6)
                self.assertLess(float(v['zero']),1e-10)
                self.assertEqual(v['converged'],'True')
        self.assertLess(min(float(v['scaled_energy']) for v in read('fine3')),.16)
    def test_different_starts(self):
        r=[v for v in read('nodes') if v['L']=='16']
        self.assertGreater(float(r[0]['absolute_energy']),10*float(r[1]['absolute_energy']))
    def test_string(self):
        rows=read('string')
        self.assertLess(abs(float(rows[-1]['slope'])-1/864),2e-7)
        for r in rows:
            self.assertLess(float(r['saddle_gradient']),1e-7)
            self.assertLess(float(r['max_normal_gradient']),.005)
            self.assertLess(float(r['max_energy']),1/6)
    def test_capacity(self):
        r=read('capacity4')
        self.assertLess(abs(float(r[-1]['product'])-float(r[-2]['product'])),.05)
        self.assertLess(float(r[-1]['excess']),.51)
    def test_transverse(self):
        rows=read('transverse')
        self.assertEqual({(int(v['d']),int(v['sign']),int(v['cutoff'])) for v in rows},
                         {(d,t,n) for d in (2,3) for t in (-1,1) for n in (3,5)})
        for v in rows:
            self.assertLess(float(v['change']),1e-10)
            self.assertLess(float(v['transverse']),1e-7)
            self.assertGreater(float(v['peak']),.165)
            self.assertLess(float(v['peak']),1/6)
            self.assertLess(float(v['normal']),.01)
    def test_witness(self):
        for name in ('small','competitor'):
            w=json.loads(Path('results/'+name+'.json').read_text())
            v=w['coefficients']; D=w['denominator']
            self.assertEqual(sum(a[-1] for a in v),0)
            self.assertEqual(len(set(tuple(a[:3]) for a in v)),len(v))
            # Independent squaring of u, using |u^2|^2 = |u|^4.
            p=defaultdict(int); total=0
            for i,j,k,a in v:
                total+=((i*i+4*j*j+4*k*k-1)**2-1)*a*a
                for x,y,z,b in v:p[i+x,j+y,k+z]+=a*b
            value=F(total,D**2)+F(1,2)+F(sum(a*a for a in p.values()),2*D**4)
            self.assertEqual(value,F(w['exact']))
            self.assertLess(value,F(33,200))
            if name=='small':
                B=10**20
                def pack(s):return sum(c*B**(81+s*(i+13*j+65*k)) for i,j,k,c in v)
                h=pack(1)*pack(-1)-D**2*B**162
                self.assertEqual((h*h+B**324//2)//B**324%B,
                  sum(a*a for a in p.values())-2*D**2*sum(a[-1]**2 for a in v)+D**4)
if __name__=='__main__': unittest.main(verbosity=2)
