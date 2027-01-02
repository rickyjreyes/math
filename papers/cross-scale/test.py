"""Independent consistency checks using only archived artifacts and Python."""
import csv,json,math,unittest
def records(n):
    with open('results/'+n+'.csv') as f:return list(csv.DictReader(f))
s=json.load(open('results/summary.json'))
class Test(unittest.TestCase):
    def test_conversion(self):
        for v in 'AG':
            self.assertAlmostEqual(s['k'+v]*math.log(s['lambda'+v]),2*math.pi)
        self.assertAlmostEqual(s['ratio'],s['kA']/s['kG'])
    def test_windows(self):
        a,b=records('windows')
        self.assertGreater(float(a['k_lo']),float(b['k_hi']))
        for r in (a,b):
            self.assertGreater(abs(float(r['cycles'])-float(r['n'])),.1)
    def test_line_integrity(self):
        full,top,rest,*_=records('atomic')
        self.assertEqual(float(top['N'])+float(rest['N']),9447)
        self.assertAlmostEqual(float(full['gain_A']),315.72766060372885,places=6)
        for r in records('atomic'):
            self.assertAlmostEqual(float(r['gain_A'])+float(r['gain_G_given_A']),
                                   float(r['gain_G'])+float(r['gain_A_given_G']))
    def test_monte_carlo(self):
        for r in records('correlation'):
            self.assertAlmostEqual(float(r['p']),(int(r['exceed'])+1)/(int(r['N'])+1))
        self.assertGreater(float(records('correlation')[2]['MC_lo']),.1)
    def test_predictive(self):
        r=records('gravity')
        self.assertAlmostEqual(float(r[0]['GW6']),5.501922928433937,delta=1e-6)
        for j in r:
            self.assertAlmostEqual(float(j['GW6'])-float(r[0]['GW6']),float(j['delta_GW6']))
    def test_nr(self):
        for r in records('mergers'):
            q=float(r['mass_ratio'])
            mc=q**.6/(q+1)**.2
            self.assertAlmostEqual(float(r['step']),float(r['retained'])*(1+q)/2**.2/mc)
        self.assertTrue(9.5<s['nr_k']<10)
        self.assertLess(float(records('mergers')[1]['k']),9.5)
    def test_coherence(self):
        for r in records('coherence'):
            self.assertTrue(0<float(r['modulus'])<=1)
            self.assertAlmostEqual(float(r['modulus'])**5,float(r['modulus5']))
    def test_boundaries(self):
        data=records('boundary')
        for r in data:
            if r['n']=='256':self.assertLess(float(r['error']),.001)
        for r in records('pde'):
            self.assertLess(float(r['intensity_sd']),1e-6)
            self.assertGreater(float(r['fraction']),.999)
            self.assertAlmostEqual(float(r['k']),float(r['index'])/float(r['cycles']))
if __name__=='__main__':unittest.main(verbosity=2)
