"""Standard-library checks of archived evidence and rational inequalities."""
import unittest,math,csv
from certificate import F,certify
def load(p):
    with open('results/'+p+'.csv') as f:return list(csv.DictReader(f))
class Checks(unittest.TestCase):
    def test_dilation(self):
        for s,limit in [('1.911237','7.30'),('1.903240','7.24'),('1.222100','2.16')]:
            certify(F(s),F(s)+F(1,10**6),F(limit))
    def test_shapes(self):
        for v in load('shapes'):
            u=float(v['ratio'])
            if u>=1:self.assertLess(u*u-1,float(v['kappa']))
    def test_ci(self):
        v=load('convergence')
        self.assertEqual(len(v),24)
        self.assertLess(max(float(x['scf']) for x in v),1e-8)
        self.assertEqual(int(v[-1]['pairs']),164428)
        self.assertAlmostEqual(float(v[-1]['dipole_sum'])/float(v[-2]['dipole_sum']),1.,places=8)
    def test_fock(self):
        a=load('levels')
        self.assertEqual(a[0]['dominant'],'1')
        self.assertEqual([int(x['twice_J']) for x in a[:5]],[9,7,5,3,1])
        self.assertGreater(float(a[1]['energy']),400)
    def test_response(self):
        a=load('peaks')
        self.assertEqual(len(a),72)
        self.assertTrue(all(abs(float(v['k'])-31.3265306122449)>.2 for v in a if '2.5' in v['model']))
        self.assertLess(abs(float(a[-1]['k'])-float(a[-4]['k'])),.1)
    def test_graph(self):
        a=load('cascade')
        self.assertEqual(int(a[0]['active']),5440)
        self.assertEqual(int(a[-1]['steps']),10)
        self.assertEqual(float(a[-1]['mass']),0.)
        self.assertLess(float(load('graph_coherence')[1]['coherence']),.04)
    def test_rotation(self):
        for a in load('gain'):
            self.assertAlmostEqual(float(a['phase_gap']),math.pi/2,places=9)
            self.assertAlmostEqual(float(a['threshold']),-math.log(float(a['modulus'])))
    def test_renewal(self):
        self.assertAlmostEqual(float(load('renewal')[0]['local_k']),2*math.pi/math.log(2*.95162),places=5)
        for v in load('tracks'):
            self.assertTrue(0 <= float(v['resultant']) <=1)
if __name__=='__main__':unittest.main(verbosity=2)
