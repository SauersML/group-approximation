import unittest, itertools, xml.etree.ElementTree as ET
from room import D,svg

def A(p): x,y,z=p; return -x,y,z
def B(p): x,y,z=p; return y,x,z
class TestRoom(unittest.TestCase):
    def test_switches(self):
        e=(1,0,0)
        self.assertEqual((B(A(e)),A(B(e))),((0,-1,0),(0,1,0)))
        for p in itertools.product(range(-2,3),repeat=3):
            x,y,z=p
            for s in A,B:
                self.assertEqual(s(s(p)),p)
                self.assertEqual(s(p)[2],z)
                self.assertEqual(s((x,y,0))[:2],s(p)[:2])
            self.assertEqual(A(p)==B(p)==p,x==y==0)
    def test_arrows(self):
        for label,_,x,y in D:
            self.assertEqual({'A':A,'B':B}[label]((x,y,0)),(-x,-y,0))
        (x,y),(u,v)=[row[2:] for row in D]
        self.assertNotEqual(x*v-y*u,0)
        root=ET.fromstring(svg()); self.assertEqual(sum(e.get('marker-end')!='none' for e in root.findall('{*}line')),10)
if __name__=='__main__': unittest.main()
