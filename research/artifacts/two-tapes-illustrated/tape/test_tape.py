import unittest
from itertools import combinations
from tape import moves, TRACK, cell, parts, PALE, STRONG

class Tape(unittest.TestCase):
    def test_trace(self):
        trace = list(moves(*TRACK))
        self.assertEqual(trace,[('1100','01'),('0','01101'),('1','01101'),('1101','01')])
        self.assertEqual([cell(x,y) for x,y in trace],[(12/16,1/4,1/16,1/4),(0,13/32,1/2,1/32),(1/2,13/32,1/2,1/32),(13/16,1/4,1/16,1/4)])

    def test_all_addresses_and_tails(self):
        for top in range(256):
            for spare in range(16):
                x,y=f'{top:08b}',f'{spare:04b}'
                _,a,b,end=list(moves(x,y))
                self.assertEqual(a,(x[3:],x[2::-1]+y))
                self.assertEqual(b,(f'{top^16:08b}'[3:],x[2::-1]+y))
                self.assertEqual(end,(f'{top^16:08b}',y))

    def test_partition_and_paint(self):
        for k in range(4):
            tiles=list(parts(k))
            self.assertEqual(len(tiles),16)
            self.assertEqual(sum(w*h for ((x,y,w,h),_) in tiles),1)
            for ((x,y,w,h),_),((u,v,a,b),_) in combinations(tiles,2):
                self.assertTrue(x+w<=u or u+a<=x or y+h<=v or v+b<=y)
            for i,((x,y,w,h),c) in enumerate(tiles):
                self.assertTrue(0<=x<=1-w and 0<=y<=1-h)
                self.assertEqual(c,(STRONG if i//2==6 else PALE)[i%2])
                if k in (0,3): self.assertEqual(x,(i^(k==3))/16)
                else: self.assertEqual(x,((i%2)^(k==2))/2)

if __name__=='__main__': unittest.main()
