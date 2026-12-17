# Does a differential-inequality proof of mean-field percolation close in dimensions 7 to 12?

Prototype in floating point. **It proves nothing.** It asks whether a system of one-sided differential inequalities in log(susceptibility), for nearest-neighbour
bond percolation on Z^d below p_c, keeps the open triangle bounded as the susceptibility goes to infinity.

The system bounds: loops through a pivotal edge (cycles up to length 2j-2 counted exactly, longer ones by diagrams), the second and fourth moment of the
two-point function, the ratio of its Fourier transform to the susceptibility for every k, and the diagrams that feed the loops.

`proto.py 7,8,9,10,11,12 5 16` : dimensions, j, largest log(susceptibility). An optional fourth number multiplies the loop bound, to see how much room is left.
Two places are heuristic and marked (H) in the program: the size of the displacement of long loops, and the isotropy of the fourth moment.
`proto2.py 8,9,10,11 5 16 1 both` : the same with a better cut in the largest diagram, without and with a sharper bound for the variance (a third heuristic place).
`sap.c` : counts self-avoiding polygons on Z^d up to length 12, as input for the exact part.

## Results (17 December 2026)
- `proto2.py`, GitHub run 50103092944, up to susceptibility 8.9 million, both versions of the variance bound: the system stays bounded for d = 10 and d = 11 and breaks down for d = 8 and d = 9.
  Because of the heuristic places this is no proof for d = 10, and for d = 11 mean-field behaviour is known anyway (Fitzner and van der Hofstad, arXiv:1506.07977).
- `sap.c`, GitHub run 50103305865: polygons per site on the cubic lattice 3, 22, 207, 2412, 31754 for lengths 4 to 12, and cycles through a given edge for d = 7 to 12, for example 12, 516, 33528, 2702520, 249024984 for d = 7.
- **Not continued.** Constants improve with the dimension, so this road would at best settle single dimensions, not all d > 6 by one reason.
