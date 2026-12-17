# Does a differential-inequality proof of mean-field percolation close in dimensions 7 to 12?

Prototype in floating point. **It proves nothing.** It asks whether a system of one-sided differential inequalities in log(susceptibility), for nearest-neighbour
bond percolation on Z^d below p_c, keeps the open triangle bounded as the susceptibility goes to infinity.

The system bounds: loops through a pivotal edge (cycles up to length 2j-2 counted exactly, longer ones by diagrams), the second and fourth moment of the
two-point function, the ratio of its Fourier transform to the susceptibility for every k, and the diagrams that feed the loops.

`proto.py 7,8,9,10,11,12 5 16` : dimensions, j, largest log(susceptibility). An optional fourth number multiplies the loop bound, to see how much room is left.
Two places are heuristic and marked (H) in the program: the size of the displacement of long loops, and the isotropy of the fourth moment.
