# Links with the Jones polynomial of the unlink, one band away from the unknot

Status: an experiment, nothing is claimed here.

If a two-component link L is not the unlink, has the Jones polynomial of the unlink, and becomes the unknot by one coherent band, then the skein relation gives knots with Jones polynomial 1 that are not the unknot. `bands.cpp` runs through closed braids with such a band and compares their Jones polynomials at two random points of a prime field. A nonzero Alexander value proves that a hit is not the unlink; a hit with value zero is undecided. The program tests its representations at the start.

`run.sh SECONDS N DEPTH [N DEPTH ...]`: N strands, conjugating words up to length DEPTH.
