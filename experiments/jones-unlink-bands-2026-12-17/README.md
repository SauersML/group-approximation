# Links with the Jones polynomial of the unlink, one band away from the unknot

Status: stopped on 17 December 2026 and not continued. Nothing is claimed here.

`bands.cpp` runs through closed braids that become the unknot by one coherent band and compares their Jones polynomials with that of the two-component unlink, at two random points of a prime field. A nonzero Alexander value, or a number of colourings by a conjugacy class C other than |C|^2, proves that a hit is not the unlink; all other hits are undecided. The program tests its representations at the start.

`run.sh SECONDS N DEPTH [N DEPTH ...]`: N strands, conjugating words up to length DEPTH.

## Finished searches (GitHub run 50139761813, self-tests passed)

| Strands | Length of the conjugating word, up to | Words tested | Jones polynomial of the unlink | Of these proved not to be the unlink |
|---|---|---|---|---|
| 3 | 10 | 944,776 | 73,470 | 0 |
| 4 | 8 | 3,142,672 | 280,652 | 0 |
| 5 | 6 | 1,124,768 | 219,514 | 0 |

No counterexample to the Jones conjecture was found. The table counts words, not links: the same link comes many times. The hits are undecided, so nothing follows about them or about the conjecture. A longer search was cancelled; it has no result.
