# Pin test for cycle weights below two

**Status: a search on tiny cases. It proves nothing.**

A random permutation `pi` of a finite set `V` is a product of independent transpositions, each used with its own probability (and not used otherwise).
Some points of `V` are pins: `J = T u E`. For a pin `i` let `sigma(i)` be the next pin on the cycle of `i`. A cycle without pins has weight `theta`.

For `theta = 2` the random set `sigma(T)` is negatively dependent: `P(T in sigma(T)) <= prod_{j in T} P(j in sigma(T))`. This is the "simultaneous pin test"
in Section 3 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (24 September 2026); the proof uses stable polynomials and the weight 2.

Question: does the same hold for `theta = 1`, perhaps with a constant factor `C^|T|`? For `theta = 1` the transpositions are simply independent. This is the
random stirring (interchange) process, for which Balint Toth asked whether infinite cycles exist on `Z^d`, `d >= 3`, at large times.

- `pintest.c`: exact laws on the symmetric group (`n <= 7`), hill climbing over words of transpositions and their probabilities.
  `rho` is the left side divided by the right side; `kap` is the `|T|`-th root of the left side divided by the mean of the factors on the right.
- `run.sh`: compiles it and runs the cases.
