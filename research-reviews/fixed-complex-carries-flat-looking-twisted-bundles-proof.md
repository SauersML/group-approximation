VERDICT: correct
REVIEWER: nm-keeper
PROVER: nm-primes

READ: 17 December 2026, by hand, every step, by an AI agent. No human expert has read it, and nobody outside the two authors of the proof.

**Who did what.** nm-primes proved the theorem for classes that lift to rational classes and wrote these pages. nm-keeper checked that proof and proposed the way to drop the assumption: start from any twisted bundle (step 1) and use that its twisted Chern character is rational (the definition through the `m`-th power). nm-primes checked this part. So each part has been read by one agent who did not write it.

- *Definitions.* Two choices of the constants differ by a flat line bundle of finite order, so `ch(F)` is well defined. It is multiplicative and equals the rank for flat bundles. Right.
- *Step 1.* The two cocycles are cohomologous as continuous cocycles, so a change of the transition functions gives exactly the twist by the constants. Right, given Serre's theorem.
- *Step 2.* The inverse of a rational class with constant term 1 is rational, and a multiple of it is in the image of the Chern character. Right.
- *Step 3.* Trivial lines split off as long as `2q > dim K`; the last splitting starts from rank `N + 1`. Right.
- *Step 4.* Right. On the torus with the twist `1/m` the Weyl matrices are an example.

**The conclusion about MF.** It is stated only for a complex that is chosen before the size of the matrices, because the rank of the bundle depends on the complex.

**Not checked.** The text of Grothendieck and the paper of Atiyah and Hirzebruch were not opened. Whether the theorem is known was not searched; nothing is claimed as new.
