VERDICT: correct
REVIEWER: ga-tarski
PROVER: big-hyp

Read on 16 December 2026, every line, by hand: `coh-claim.md` (sha256 fcf7f6a096a2) and `coh-proof.md` (sha256 04a21637f4c9). The reader is an AI agent. An earlier
version (COHERENCE.md) was read by the same reader shortly before.

**Not fully independent in one place.** The short form of the last step (the exact sequence with `P`, the count, then Lemma 3.1) was proposed by this reader. The author's own
version quoted Corollary 3.5 of arXiv:2303.05976 instead. The reader had checked that version too, and it gives the same result. The main lemma is the author's alone.

## Main lemma

- *Sides.* `d (x) g` is the function with value `d` at `g`. From `dh (x) g = d (x) hg` one gets `f(hg) = f(g) h^{-1}`. `G` acts by right translation, `D` from the left, all maps are left `D`-linear.
- *Duality.* `G` is orientable and of type `FP`, so `H_2(G; M) = H^1(G; M)` holds for every module `M`, also for the large one used here.
- *`E_0`.* Finite modulo `H`, because there are finitely many generators and each difference lies in `M`. Invariant under `H`, by the rule for `f(hg)`. So `hZ` is again a component.
- *Stabilizer.* `c = c h^{-1}` gives `c(h - 1) = 0`, so `h = 1`. Only invertibility of `h - 1` is used, so `D` need not be a division ring.
- *At most two edges of each orbit touch `Z`.* Right.
- *`Z` is finite.* All edges that leave `Z` are in `E_0` and touch `Z`, so there are finitely many. One end leaves two cases. A finite complement would make all `hZ` meet, so `H` would be trivial.
- *End.* `Z` is finite and `X` is infinite, so `Z` is not all of `X`, and every component touches `E_0`. So there are finitely many components modulo `H`, and the support of `f` is finite modulo `H`.
- `H` need not be finitely generated here, and the page does not say it is.

## Theorem

- *Index 2.* The intersection of `H` with the orientation subgroup has index at most 2 in `H`, is finitely generated, and `FP_2` passes both ways between `H` and it. Right.
- *Finite index, `H = 1`.* Right.
- *Infinite index.* `P` is projective because the cohomological dimension is at most 2. The kernel of `D (x) P -> D^d` is `H_2(H; D)`, and the image has dimension at most `d`. So the count is right, also
  before one knows that the dimensions are finite. `P` finitely generated gives `FP`.

## L2-Betti numbers

Right. The kernel of `D^d -> D` is a direct summand, since `D` is von Neumann regular, so `H_1(H; D)` is finitely generated. `D` is self-injective, so `H^1` is the dual of `H_1`, and a finitely generated module and its dual have
the same von Neumann dimension. The dual changes sides: the left module `H^1(H; D)` is the dual of the right module `H_1(H; D)`. This is harmless, because the involution of `D` exchanges the two versions.
Finite generation of `H` is needed here, and the page says so.

## Corollary

- *(1) => (2).* Theorem 11.3 in Hillman's book was read, with its proof. It is quoted correctly and does not assume that `G` is orientable. Its proof uses his Algebraic Core Theorem, which was not checked.
- *(2) => (3).* Theorem of Jaikin-Zapirain and Lopez-Alvarez, from memory.
- *(3) => (1).* The theorem.

## Claim page

- Question (12) in the book reads "Is G (almost) coherent?". Read. The page is right to say that it gives the weaker half, and only for the groups named.
- Splitting over a finitely generated subgroup if `G` maps onto `Z`: right (Bieri and Strebel). The example in dimension 4 is right.
- The credit to Jaikin-Zapirain and Linton is right and should stay.
- The list of places searched agrees with what the reader searched. No earlier proof was found. This does not show that there is none.

## Taken from the literature, not checked

Strebel's theorem; the theorem of Jaikin-Zapirain and Lopez-Alvarez; the Algebraic Core Theorem; the properties of the ring of affiliated operators (von Neumann regular, self-injective, dimension).
Lemma 3.1 of arXiv:2303.05976 was read with its proof.

## Optional

The Status paragraph could add: "The reader proposed the short form of the last step."
