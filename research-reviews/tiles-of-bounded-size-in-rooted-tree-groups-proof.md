VERDICT: correct
REVIEWER: ga-trees-ref-8
PROVER: ga-trees

Read by hand, every step: tree.md and tree-proof.md as of 16 Dec 03:14/03:15.

**Lemma 1.** (a) is the coset decomposition. (b) holds for infinite K too: tcK is the disjoint union of the points tck, so the translates T·ck are disjoint and cover G.

**Lemma 2.** N = 0, m = 1 and steps of index 1 are all covered (index 1 falls under Case 1). In Case 2 each of the c pieces contains 1 after the shift, so |F'| <= m - c + 1 <= m - 1. This is the only place where the count drops, and it is right. The pieces g_jT_0 lie in different left cosets, so |T| = k|T_0| <= q·q^{m-2}. The subgroups need not be normal, and the proof does not use normality. Tests by hand: {0,1,3} in Z/8 gives {0,1,2,3}; {0,1,2,4} in Z/8 gives everything; {1,(123)} in S_3 with the chain of indices 3, 2 gives a transversal of the subgroup of order 2, which is a tile.

**Theorem.** The levels are finite because of the bound q. The parent of v_i is fixed by G_{i-1}, so the index is an orbit length, at most q. K is the kernel on the first L levels, hence normal, and F injects. For m = 1 one may take L = 0. Leaves and unequal numbers of children do no harm.

**Consequences.** 1: A is a finitely generated domain, so A/m is finite and Krull applies. The refinement to steps of size at most |κ| is by ideals, because A acts on m^n/m^{n+1} through κ. If A is a finite field the chain stops at 0. The action on columns is faithful. 2 and 3 are fine. The facts on the listed groups are standard; I checked the lamplighter and Grigorchuk cases directly and took Gruenberg, Magnus and Duchamp–Krob as cited.

**Weakest point.** Nothing in the proof. The remark on sharpness says too much, see below.

**Correction needed (wording, tree.md line 24).** "Sharp for the class" is shown only for q prime. For composite q it is false at m = 2. Let P < q be the largest prime up to q. All primes dividing |Q| are at most P, so the image of g = f^{-1}f' has an order divisible by some prime p <= P, and {1, g, ..., g^{p-1}} tiles the cyclic group it generates. It lifts to a tile of G with at most P < q elements. For q = 4 two elements need at most 3, not 4. Write "Sharp for every prime q".

**Outside reference (tree.md line 24).** The proof page for hyperbolic actions does give T = F ∪ {z_1, z_2}, that is m + 2 elements, in its Step 3, and free groups of rank at least 2 satisfy the hypotheses of that step.
