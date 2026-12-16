VERDICT: correct
REVIEWER: ga-cite-rings-referee-e
PROVER: ga-cite-rings

I rederived every step and found no gap. This review describes the text as revised on 2026-12-16; I read the revised statement and proof again in full. Nothing is required.

**Step 1, identity (L).** Checked line by line.
- The regular representation of `G/N_n` restricted to `A` is `[G : A N_n]` copies of `r_n`, so the `n`-th coordinate is `r_n(x)/|F_n|`. The `pi_n` are honest homomorphisms, so projections go to projections at every `n`.
- `A` is amenable, so `C*(A) = C*_r(A)`. Baum--Connes gives `y` on a proper `A`-complex with finitely many orbits of cells. `A n N_n` is normal in `A` and decreases to `1`, so it misses the finitely many classes of finite isotropy groups for large `n` and acts freely. `X/N` is a finite complex, because `N` has finite index.
- Assembly and restriction: the reason given in the proof is correct. In detail: the `C*(N)`-valued inner product on the module of a cycle is the conditional expectation `C*(A) -> C*(N)` applied to the `C*(A)`-valued one. The index is finite, so the norms are equivalent and the completions agree. The `C*(N)`-module is therefore the `C*(A)`-module tensored with `C*(A)` as a bimodule, with the same operator.
- `t_N(res x) = |F| t_A(x)` and `r_n = e o res` hold by direct matrix computation.
- `L^2`-index: Chatterji and Mislin (arXiv:1004.1350, Section 4, end) state it as `Index_G = Index` on all of `K_0(BG)`, for every countable `G`, with `Index_G` equal to the trace of the assembly map. This is the form needed: push `z` forward along the classifying map `X/N -> BN`. `X` need not be connected.
- "Large `n`" depends on `x`. That suffices: a class in `K_0(Q_w)` is determined by the germ along `w` of its sequence of traces, and equality of homomorphisms on `K_0(C*(A))` is checked one `x` at a time.
- Rationality of `t_A` for all amenable `A` is Lück's theorem (from search excerpts and Schafhauser's proof of his Theorem B; I did not read Lück's paper).

**Exact computation for (L)**, ranks by elimination over a prime field. `Z^2 x| Z/n`, `n = 2, 3, 4, 6`: 576 tests on idempotents of all characters of cyclic subgroups of order `n`, and on conjugate idempotents with larger support, no failure. Infinite dihedral group, 12 quotients: no failure. If `N` contains torsion, (L) fails (ranks 4 and 0 instead of 2), as it should. In `Z/2 wr Z` the product of `(1+a_0)/2` and `(1+a_3)/2` has the wrong rank in `Z/2 wr Z/3` (12, not 6) and the right one in `Z/2 wr Z/4` and `Z/2 wr Z/5`; so "large `n` depending on `x`" is needed. For `Z^2 x| Z/n` and `N = mZ^2`, (L) holds for every class, also those not from finite subgroups: both sides are `m^2` times the rank of the equivariant bundle.

**Step 2.** The hypotheses of Schafhauser, Corollary 5.4 (1), hold: `C*(G)` is separable, unital, nuclear and UCT (Tu), the trace is faithful and amenable, `Q` is simple AF with unique trace and divisible `K_0`. Restriction to a subgroup is correct, because `t_G` composed with the map from `K_0(C*(A))` is `t_A`.

**Step 3.** Correct. `pi^s` is exact on all subgroups in the class at once, which the graph argument needs.

**Steps 2, 3, 4, 5 of [P] under the weaker hypotheses.** Step 2 uses the class of `A` only through (E); its other inputs (nuclear, UCT, faithful trace, strict comparison) hold for amenable `A` with torsion, and Schafhauser's Proposition 4.3 uses only equal traces and equal maps on `K_0`. Step 3 is stated for amenable `A`; Popa's Theorem 4.3 with 4.2, 4°, and Kirchberg--Rørdam 3.3, 4.5 (iii), 4.6 apply, also for finite `A`. Steps 4 and 5 use only regularity and conjugacy on `A`; I redid both normal-form computations with `pi` in place of `pi^s`.

**Step 4.** The new homomorphism restricts to `W pi_1 W^*`, to `v pi_2 v^*`, or to `pi` itself, so exactness survives. A loop needs exactness on `A` and `f(A)` in one homomorphism, and a vertex with many edges needs one homomorphism for all of them; Steps 1 to 3 give both. The passage to countable graphs is a diagonal argument.

**Attempts to break the theorem.** None worked.
- The double of `BS(1,2)` over `Z` and the double of the Abels group over a central `Z` are not residually finite, and their vertex groups are amenable: no conflict.
- `V = Z[1/p]^n x| SL_n(Z[1/p])`, `n >= 3`, has (T), and `A = Z^n` is not closed. Every finite quotient of `V` has the same image of `Z[1/p]^n` and of `A`, so exact finite-dimensional models cannot separate the two copies. The proof avoids this: `v` commutes with `A` only asymptotically. For the clock matrix `c` of odd order `m`, the shift nearly commutes with `c` and nearly anticommutes with `c^((m+1)/2)`.
- A subgroup with (T) of the new group lies in a conjugate of a vertex group, so no new Kazhdan group appears.

**Statement, "More vertex groups".** Correct. A group that is MF with traces and has all its edge groups in the class `𝒜` has a homomorphism exact on them by Step 3, so it meets the condition of the paragraph; the condition is asked at both ends of every edge, and the edge groups are amenable.

**Statement, "What was known".** Each sentence agrees with its source: Elek--Szabó, Theorem 1, and Păunescu, Corollary 2.3 (amalgams); Ciobanu--Holt--Rees, Theorem 1.2 (graphs of groups); Schafhauser, Theorem 1.3 (amenable factors, normal edge group, reduced norms); Shulman, Theorem 19 in v3 (full C*-algebra, amalgams of amenable groups); Gao et al., Corollary 1.2 (doubles over separable subgroups). I read these statements in the papers, not the proofs.

**Earlier source.** Five web searches found none. The nearest are the papers just named. I know no much shorter proof.

**Not checked.** The proofs of the cited deep theorems, and the claim about the double over a group with property (T) in "The edge groups matter".

**Weakest point.** (L) carries the residually finite case. It rests on Baum--Connes for `A`, on assembly and restriction (argued in one sentence, correct) and on the `L^2`-index theorem for all of `K_0(BN)` (cited).
