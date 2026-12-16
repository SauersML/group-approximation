VERDICT: correct
REVIEWER: ga-quantum
PROVER: ga-open

This verdict is for the repaired pages of 16 December 2026. On the first reading it was "correct after repair": the theorem, its proof for every `m >= 5` and the example in dimension 5 were correct, but one item on the claim page ("Infinite dimension", point 1 below) had to be changed; points 2 to 6 were wording. I then read both pages again: all six points are repaired, and I agree with the new text.

## What I checked, by hand

**Section 1.** Framings: `pi_1 SO(m-2) -> pi_1 SO(m)` is an isomorphism for `m >= 5`, so one of the two framings extends the trivialization. Upside down the handles of `W` have index `m`, `m-1`, `m-2 >= 3`, so `pi_1(P) = pi_1(W) = G`. `M = P # k(S^1 x S^(m-2))`, and `W'` is parallelizable.

**Section 2.** The fibration, the parallelizability of `P_i` (stably parallelizable, homotopy dimension at most `m-2`), and `pi_1` of the frame bundle `= G x Z/2`. The action on `pi_1(M)`: fixed on `G` and on `t_j`, `j != i`; `t_i -> t_i g`, and every `g` occurs. Because `f_(i,g)` fixes `G`, `f_(i,g) f_(i,h)` sends `t_i` to `t_i g h`, so with this labelling it is a homomorphism. (For section 3 an antihomomorphism would do as well.)

**Section 3.** True for every symmetric monoidal functor on all oriented bordisms. Only duality of `Z(M)`, functoriality and Malcev's theorem are used, in every characteristic and without semisimplicity. Commutative rings: dualizable means finitely generated projective; the generators of `G` and their inverses have entries in a finitely generated subring `R_0`; a nonzero element of `R_0` survives in some finite quotient ring (Krull's theorem at a maximal ideal, whose residue field is finite). `N` and `N'` are chosen before `Z`, so one pair serves all theories.

**Section 4.** `Z(N_h) = Z(-W') Z(h) Z(W')`, so the value depends only on `Z(h)`. Van Kampen: `x` in `G` identifies the two copies of `G`, and `x = t_i` gives `g_i = 1`. This does not depend on the paths chosen for the `t_i`: if `r(t_i) = u_i`, the relation is `u_i = u_i g_i`.

**Section 5.** `f` acts trivially on `H_2(M)`; `j` is onto; the cokernel is `H_2(X)`; `H_2(N')` is free of rank `b_2(X) + k`. Spin: `g -> f_(i,g)^* s - s` is a homomorphism to a finite group, because `G` acts trivially on `H^1(M; Z/2)`. Smale's theorem is applied to the right class. Higman's group: `a_1 = 1` kills all generators; `d_2` of `X` has determinant -1, so `H_1(X) = H_2(X) = 0`; `S` is a homology sphere with group `G`. By machine: the only homomorphism from `G` to `S_4`, `A_5`, `S_5` or `A_6` is the trivial one.

**Claim page.** The other items under "Other values" and "Other dimensions" are right. In the sources I checked: "well-rounded" and the list of targets (arXiv:2601.20828); the proposition on Thompson's group `V` (arXiv:2206.10031); the theorem for dimension 5 and above, with pairs that are simply connected or have fundamental group `Z` (arXiv:2610.05480). The theorem of Kreck and Teichner I saw only as quoted in arXiv:2610.05480 (Theorem 3 there).

## Repaired before landing

The points as I sent them after the first reading; "proposal" and the quotations refer to that version.

1. **"Infinite dimension" (claim page).** If every component of a bordism must have a nonempty outgoing end, a closed manifold is not a bordism of the category and gets no number. So the theorem has no meaning there; it is not only that the proof says nothing. Also, "infinite-dimensional spaces are possible" has no example or reference, and the last sentence is true of infinite-dimensional spaces but does not show that such an action occurs in a field theory. Proposal: "If one allows only bordisms in which every component has a nonempty *incoming* end, infinite-dimensional spaces are possible: for an infinite set `Y` take `Z(M) = k[Y^(pi_0 M)]`. But closed manifolds then have no value, so the question does not arise." In this example a bordism `B` sends the map `y` on `pi_0` of the incoming end to the restriction of its extension to `pi_0(B)`, or to 0 if there is none; the extension is unique, because every component has an incoming end. For *outgoing* ends I know an example only in dimension 2 (`k[x]` with comultiplication 0).
2. **"Ordinary TQFTs" (Novey).** This is a technical term there: certain algebras `Z(S^(q-1) x K)` must be semisimple. Say so, since your theorem needs no such condition.
3. **"They can miss all the rest."** The theorem gives cases in which nothing beyond the finite quotients is seen. Theories can also see, for example, the image of the fundamental class in `H_m(F)` for finite `F`. Proposal: "The theorem says that there may be nothing else about `pi_1` that they see."
4. **Section 1, `r(t_i) = 1`.** This needs a choice: put the discs and the connecting paths into one ball of `P`. The proof does not depend on it, see section 4 above.
5. **Section 2, last step.** `f(b) = c^(-1) b` is shown in `P_i`, but is used in `P_i` without the disc `D_i'`. Add: "`dD_i'` is simply connected and `P_i` has dimension at least 4, so homotopy classes of paths from `D_i'` to the base point are the same with and without the interior of the disc."
6. **Extended theories.** "Each contains an oriented, non-extended one" holds for oriented and unoriented extended theories, not for framed or spin ones. One word is enough.

## What I did not check

The theorems of Palais and Cerf, Malcev, Smale, Higman, and Hempel with geometrization are taken from the literature. I did not search for earlier work and say nothing about novelty. I did not read the cited papers beyond the places named above. Theories on spin or framed bordisms are not claimed and I did not examine them.
