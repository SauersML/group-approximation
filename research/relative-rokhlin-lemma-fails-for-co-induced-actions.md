---
rg: 2
id: relative-rokhlin-lemma-fails-for-co-induced-actions
kind: claim
title: A strongly ergodic action need not be weakly contained in the action co-induced from its restriction to a normal subgroup with quotient Z (a question of Kechris)
distinct_from:
  f2xf2-lacks-kechris-property-md: that is about weak containment in finite actions; this is about weak containment in co-induced actions.
  coinduced-coordinate-fourier-test-factorizes: that computes one Fourier coefficient of a labelling of a co-induced space; this shows that no labelling can imitate a given action.
---
All actions preserve a probability measure on a standard space without atoms. An action `a` of a countable group is *weakly contained* in an action `b` if each finite measurable partition of the space of `a` can be imitated in the space of `b`: for finitely many group elements and every `ε > 0` there is a partition there with the same joint distribution of translates, up to `ε`.

Let `Γ` be a subgroup of `Δ`, and let `a` be an action of `Δ` on `X`. Restrict `a` to `Γ`, and then co-induce to `Δ`. The result `CInd(a|Γ)` is an action of `Δ` on `X^{Δ/Γ}`: the group permutes the coordinates and moves them by `a`.

**Theorem.** Let `n >= 3`, let `A` be a countable group, `Δ = SL_n(Z) × A` and `Γ = SL_n(Z)`. Let `a` be the action of `Δ` on the torus `T^n` in which `SL_n(Z)` acts by automorphisms and `A` acts trivially.
1. `a` is weakly contained in `CInd(a|Γ)` if and only if `A` is locally finite, that is, each finitely generated subgroup of `A` is finite.
2. If `A` is not locally finite, there is also an essentially free ergodic action `a'` of `Δ` that is not weakly contained in `CInd(a'|Γ)`: the product of `a` with the Bernoulli shift of `Δ` on `[0,1]^Δ`.

Both actions are strongly ergodic, since they are ergodic on `SL_n(Z)`, which has property (T). This cannot be avoided:

**Complement.** Let `Γ` be a normal subgroup of `Δ` with infinite amenable quotient. If the restriction `a|Γ` is not strongly ergodic, then `a` is weakly contained in `CInd(a|Γ)`. (Section 4 of the proof. The case where `a|Γ` is ergodic is due to Bowen and Tucker-Drob, with a theorem of Abért and Weiss.)

**The printed question.** P. Burton and A. Kechris, *Weak containment of measure preserving group actions*, arXiv:1611.07921v5, page 20, Problem 3.24, listed as open: "Let Γ ≤ ∆ and assume that the action of ∆ on ∆/Γ is amenable. Is it true that for any a ∈ A(∆, X, µ), a ≼ CIND^∆_Γ(a|Γ)?" It was first asked by A. Kechris, *Weak containment in the space of actions of a free group*, Israel J. Math. 189 (2012), 461-507, Problem A.4. (We read it in the two papers that quote it, not in the original.) **No.** As printed, the question allows finite index, and there a few lines suffice; the reviewer of this page found them (next paragraph). The theorem gives the answer for infinite index, where the question is a relative Rokhlin lemma: `Δ = SL_3(Z) × Z` and the normal subgroup `Γ = SL_3(Z)`, whose quotient is `Z`.

**Finite index: an easy example.** Let `Γ` be nonamenable and `Δ = Γ × Z/2`, and let `a` be the product of the Bernoulli shift of `Γ` and the translation of `Z/2`. The space of `CInd(a|Γ)` consists of pairs of points, and `Z/2` swaps them. The set `E` where both `Z/2`-labels are 0 is `Δ`-invariant, has measure 1/4, and `Γ` acts on it as a Bernoulli shift, so strongly ergodically. If `a` were weakly contained, there would be sets `B_n` that are almost `Γ`-invariant and that the swap sends almost to their complements. By strong ergodicity the measure of `B_n ∩ E` tends to 0 or to 1/4 along a subsequence; by the swap it tends to 1/8.

**In words.** L. Bowen and R. Tucker-Drob (*On a co-induction question of Kechris*, arXiv:1105.0648v3, page 3) call a positive answer "a relative version of the Rohlin lemma". For `Γ = {1}` the statement is the classical lemma for amenable groups. For general `Γ` it fails.

**What was known.** Bowen and Tucker-Drob prove the containment for Gaussian actions, for all `Γ` with `Δ/Γ` amenable. For normal `Γ` of infinite index with amenable quotient they prove that `CInd(a|Γ) × b` weakly contains `a`, for each free action `b` of the quotient, and they get the containment itself when `a` is ergodic but not strongly ergodic. The theorem shows that the extra factor `b` cannot be left out, and that strongly ergodic actions behave differently. For unitary representations the analogous statement is true for all amenable `Δ/Γ` (arXiv:1105.0648, Lemma 7.3; it uses E.2.6 of Bekka, de la Harpe, Valette, *Kazhdan's property (T)*). So the Koopman representation does not see the obstruction.

**The reason.** To imitate `a` in `X^A` one has to combine the points `x_s`, `s ∈ A`, into one point of the torus, in a way that commutes with `SL_n(Z)`. By relative property (T) the only ways to do this, even approximately, are the sums `Σ p_s x_s` with integers `p_s`, finitely many of them not 0. The group `A` acts trivially on `T^n`, so the function `p` must be invariant under translations by `A`. An infinite finitely generated group has no such function except 0. A finite group has one, the constant 1.

**How hard the answer is.** The proof is one page and uses the relative property (T) of `Z^{n-1}` in `SL_{n-1}(Z) ⋉ Z^{n-1}`. For a reader who knows how property (T) turns approximately equivariant maps into equivariant ones, the idea is close at hand. For infinite index neither we nor the reviewer found a printed theorem from which it follows at once. A. Ioana and R. Tucker-Drob (*Weak containment rigidity for distal actions*, arXiv:1507.05357) prove that a distal action that is weakly contained in a strongly ergodic action is a factor of it; the action on the torus is not distal.

**What it does not say.** Nothing about groups `Δ` without this kind of rigidity, for example products of free groups with `Z`. Nothing about subgroups `Γ` of infinite index that are not normal.

**Search** (2026-12-16): the index of this repository; two web searches; arXiv lists for "weak containment" together with "co-induced", "co-induction", "property (T)" and "measure-preserving"; the text of arXiv:1105.0648, 1507.05357 and 1803.09307 (A. Bernshteyn, who answers two other problems of the survey, 10.11 and 10.36). The reviewer made about seven more web searches. We found no earlier answer. L. Gohla and A. Thom (arXiv:2403.09582, page 16) write that Problem A.4 has been solved by Bowen and Tucker-Drob; the printed theorems there give the special cases listed above, and the survey lists the problem as open. This is not a priority claim.
