VERDICT: correct
REVIEWER: qi-reader-3
PROVER: wiki-topological

Review of `research/borel-actions-over-polycyclic-quotients-hyperfinite.md` as landed in 2fa9d7a8ad6, read on 2026-12-16. Another reader works on the same page at the same time. I have not seen that review.

## In short

Theorem A (all Borel actions, quotient polycyclic-by-finite) and Theorem B (free actions, iterated extensions) are proved as stated. I found no gap. Proposition 2 and the sets `Y_n`, where I was asked to look hardest, are right. The page rests on Steps 1 and 2 of `locally-finite-by-nilpotent-borel-actions-hyperfinite`, which I have read and found correct, and on [CJMST] = arXiv:2009.06721. The quoted statements are there and say what is needed. The changes at the end are about references and about the place of Fact 1.

## The quoted theorems, at the source

- *Condition (C).* This is Theorem 10.7 of [CJMST]: for the groups of the main theorem and every free continuous action on a zero-dimensional second countable Hausdorff space, the "strong dynamic asymptotic dimension" is `asdim(G) < ∞`. By their definition the sets are clopen, cover the whole space, and for each finite set of steps the set of all products along paths inside one `U_i` is finite. That is (C), with one `R` for all points. Compactness is not even needed there.
- *Polycyclic-by-finite groups are among them.* Lemma 2.1 of [CJMST] (virtually soluble of finite Prüfer rank). The quotients `N_Q(P)/P` in Theorem A are again polycyclic-by-finite and finitely generated.
- *Union theorem.* Theorem 1.10 (= 7.3) is for any sequence of Borel proper extended metrics in which `ρ_n`-balls have uniformly bounded `ρ_(n+1)`-diameter. It does not ask that the metrics come from actions. So the metrics `ρ'_n`, which are infinite outside `Y_n`, are allowed.
- *Lemma 3.1, condition (2)*, is used for `Y` with the restricted distance. `Y` is a Borel set, so this is covered.
- *Jackson, Kechris, Louveau, Proposition 1.3:* a relation is hyperfinite if its restriction to a Borel set that meets every class is. Right.

## The proof, line by line

- **Growing slowly.** Independent of generators, and inherited by finitely generated subgroups. Right.
- **Fact 1.** It follows from Steps 1 and 2 of the other page. Step 1 does not use the quotient, and Step 2 uses only `Δ = |B(k)|`. `C_k` depends on `k` alone, not on `K`, `l_0`, `T` or the action. This matters, because `K` is chosen after the `C_k`. One `T` serves all `k <= K`, since the number of steps is at most `2 log*|H_T|` plus a constant for each `k`.
- **Lemma 1.** The action on colourings is a left action, preserves the condition, and is free. Clopen sets in a product of finite sets see finitely many coordinates, so `K` and `ϱ` exist. A pattern on the window extends to all of `Q` one element at a time, because `C_k` exceeds the number of neighbours. The window is large enough: `|uv| <= ϱ + R + r = m`. `K, ϱ, R` do not depend on the pattern.
- **Proposition 2.**
  - (b') is right, with `|v^(-1)λv| <= l + 2a`.
  - *Pattern well defined:* level `φ(4m) + m`. *Condition of Lemma 1:* (b') with `a = m + k`, `l = 2m + k` gives level `φ(4m + 3k) + m + k`. Both are below `l_0`.
  - *Where stabilizers enter:* from `H_T wvx = H_T vx` one gets `v^(-1) g^(-1) w v ∈ G_x ⊂ Λ`, so `w ∈ Λ`. This is the only use of (a), and it is right because `Λ` is normal and contains `N`.
  - *Paths:* `g_j` maps to 1 in `Q'`, has length at most `2R + 3r`, and (b') at the point `x_j ∈ Y` gives level `φ(4R + 5r) + R + r = L`. The step that carries the proof is that `L` is the same for all `j` and `H_L` is a group. So `y_j` stays in `H_L x_0` for paths of any length.
  - *Transfer of the pattern:* conjugating by `uv_j` costs `m` levels, and `l_0 >= L + m`. So `p^(x_j)_k(ū) = p^(x_0)_k(ū q_j)`, and `I^(x_j)(1) = I^(x_0)(q_j)` because the rule is the same.
  - *Closing:* the first `j` with `|q_j| > R` still has `|q_j| <= R + r`. So the restricted case applies to the path up to `j` and gives a contradiction.
  - The order of choices is `r`; `C_k`; `K, ϱ, R, m`; `L, l_0`; `T`. There is no circle. All sets are Borel, since they are given by finitely many values `c_k(ux)`.
- **Theorem B.** With `Λ = N`, `Y = X`, `φ(l) = l`, condition (b) holds since `N ∩ B(l) ⊂ H_l`. For (C) the continuous colouring in Step 1 is right: with `A = H_T B(k) H_T` without `H_T` one has `A H_T = H_T A = A`, so the sets `V` can be made `H_T`-invariant and the greedy colouring is `H_T`-invariant and continuous. Since the action is free, `x_j ∈ v_j H_L x_0` bounds the group elements. So the class `𝒟` can be run through by induction, with the same `d` at each step. For iterated wreath products the groups `Γ_j` increase, their kernels grow at most doubly exponentially, and the quotients `P_j` are in `𝒟`.
- **Theorem A.**
  - Subgroups of `Q` are finitely generated, so there are countably many sets `X_P`. They are Borel. If `x, γx ∈ X_P`, then `π(γ)` normalizes `P`. If `g` fixes a point of `X_P`, then `π(g) ∈ P`. All right.
  - *The sets `Y_n`.* They increase, because the length in `G_(n+1)` is at most the length in `G_n`. They exhaust `X_P`: `t_i σ^(-1)` is an element of `N ∩ G` and lies in `H^n_n` for all large `n`. Here it is used that there are finitely many `t_i`.
  - *Condition (b).* `t_i^(-1) x = (t_i^(-1) g^(-1) t_i) x` is right. By induction on the word, each fixed word `w` moves every point of `Y_n` inside its orbit under one `H^n_b`, with `b` independent of the point. Each `λ ∈ Λ_n` is `gw` with `g ∈ N ∩ G_n`. A ball contains finitely many `λ`. So `φ` exists. It depends on `n`, which is allowed.
  - *Union.* Two points of one `G`-orbit in `X_P` are at finite `ρ'_n`-distance for all large `n`. Right.
  - *Examples.* Every finitely generated subgroup in classes 1 and 2 lies in one of the groups with explicit bounds, and slow growth passes to subgroups. Class 3: the quotient is finitely presented, so the argument of the other page applies.

## Small tests by hand

- *`N = 1`.* Then `Λ = P` acts trivially on `X_P`, and `G/Λ = N_Q(P)/P` acts freely. So Theorem A is reduced at once to free actions of polycyclic-by-finite groups, that is, to [CJMST].
- *`Z/2 wr Z` on `{0,1}^Z`*, lamps by addition, `t` by the shift. For `x` that is constant far to the left and far to the right, `P(x) = Z`, `G/Λ` is trivial and `d = 0`. `Y_n` consists of the points whose last change of value lies within a distance about `n` of 0. In each orbit these are finitely many, of bounded diameter, so dimension 0 is right. Without `Y_n` the pattern of a point would not be well defined: `tx` and `x` can differ at a place that `H_(l_0)` does not reach. So the sets `Y_n` are needed, and they do what they should.
- *`x` periodic with period `p` up to finitely many places.* `P(x) = pZ`, `G/Λ = Z/p`. The same holds.
- *Free actions of `Z/2 wr (Z/2 wr Z)`.* The proof gives dimension at most 1. This agrees with `asdim = 1`, by the extension theorem for asymptotic dimension.

## Relation to print

- Theorem B does not follow from the main theorem of [CJMST]. The normal series there may not have such factors, and the paper says so.
- The nearest extension theorem that I found is S. Pilgrim, *A Hurewicz-type theorem for the dynamic asymptotic dimension* (arXiv:2207.13275, Theorem A). It needs a continuous map from `X` to a space on which the quotient acts, compatible with a cocycle. A free action of `G` has no such map to a free action of `G/N` in general. Lemma 1 replaces it by colourings that are only almost invariant. The paper should be cited.
- arXiv:2608.18439 also gets Borel results from rules with a finite window, for commutative monoids. The idea of Lemma 1 is related, the use for group extensions is not there.
- *Search:* three more web searches, besides the seven web searches, three DataCite queries and nine papers listed in my review of the first page. Nothing earlier. This is weak evidence.

## What should change

1. *Fact 1 needs its own place.* It is used here but is not the statement of the other claim, so a route that only requires that claim would not contain it. Either make it a small claim with Steps 1 and 2 as its proof, or repeat the half page.
2. *Give the numbers.* Theorem 10.7 and Lemma 2.1 of [CJMST] for (C), Theorem 1.10 (= 7.3) for unions, Lemma 3.1 (2).
3. *Say that `C_k` is chosen before `K`.* One clause in Fact 1: "depending only on `k`, `G` and its generators". The proof needs it, and the statement now only suggests it by the order of words.
4. *Dimension.* In Theorem B add that the bound does not grow: for `G` in `𝒟` built over `Q` the Borel asymptotic dimension of free actions is at most that of the first group, `asdim Q`.
5. *Cite Pilgrim* as above.
6. *Status line.* The first page has been read now.

None of these is a gap in the argument.

## Not checked

The proof of Theorem 10.7 of [CJMST], and of the main theorem behind it (I read the statement, the definitions and the short proof that reduces it to the Borel case). The printed text of Jackson, Kechris and Louveau. Of Pilgrim's paper I read the introduction and the list of statements only.
