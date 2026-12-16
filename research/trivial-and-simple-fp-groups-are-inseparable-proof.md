---
rg: 2
id: trivial-and-simple-fp-groups-are-inseparable-proof
kind: route
title: Let the normal form function of the encoded monoid send all long words to zero once the machine has halted, and follow the collapse through every stage
target: trivial-and-simple-fp-groups-are-inseparable
requires:
  - boone-higman-compiler-never-runs-the-decider
  - bounded-compiler-for-fp-monoids
  - mutually-encoding-monoid-pairs-exist
  - twisted-bt-presentation-for-two-transitive-actions
---

We use the construction in `boone-higman-compiler-never-runs-the-decider-proof` (**[C]**), and
`mutually-encoding-monoid-pairs-exist-proof` (**[MP]**) for its step 2, with one change. Take `k = 0` and for `e` an index of
the algorithm that decides the word problem of the trivial group. So `G = 1`, and `(0,e)` is valid.

**The change.** In [C], step 2, replace the partial function `F(η,w)` of [MP] by

    F_m(η,w) = ζ           if |w| >= 2D+1 and m halts within |w| steps;
    F_m(η,w) = F(η,w)      otherwise.

`D` is computed from `η`, so `F_m` is partial computable, uniformly in `m`. Let `η` be computed from `m` by the recursion
theorem, with `f(w) := f_η(w) = F_m(η,w)` for all `w`. All later steps of [C] are the same manipulations of texts. Let `S_m`
be the final presentation. The function `m ↦ S_m` is total computable.

**If `m` does not halt,** then `F_m = F`, and `f_η(w) = F(η,w)` for all `w`. The proof of [MP] uses about `η` only this
equation. So everything in [C] holds for this `η`, and `S_m` presents an infinite simple group.

**If `m` halts,** let `s >= 2D+1` be the least number such that `m` halts within `s` steps and `s >= 2D+1`. So
`f(w) = F(η,w)` for `|w| < s`, and `f(w) = ζ` for `|w| >= s`. Write `K = K_η`, `N = N_η`.

**1. What survives in `K`.**

*(a) For `n < s` the statements (T), (St), (Cf), (Id) of [MP], step 2, hold.* In their proof by induction, the step for the
bound `n` uses `f` only on words of length at most `n`, where `f = F(η,·)`.

*(b) `f` is total and `|f(w)| <= |w|`.* For `|w| < s` this is (T). For `|w| >= s` the value has length 1.

*(c) `raw(u) raw(v) = raw(f(uv))` in `K` for all `u, v ∈ Σ*`.* This is the displayed derivation in
`bounded-compiler-for-fp-monoids-proof`, section 6. It uses the relations of `K_η` and statement (M) there. It needs only
that `f(uv)` is defined and `|f(uv)| <= |uv|`. It does not use (H2).

*(d) `f(w) = ζ` if `w` contains the letter `ζ`.* For `|w| >= s` this is the definition. For `|w| < s` the table contains the
absorption rules, no rule removes `ζ` altogether, and a word that contains `ζ` and is irreducible is `ζ`.

**2. Zero and one coincide.** *Claim: `raw(ε) = raw(ζ)` in `K`.* Let `b` be the letter of `Y` for the generator `u(x) = x/2`
of the monoid `P`, and `b'` the letter for its inverse. Put `α = raw(C(b))`, `α' = raw(C(b'))`, `o = raw(ε)`.

*`α^N = raw(ζ)` for some `N`.* By (c), `α^j = raw(x_j)` with `x_1 = C(b)`, `x_(j+1) = f(x_j C(b))`. If `x_j = ζ`, then
`x_(j+1) = ζ` by (d). If `|x_j C(b)| >= s`, then `x_(j+1) = ζ`. Suppose that `x_j ≠ ζ` for all `j`. Then `|x_j C(b)| < s` for
all `j`. We show by induction that `x_j = C(v_j)` for a `Y`-word `v_j` whose value in `P` is `u^j`. This holds for `j = 1`.
The word `x_j C(b) = C(v_j b)` contains only letters of codes of `Y`-words. So the only rules that can apply to it are code
rules `C(v) -> C(v')` and `C(v) -> ζ`. The former keep the value in `P`, because words of the same class have the same value
in `P`; the results are again codes of `Y`-words. The latter produce a word containing `ζ`, whose reduction ends in `ζ`. Then
`x_(j+1) = ζ`, which is excluded. So `x_(j+1)` is as stated. The maps `u^j` are pairwise different. So the `x_j` are
infinitely many different words of length less than `s`, a contradiction.

*`α^N α'^N = o` for all `N >= 1`.* As `2D < s`, (a) applies to words of length at most `2D`. The word `bb'` has the class of
`ε`. So `f(C(b)C(b')) = ε`, by (Cf) and because `ε` is irreducible. By (c), `αα' = o`. By (c) and (Id),
`α o α' = raw(f(C(b))) α' = raw(f(f(C(b)) C(b'))) = raw(f(C(b)C(b'))) = o`. So
`α^N α'^N = α^(N-1) o α'^(N-1) = α^(N-2)(α o α')α'^(N-2) = α^(N-2) o α'^(N-2) = … = o`.

With the first `N`, `o = raw(ζ) α'^N = raw(ζ)`, because `raw(ζ)raw(w) = raw(f(ζw)) = raw(ζ)` by (c) and (d). This proves the
claim.

It follows that for every `w ∈ Σ*`

    raw(w) raw(ε) = raw(w) raw(ζ) = raw(f(wζ)) = raw(ζ)     in K.                                            (1)

**3. The coefficient map becomes zero.** By (1), both terms in formula (2) of [C] are `raw(ζ)`. So `φ(x) = 2raw(ζ) = 0` in
`B` for all letters `x`, and `p = 0`. Hence the polynomials `ψ(1), ψ(x ⊗ 1), ψ(1 ⊗ x^op)` of [C], step 6, are `0` in `R`.
(`B` and `R` are given by presentations, and it does not matter here whether they are zero.)

**4. `Γ` becomes cyclic.** The group `Γ_0` presented in [C], step 5, is `B^6 ⋊ St_6(R)` in every case. In it `X_ij(r) = 1`
for every polynomial `r` that is `0` in `R`, and `[X_ab(p ⊗ 1), p_b]` is the translation by `p = 0`. So the relations (4) of
[C] say `t^(-1) g t = 1` for all generators `g` of `Γ_0`. So all these generators are trivial in `Γ`, and `Γ` is generated by
`t`. In particular `p_1 = 1` in `Γ`.

**5. The last group is trivial.** The hypotheses of `twisted-bt-presentation-for-two-transitive-actions` do not hold now, but
that claim also says what its algorithm writes down for every input. For the presentation of `Γ`, `Y_0`, `p_1` the output
presents the quotient `Q` of `T * G(1) * … * G(21)`, `G(r) = Γ ≀ Σ_r`, by
- (R1) `h = h^T` for `h` in a generating set of `Σ_r`, and `[p_1]_r^1 = a_r^T`, where `a_r^T` is the fixed word in `T` for
  the twist of the first copy by the flip;
- (R2) `[g]_r^1 = [g]_(r+1)^1 [g]_(r+1)^2` for `1 <= r <= 20` and `g ∈ Y_0`, in particular for `g = t`;
- (R3) `[g]_r^i = [g]_(r+1)^(i+1)` for `2 <= i <= r <= 20` and all generators `g`.

In `G(1)` the word `p_1` is trivial, so by (R1) `a_1^T = 1` in `Q`. Here `a_1^T ∈ T` is the flip. It is not trivial in `T`,
and `T` is simple. So `T` has trivial image in `Q`. By (R1) all permutations are trivial in `Q`. So `[t]_r^i` does not depend
on `i`; write `z_r` for it. `Q` is generated by `z_1, …, z_21`. By (R2) `z_r = z_(r+1)²` for `1 <= r <= 20`, and by (R3)
`z_r = z_(r+1)` for `2 <= r <= 20`. So `z_2 = z_3² = z_3` gives `z_3 = 1`. Then `z_2 = 1`, `z_1 = z_2² = 1` and `z_r = 1` for
`r >= 3`. So `Q = 1`. ∎

**Consequence 1.** Let `𝒳` be as stated, and suppose the set of presentations of groups in `𝒳` is computably enumerable. Then
`m` does not halt iff `S_m` appears in this list. So the halting problem would be decidable. The class of nontrivial isolated
groups qualifies, since every finitely presented simple group `S` is isolated: all marked groups near `S` are quotients of
`S`, because `S` is finitely presented, and a quotient of `S` in which a fixed element `w ≠ 1` stays nontrivial is `S`
itself.

**Consequence 2.** The trivial group is isolated too, as every finite group is. A uniform algorithm for the word problem,
applied to `S_m` and its generators, decides whether the group is trivial. ∎
