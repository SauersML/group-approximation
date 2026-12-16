---
rg: 2
id: brin-thompson-2v-order-three-averaging-idempotent-is-full
kind: claim
title: The averaging idempotent of an order-three element of V is full in the binary group algebra of the Brin–Thompson group 2V
distinct_from:
  thompson-v-order-three-averaging-idempotent-is-full: that asks for b and c inside F_2[V]; this allows them in the larger algebra F_2[2V], so that claim implies this one.
  binary-cyclic-averaging-idempotent-is-full-on-leavitt-units: that asks for the solution over the units of L_(F_2)(1,2); this asks for it over 2V, which sits in the units of L_(F_2)(1,2) ⊗ L_(F_2)(1,2).
artifacts:
  - research/artifacts/brin-thompson-2v-gottschalk-host-2026-09-12.md
  - research/artifacts/brin-thompson-2v-obstruction-state-profile-2026-09-12.md
---

**OPEN.** Let `R = L_(F_2)(1,2)`, `s_1 = s0`, `s_2 = s1 s0`, `s_3 = s1 s1`, with dual `t_i`, and
`g = s_2 t_1 + s_3 t_2 + s_1 t_3` in `V`. Embed `V` in `2V` along the first coordinate (`x -> x ⊗ 1`), and put
`e = 1 + [g ⊗ 1] + [g² ⊗ 1]` in `F_2[2V]`. There are `b, c` in `F_2[2V]` with `c e b = 1`.

Equivalently, with `T = (1 - e) F_2[2V] (1 - e)`, the pair `(K_0(T), [T])` admits no state. This is the binary
Theorem B for the `D`-stable host `2V` (artifact Proposition 2.1). Then `F_2[2V]` is not directly finite and
`2V` is not surjunctive (`brin-thompson-2v-nonsurjunctive-from-averaging-fullness`).

## Attempts
* **Determinants (ga-l2, 2026-12-15; `brin-2v-determinant-bound-forces-finiteness`, reviewed).** A solution `c e b = 1` gives an
  explicit `3 x 3` matrix over `Z[2V]`, invertible over `Q[2V]`, with Fuglede--Kadison determinant `4^(-2/3) < 1`. So this claim
  implies that `2V` violates the determinant conjecture, and the determinant conjecture for `2V` implies that this claim is
  false. In that case the canonical trace gives a state on `K_0(F_2[2V])` with `s[e] = 1/3`, the value discussed below. The
  determinant conjecture is open for `2V`, so nothing is decided.
* **Finite-subgroup relations and the baker unit (w6-free-neg-d, 2026-09-12; artifact Propositions 2.4–2.5).**
  The baker unit `u = Σ_i s_i ⊗ t_i` makes the halving `D` inner on `V ⊗ 1` and turns the tower idempotents
  into external products. Write `e^(1) = e` and `e^(2) = u^(-1) e u = 1 + [1 ⊗ g] + [1 ⊗ g²]`, with complements
  `f^(i)`. A state of `K_0(F_2[2V])` then gives `e^(1) e^(2)`, `e^(1) f^(2)`, `f^(1) e^(2)`, `f^(1) f^(2)` the
  values `1 - 4b`, `b`, `b`, `2b` for one `b` in `[0, 1/4]`. The endpoints `b = 0` (augmentation) and `b = 2/9`
  (independent regular product) are both consistent with every relation coming from finite subgroups and `u`.
  Where it stopped: these relations do not decide whether `T` has a state.
* **The baker subgroup is at V's level (w6-free-neg-d, 2026-09-12; artifact Section 4).** `⟨V ⊗ 1, u⟩` is the
  ascending HNN extension of `V` along `D`, and it is sofic iff `V` is. A solution `c e b = 1` with `b` and `c`
  supported there would already show that `V` is not sofic.
* **Obstruction states are rigid (w7-2v-mixed-support, 2026-09-12; artifact
  `brin-thompson-2v-obstruction-state-profile-2026-09-12.md`, Sections 1–3).**
  - Positivity of the tower classes (binary Lemma 1.2(c)) gives every state `s[f^(1)] <= 2/3`. So `b <= 2/9`,
    and `b` never lies in `(2/9, 1/4]`.
  - A state with `b > 0` restricts to `T` and pulls back along `ψ'` to a state with `b = 2/9`. So the values of `b`
    fill `{0}` if this claim holds and `[0, 2/9]` if it fails. The claim holds iff no state gives `e` the value
    `1/3`.
  - Such a state takes the values `(1/9, 2/9, 2/9, 4/9)`, and `3^(-k)` on every tower class. The augmentation
    attains `b = 0`, so that value cannot be killed and needs no killing.
  - Proposition 3.4 turns the descent (this claim implying `thompson-v-order-three-averaging-idempotent-is-full`)
    into an extension problem. Some V state with `s[e] = 1/3` must be nonnegative on every class that becomes
    nonnegative over `2V`.
  - Such a state is `D`-invariant, and Markov–Kakutani makes invariance free. No unital ring map from
    `F_2[⟨V ⊗ 1, u⟩]` into matrices over `F_2[V]` is diagonal on `V`.
  - Where it stopped:
    - Extension is open across `F_2[N] ⋊ Z` (where `N` is the union of the `u^(-n) V_1 u^n`), across
      `V_1 × V_2`, and across mixed support.
    - The amenable host `L_3` realizes the profile, so finite-subgroup and tower relations cannot exclude it.
    - Partial-support torsion is no lever either (artifact Section 6). An order-three element with a fixed point
      takes a value `y` with `1/3 <= y <= (1 + 2 s[e])/3`. No finite-subgroup relation excludes the regular values.
    - Next lead: a relation of `F_2[⟨H_u, 1 ⊗ k⟩]` whose words use `u` and `1 ⊗ k` together and which no state
      with the profile satisfies. Here `k` in `V` conjugates `g` to `h`, and `1 ⊗ k` is not in `H_u` (artifact
      Proposition 4.1). By Theorem 1.1 such a relation proves this claim. No reduction of this host to `V` is
      known here.
  - Status: `w3-vf-nonlinear` re-derived the artifact and PASSED it (verification artifact Section 31,
    83970f5256). Nothing about the gate is decided, and this claim stays OPEN.
* **One-sided Følner rank obstruction (swarm-0917-w12-w12-gs-break, 2026-09-18;
  `averaging-fullness-witnesses-force-uniform-expansion`, ESTABLISHED).** This counts dimensions of `e b`
  on finite windows of permutation modules, with `h = g ⊗ 1`.
  - **Inequality.** Any witness `c e b = 1` forces `|F \ Fix h| <= |hF \ F| + (3/2)|S_b F \ F|` for every
    finite `F` in every `2V`-set. Symmetrically, `S_c^(-1)` satisfies the same bound.
  - **What it rules out.**
    - Any mean invariant under `H_b = ⟨supp b, h⟩` alone has `m(Fix h) = 1`. So `H_b` is nonamenable,
      `h` lies in every finite-index subgroup of `H_b`, and no amenable or residually finite quotient of
      `H_b` keeps `h`.
    - Every `H_b`-orbit on `C²` has vertex Cheeger constant `>= 2/5` for `supp b ∪ {h}`.
    - Fullness forces `2V` to have Cornulier's Property FM. That question is open even for `V`
      (Question 1.19(1), arXiv:1308.1318).
    - If `thompson-v-has-a-fixed-point-free-amenable-action` holds, no witness has `supp b` or `supp c`
      inside `V ⊗ 1 · 1 ⊗ V`.
  - **Where it stops.**
    - This constrains witnesses and does not decide their existence.
    - One `2V`-set without fixed points that carries an invariant mean would refute the claim, whatever the
      support. In other words, a failure of Property FM for `2V` suffices.
    - The natural Cantor orbits are excluded by halving (`thompson-v-cantor-orbits-have-no-folner-sets`).
      So a refutation must build an exotic co-amenable subgroup of `2V`.
