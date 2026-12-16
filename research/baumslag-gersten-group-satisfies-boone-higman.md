---
rg: 2
id: baumslag-gersten-group-satisfies-boone-higman
kind: claim
title: The Baumslag--Gersten group embeds in a finitely presented simple group
distinct_from:
  one-relator-groups-satisfy-boone-higman: that is Boone--Higman for the whole class of one-relator groups; this is its smallest named torsion-free test case, the Baumslag--Gersten group.
  baumslag-gersten-base-is-elliptic-in-every-tree-action: that is an obstruction to one family of hosts for this group; this is the open embedding question itself.
artifacts:
  - research/artifacts/bh-baumslag-gersten-2026-09-12.md
  - research/artifacts/one-relator-boone-higman-2026-09-12.md
  - research/artifacts/bh-bg-similarity-hosts-2026-09-12.md
---

**ESTABLISHED (2026-12-15)** by the route `baumslag-gersten-bh-via-one-relator-bh`. It is a consequence of the Boone--Higman theorem.
It rests on the authors' proof in an unrefereed OpenAI
preprint of 23 September 2026 (see `boone-higman-conjecture`). That proof is not ours. It was checked here by AI referees only, and
we have not built the authors' Lean proof. The text below was written while this was open. It
still matters for explicit or smaller hosts and for limits on particular methods.

Let `BG = < a, t | b a b^-1 = a^2 >`, where `b = t a t^-1`. `BG` has
solvable word problem. It is not residually finite, contains `BS(1,2)`, and is
not hyperbolic. By the Boone--Higman theorem it embeds in a simple subgroup of a
finitely presented group. The question is whether some finitely presented simple
group contains it.

## Attempts

- **Tree hosts (dead).** In every action of `BG` on a tree, its `BS(1,2)` base
  fixes a vertex (`baumslag-gersten-base-is-elliptic-in-every-tree-action`). So
  no Bux--Llosa Isenrich--Wu host over virtually free, abelian or nilpotent
  vertex groups contains `BG`.
- **Linear and rooted-tree hosts (dead).** Every finite image of `BG` kills `a`.
  So `BG` is linear over no field and embeds in no self-similar group
  (`baumslag-gersten-group-is-neither-linear-nor-self-similar`). Neither the
  linear-group Boone--Higman classes nor finitely presented self-similar hosts
  can reach it.
- **Odometer and affine models (dead).** An equicontinuous minimal piece for
  `a`, invariant under `b`, forces fixed points, so the affine self-similar
  models of `BS(1,2)` on `Z_p` do not extend (`baumslag-gersten-odometer-pieces-force-fixed-points`).
  The projective 2-adic similarity model fails by counting fixed points. So `a`
  can never act as a fixed-point-free adding machine on the whole space, and an
  odometer piece for `a` that `b` preserves forces a fixed point of `a`
  elsewhere.
- **Röver--Nekrashevych and Higman--Thompson hosts (dead).**
  - Every homomorphism from `BG` to the almost-automorphism group of a regular
    rooted forest kills `a`
    (`baumslag-gersten-embeds-in-no-rover-nekrashevych-group`).
  - So `BG` embeds in no `V_{d,r}(G)` with `G` self-similar, and in no
    `V_{d,r}`, `V`, `T` or `F`.
  - The FW and (T) criteria cannot give this, because `BG` surjects onto `Z`.
    The obstruction is equicontinuity:
    - the image of `a` is conjugate to its square, so it is equicontinuous
      (`almost-automorphism-conjugate-to-proper-power-is-equicontinuous`);
    - an equicontinuous `a` acts trivially on any compact zero-dimensional
      space (`baumslag-gersten-equicontinuous-generator-acts-trivially`).
- **Graph path-space hosts (dead, 2026-09-13).** Every homomorphism from `BG`
  to the almost-automorphism group `A(E)` of the path space of a finite graph
  kills `a` (`baumslag-gersten-embeds-in-no-graph-almost-automorphism-group`).
  The pumping argument runs on any finite graph, so topological full groups of
  one-sided shifts of finite type with several cone types, and any group acting
  piecewise by prefix replacement followed by path isometries, are excluded.
- **Piecewise-analytic circle hosts (dead, 2026-09-13).** Every homomorphism
  from `BG` to a group of piecewise real-analytic circle homeomorphisms with
  finitely many pieces kills `a`, so its image is cyclic
  (`baumslag-gersten-embeds-in-no-piecewise-analytic-circle-group`).
  - This excludes PL circle groups and piecewise-`PSL_2(R)` groups, among them
    Thompson's `T` and Lodha's finitely presented simple group `S`.
  - For PL groups, including `T` in its PL model, this is not new: an element of
    a PL group conjugate to its square is trivial, so they contain no `BS(1,2)`
    (`bs-1-n-does-not-embed-in-pl-plus-interval` for the interval).
  - The new cases are hosts that do contain `BS(1,2)` with `a` parabolic, such
    as `PSL_2(R)` and Lodha's `S`, which contains `BB(1,2) ⊇ BS(1,2)`
    (arXiv:1710.06220v2, Corollary 5.3). There the obstruction is not
    equicontinuity.
  - Instead, `b` is conjugate to its own square, so it is tangent to the identity
    at its fixed points. But some power of `b` fixes a gap end of `a` with
    derivative `2^(-N/m)`.
  - Analysis of further non-isometric hosts:
    `research/artifacts/solve-bh-nonexpansive-hosts-2026-09-13.md`.
- **Eventually-similar hosts beyond graph path spaces (open).**
  - The obstruction above does not reach local groupoids that are not
    isometric, non-expansive groupoids, or Brin--Thompson `nV`.
  - `fw-subgroups-of-eventually-similar-groups-virtually-embed` needs FW, so
    it does not apply either.
  - In every Cantor-space host, the image of `a` must fail to be
    equicontinuous.
- **Rational similarity groups (open; constrained 2026-09-13).** BBMZ embed
  every hyperbolic group in a full, contracting RSG, through its action on the
  horofunction boundary. `BG` contains `BS(1,2)`, so it is not hyperbolic.
  - The pumping obstruction does not transfer. Local actions of RSG elements can
    change lengths non-uniformly and need not be surjective, so there is no
    locally constant exponent cocycle, and conjugation can rescale periodic
    exponents (§1 of `research/artifacts/bh-bg-rsg-nonisometric-hosts-2026-09-13.md`).
  - Germ groups at rational points are virtually infinite cyclic. So at a
    rational periodic point of `a` with finite `b`-orbit, a power of `a` is the
    identity nearby (`rsg-proper-power-conjugate-germs-torsion-at-finite-orbits`).
    The dyadic affine model of `BS(1,2)`, with `a ∈ F` not equicontinuous, dies
    this way (`dyadic-affine-bs12-model-lies-in-no-finite-nucleus-rsg`).
  - Open: `finite-nucleus-rsg-proper-power-conjugates-are-equicontinuous` would
    exclude every finite-nucleus RSG host, including the BBMZ hosts.
- **Type (A) and twisted Brin--Thompson hosts (open).** By Zaremsky's Theorem A
  (arXiv:2405.18354), `SV_G` is finitely presented exactly when `G` is finitely
  presented and acts faithfully on `S`, with finitely generated point
  stabilizers and finitely many orbits of two-element subsets. Every subgroup
  of such a `G` satisfies Boone--Higman. `BG` acts on the vertices of the
  Bass--Serre tree of its HNN structure with stabilizers conjugate to
  `BS(1,2)`. But tree distance is unbounded, so there are infinitely many
  orbits of two-element subsets. No type (A) action of `BG`, or of a finitely
  presented overgroup, was found. For Brin--Thompson `nV`, the image of `a`
  has exponent vector zero at every periodic point. But the pumping step of
  the Röver--Nekrashevych obstruction fails there, so `nV` stays open.

- **Odometer-extended Brin--Thompson hosts (constrained 2026-09-18).**
  `bg-in-isometric-brick-hosts-needs-unbounded-exponents` covers every
  group of brick maps of `C^n` with isometric sections: `nV`, the finitely presented simple
  `2V_τ` of `odometer-2v-is-fp-simple-and-contains-bs12`, and the affine `2V_{G_N}` hosts.
  - In any such host, a nontrivial image of `a` has zero periodic exponents, unbounded
    exponent sums (bounded sums would make `a` equicontinuous, hence trivial) and zero
    entropy, and so does the image of `b`.
  - So the `BS(1,2) = ⟨s, u⟩` inside `2V_τ` never extends to `BG`: `s = τ × id` has
    `δ_s ≡ 0`, and the baker conjugator `u` has entropy at least `log 2`.
  - What is left in these hosts is the renormalization regime of
    `bs12-embeds-in-brin-thompson-2v`, with a zero-entropy conjugator that is itself
    conjugate to the base. *Open.*

- **Free-product mapping tori, the relative-holomorph engine (dies, 2026-09-18).**
  This is the engine that put the Druţu--Sapir group, the power-map mapping tori and the
  ascending HNN extensions of `pbh-class-closed-under-relative-holomorphs` (T) in `B_A`.
  It cannot produce `BG` unless `M × Z` already contains it. Lane argument, elementary:
  - **Setting.** `Q = M * F` with `F` free and `M ≠ 1`, and `β ∈ Aut(Q)` with `β(M)`
    conjugate to `M`. Suppose `ψ : BG → Q ⋊_β Z` is injective. Write `N = ⟨⟨a⟩⟩ ⊴ BG`,
    `a_i = t^i a t^{-i}`, and `s = ψ(t)`.
  - **Step 1.** `ψ(a) ~ ψ(a)^2` forces `χ(ψ(a)) = 0` for `χ : Q ⋊ Z → Z`, so every `ψ(a_i)`
    lies in `Q`. The element `ψ(a_{i+1}) ∈ Q` conjugates `ψ(a_i)` to its square, so
    `ψ(a_i)` is elliptic on the Bass--Serre tree `T` of `Q`, whose edge stabilizers are
    trivial.
  - **Step 2.** A nontrivial elliptic element of `T` fixes exactly one vertex, and
    `Fix(ψ(a_i)^2) = Fix(ψ(a_i))`. So `ψ(a_{i+1})` fixes the vertex `v_i` of `ψ(a_i)`, and
    all `ψ(a_i)` fix one vertex `v`. Hence `ψ(N) ≤ Stab(v)`, a conjugate of `M`.
  - **Step 3.** Conjugation by `s` maps `Stab(v)` to another conjugate of `M`, which still
    contains `ψ(N)`, so it is `Stab(v)` again. Let `θ` be its restriction. Then
    `n t^j ↦ (ψ(n), j)` embeds `BG = N ⋊ ⟨t⟩` in `Stab(v) ⋊_θ Z ≅ M ⋊_θ Z`.
  - **Step 4.** When `β|_M` is conjugation by an element of `Q`, as in (T), `θ` is
    conjugation by an element of `Q` that normalizes `Stab(v)`. That element lies in
    `Stab(v)`, so `θ` is inner and `BG ≤ M × Z`. Every (T)-group `J*_β` lies in
    `Q ⋊_β Z`.
  - This refines part B5 of `bg-cycle-triviality-is-closed-under-the-pbh-calculus`, which
    is the corresponding statement for BG-cycle triviality, from `𝒫`-membership to
    embeddings.
- **Twisted Brin--Thompson hosts over `𝒫` actors (open, 2026-09-18).** There is no
  reduction to `bs12-embeds-in-brin-thompson-2v` through a global twist.
  - In Zaremsky's definition (arXiv:2405.18354v2, TeX Definition "Twisted Brin--Thompson
    group"), each dyadic brick is moved by a twist homeomorphism with its own `γ_i ∈ G`.
    So `SV_G` has no homomorphism onto `G`, only a locally constant twist cocycle.
  - The tempting argument "`G ∈ 𝒫` kills the `G`-part of `a`, so `⟨a, b⟩ ≤ nV`" needs
    such a homomorphism, and fails.
  - The cocycle is multiplicative only on stabilizers of points. A `BG` image with a
    common fixed point of `a` and `t` does push forward to a `BG` image in `G`.

- **Germ extensions, designed on the line (constrained, 2026-09-18).** This is a from-scratch
  design, and it dies at the germs. Write `a_i = t^i a t^{-i}`, so `a_{i+1} a_i a_{i+1}^{-1} = a_i^2`.
  - **Germ-chain lemma** (lane argument, elementary). Let `G` act on a space `X` and
    `ψ : BG → G`. Let `p` be a common fixed point of `ψ(a_0)`, `ψ(a_1)` and `ψ(a_2)`.
    - The germs `x_i = [ψ(a_i)]_p ∈ Stab_G(p)/Fix^0_G(p)` satisfy
      `x_1 x_0 x_1^{-1} = x_0^2` and `x_2 x_1 x_2^{-1} = x_1^2`.
    - If the germ group at `p` is torsion-free and linear over a field of characteristic
      `0`, then `x_0 = 1`, so `ψ(a)` is the identity near `p`.
    - *Why.* Inside a finitely generated subfield of `C`, `x_1 ~ x_1^2` forces every
      eigenvalue of `x_1` to be a root of unity, so `Ad(x_1)` has no eigenvalue `2`.
      Then `x_1 x_0 x_1^{-1} = x_0^2` kills the logarithm of the unipotent part of `x_0`.
      So `x_0` is semisimple, and since `x_0 ~ x_0^2` its eigenvalues are roots of unity,
      so it has finite order. Torsion-freeness gives `x_0 = 1`.
    - This covers the germ groups of `V`, `F` and `T` at dyadic points (`Z` or `Z^2`), and the
      log-affine germ group `BS(1,2) = ⟨L ↦ L+1, L ↦ 2L⟩`. The latter is what a
      "squaring" singular point `x ↦ x|x|` contributes, and it is finitely presented, so
      Theorem 2.1 of Belk--Hyde--Matucci does not exclude it (`bhm-singfix-condition-forces-fp-germ-groups`).
  - **The design.**
    - In `Homeo_+(R)` the image of `a` has fixed points: a fixed-point-free `a` is
      conjugate to `x ↦ x + 1`, and then `b(x) − 2x` is `1`-periodic, so `b` has a fixed
      point and `b ≁ a`.
    - The natural next choice is `Fix(a) = Z`, with `a` moving right on `(2k, 2k+1)` and
      left on `(2k+1, 2k+2)`, the affine `t(x) = (x+1)/2`, and `b := t a t^{-1}`. The fixed
      points and directions then match, as `t a t^{-1} = b` requires, and `b a b^{-1} = a^2`
      reduces to a functional equation for `a|_[0,1]`. That equation was not solved.
    - But `t^{-1}(Z) ⊆ Z`, so every integer is a common fixed point of `a_0, a_1, a_2`. By
      the lemma, with PL or log-affine germs at the integers, `a` would be the identity
      near every integer, contradicting the design.
  - **What a surviving design needs.** At common fixed points of `a_0, a_1, a_2`, the germ
    groups must carry nontrivial 2-chains. Finite groups do: in `Sym(7)`, `x ↦ x+1`,
    `x ↦ 2x` and a conjugator of `x ↦ 2x` to `x ↦ 4x` form one. So one loophole is germs
    of finite odd order at those points. The other is non-linear germ groups.

- **Where the obstruction sits, and a global-twist constraint (open, 2026-09-18).**
  - `BG` is acylindrically hyperbolic, highly transitive and MIF
    (`baumslag-gersten-group-is-highly-transitive-and-mif`). Of the clauses of type (A), only
    finite generation of point stabilizers fails: every faithful action of `BG` with finitely
    many orbits of two-element subsets has an infinitely generated point stabilizer. BFFHZ's
    Theorem E cannot be run on `BG` itself, since for non-simple `G` the invariant
    `ψ(ker φ)` gives `Aut_G(G*F_n)` infinitely many orbits of pairs.
  - `BG/<<t^n>> ≅ H_n ⋊ C_n`, with `H_n` Higman's group
    (`baumslag-gersten-group-maps-onto-higman-groups`). So `BG ↠ H_4 ⋊ C_4`, and every
    homomorphism sending `t` to an element of order at most `3` kills `a`.
  - **Germinal-twist rigidity in `SV_G`** (lane argument, sharpening the twisted
    Brin--Thompson entry above). Let `γ_κ(h) ∈ G` be the germinal twist of `h ∈ SV_G` at `κ`,
    a cocycle. Global twists `τ_g`, `τ_h` are conjugate in `SV_G` iff `g ~ h` in `G`. For `⇐`,
    use `τ_k`. For `⇒`, if `f τ_g f^-1 = τ_h`, evaluate germinal twists at `f(κ)` for a
    constant point `κ`: `h = γ_κ(f) g γ_κ(f)^-1`. Consequently, a homomorphism `φ : BG → SV_G`
    with `φ(a) = τ_α` and `φ(b) = τ_β` gives `β = λ α λ^-1`, where `λ = γ_κ(φ(t))`, and
    `β α β^-1 = α^2`. So `a ↦ α`, `t ↦ λ` is a homomorphism `BG → G`, whether or not `φ(t)`
    fixes `κ`. If `φ` is injective on `<a, b>`, then `<α, β> ≅ BS(1,2)`.
  - **What this means for a design.** A global-twist host `SV_G` needs a type (A) actor `G`
    containing a quotient of `BG` in which `BS(1,2) = <a, t a t^-1>` survives. `G = BG` is
    excluded. `H_n ⋊ C_n` for `n ≥ 4` is such a quotient, but a type (A) actor containing
    `H_n` would already put `H_n` into the finitely presented simple group `SV_G`, which is
    open (for `n = 4` it is the `H4` test case). Designs that dodge the constraint must realize `a` or `b` by
    elements that are not global twists.

- **Stable permutation over `BS(1,2)` edges (reduction, 2026-09-18).**
  `baumslag-gersten-splits-over-bs12-edges`: `BG ≅ K*_ψ` with `K = ⟨a_0, a_1, a_2⟩` the height-two
  tower and edges `B_0 = ⟨a_0, a_1⟩ → B_1 = ⟨a_1, a_2⟩`.
  - Unlike the cyclic splitting, the edge `B_0` can be orbit-finite. On
    `W = ±1/3 + Z[1/2]`, an orbit on which `2V_τ` acts with type (A), `B_0` is transitive.
  - Any bijection `π` with `π(r + 1) = 2π(r)` realizes the edge map.
  - So `BG ∈ B_A` follows from two things: a type (A) actor containing `K` with
    `a_2 = π a_1 π^-1`, and faithfulness of `Γ*_ψ` on `W`.
  - `a_2 ∉ 2V_τ`, by entropy. The actor `Γ*_ψ ⊋ BG` is consistent with the global-twist
    constraint above: it contains `BG` itself, not only a quotient.

- **The base `K` reduces to one local configuration (reduction, 2026-09-18).**
  `higman-chain-group-pbh-iff-chain-configuration` (lane proof, unreviewed): `K ≅ G_1`, the
  vertex group of Higman's group, and `K ∈ B_A` iff some `B_A` group (equivalently some
  finitely presented twisted Brin--Thompson group) contains `a, b, c` with `a^-1 b a = b^2`,
  `b^-1 c b = c^2` and `c` of infinite order. So `BG ∈ B_A` needs such a configuration. None
  exists in a linear, quasi-linear or metabelian group, and the amalgam and identity-edge
  closure steps never create one (`pbh-amalgams-over-centralizer-separated-edges`, item 4).
  The HNN step `K -> K*_ψ` is covered by item 2 of that node once a `B_A` group contains `K`
  with the edge map realized by conjugation and a centralizer-realized separator.

- **Conjugating overgroup: `BG` reduces to Higman's group (reduction, 2026-09-18).**
  `baumslag-gersten-pbh-reduces-to-higman-group-and-a-lamp-wreath` untwists `BG` along
  `t ↦ τ u` into the identity-edge extension `Γ *_(⟨a_0⟩)(⟨a_0⟩ × Z)`, for any `Γ ∈ B_A`
  containing `H_4 ⋊ C_4`. So `H_4 ∈ B_A` plus the lamplighter `Z/2 wr_(Γ/⟨a_0⟩) Γ ∈ B_A` gives
  `BG ∈ B_A`. Every conjugating overgroup contains such a Higman-type quotient.

**Literature (checked 2026-09-13).** BBMZ arXiv:2306.16356v3 (Problem 5.3, text
lines 823–849) does not name `BG`. It lies in item (9), one-relator groups
without torsion. Remark 5.4 records that Bux--Llosa Isenrich--Wu settled items (4),
all Baumslag--Solitar groups, and (8), free-by-cyclic groups; `BG` is in neither class.

See `research/artifacts/bh-baumslag-gersten-2026-09-12.md` for the host table,
and `research/artifacts/bh-bg-similarity-hosts-2026-09-12.md` for the
Thompson-like and Röver--Nekrashevych hosts.
