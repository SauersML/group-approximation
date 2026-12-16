---
rg: 2
id: bounded-compiler-for-fp-monoids-proof
kind: route
title: Machine configurations as paths in a small quiver, a validator that pins down genuine inputs, and normal forms chosen from finite components of reversible configuration graphs
target: bounded-compiler-for-fp-monoids
requires: []
---

Let `𝕄` be a deterministic one-tape Turing machine for `f_η`, computed from `η`. Its tape is indexed by
`0, 1, 2, …`, and a left move at `0` stays at `0`. The input is written from cell `0` on and is followed by blanks.
`𝕄` halts exactly on the domain of `f_η`, and then the word
from cell `0` up to the first blank is a word over `Σ` and is the value.

## 1. Letters, sectors, grade

A **cell** is a pair (base, tag). The base lies in `Σ ⊔ {C, D, W}`. Cells with base in `Σ` are *anchors*. A tag is a
tuple (read bit, filled bit, work symbol of `𝕄`, out bit, output mark in `Σ ⊔ {none}`). The *clean* tag is
`(0, 0, blank, 0, none)`. A bare base denotes the clean cell.

**Letters of `X_η`:** `Ω, α, ω`; two copies `b^L, b^R` of each cell `b`; and *heads*, which are `Q, P, Z`, the
validator heads `I, J, J', S, V`, and finitely many machine heads (Section 3). View the letters other than `Ω` as arrows
of a quiver on vertices `O, L, R`: `α : O -> L`, `ω : R -> O`, `b^L : L -> L`, `b^R : R -> R`, and every head
`L -> R`. A word is read from left to right. It is a *path* if the target of each letter is the source of the next one.

**Zero relations (R0).** `Ωx = xΩ = Ω` for all letters `x`, and `xy = Ω` if `x, y ≠ Ω` and `xy` is not a path.

Cut a nonempty path at every occurrence of `ωα`, between `ω` and `α`. The pieces are its **sectors**. A path that
leaves `R` for `L` must pass through `ωα`, so a sector has at most one head. A sector with a head has the form
`[α] (left cells) (head) (right cells) [ω]`, with optional `α`, `ω`. A sector is **full raw** with *payload* `u ∈ Σ*`
if it is `raw(u) = α Q u^R ω`, with `u^R` clean.

**Grade.** `γ = 0` on `Ω` and on cells of base `W`; `γ = 2` on cells of base `C`; `γ = 1` on all other letters.

## 2. The relations around `Q`, `P` and the validator

    (R1)  Q a^R = a^L Q                                        (a ∈ Σ)
    (R2)  Q ω α Q = C^L P D^R,     P D^R = W^L P D^R,     P D^R = I D^R
    (R3)  W^L I = I W^R,    C^L I = J C^R,    a^L J = J a^R,    α J = α J',
          J' a^R = a^L J',  J' C^R = C^L S,   S W^R = W^L S,    S D^R = D^L V,
          V a^R = a^L V,    V ω = q_0 ω                        (a ∈ Σ)

All cells here are clean. Relations (R3), read from left to right, are called *validator steps*. `q_0` is a machine head.

An **entry** is a sector with head `I` whose next letter is the clean `D^R`.

## 3. The machine

**Machine steps** have one of the following forms, where `b, b'` are cells with the same base.
- A *right-reading* head `q` has steps `q b^R -> b'^L q'`, `q b^R -> q' b'^R`, `q ω -> q' ω`.
- A *left-reading* head `q` has steps `b^L q -> q' b'^R`, `b^L q -> b'^L q'`, `α q -> α q'`.

Each head has one reading side and at most one step for each letter it can read there. The relations (R4) are the
equalities given by all machine steps. Validator steps and machine steps together are the **internal steps**.

**The program.** *Rewind* means: a left-reading head crosses every cell unchanged (`b^L q -> q b^R`), and at `α` it
changes to a prescribed right-reading head. *Scan for a property* means: a right-reading head crosses unchanged the cells
without the property; at the first cell with the property it performs a prescribed step; at `ω` it performs a prescribed
step or has none (then we say it is stuck). Finite information (a letter `a`) is carried in the head. Different places in
the program use different heads.

- *Start.* `q_0 ω -> ρ ω`, where `ρ` starts the first rewind. This is the only step of `q_0`. The only internal step
  that produces `q_0` is `V ω -> q_0 ω`. No machine step produces a validator head.
- *Copy.* Rewind. Scan for an anchor with read bit 0. If one is found, with base `a`, set its read bit to 1, rewind
  carrying `a`, scan for a `W`-cell with filled bit 0 (stuck at `ω`), set its filled bit to 1 and its work symbol to `a`,
  and repeat. If `ω` is reached, rewind, scan for a `W`-cell with filled bit 0 (stuck at `ω`), rewind, scan for the first
  `W`-cell (stuck at `ω`), and stop to its left in the initial state of `𝕄`.
- *Run.* For a state `p` of `𝕄` the right-reading head `q_p` reads only `W`-cells. If `p` is not a halting state, it
  applies the transition of `𝕄` to the work symbol: it writes, changes state to `p'`, and for a stationary move stays
  (`q_p b^R -> q_(p') b'^R`), for a right move crosses (`-> b'^L q_(p')`), for a left move gives `λ_(p') b'^R`. The
  left-reading head `λ_(p')` has the steps `c^L λ_(p') -> q_(p') c^R` for `W`-cells `c` and `c^L λ_(p') -> c^L q_(p')`
  for cells `c` of base `C`, and no others. If `p` is a halting state, `q_p b^R -> (rewind head) b^R` on `W`-cells `b`.
- *Read.* Rewind. Scan for a `W`-cell with out bit 0 (stuck at `ω`). If its work symbol is `a ∈ Σ`, set the out bit to
  1, rewind carrying `a`, scan for an anchor with output mark none (stuck at `ω`), give it the mark `a`, and repeat. If
  the work symbol is blank, cross all cells unchanged to the right up to `ω` and perform `q ω -> q_ok ω`. For other work symbols there is no step.
- `q_ok` has no internal step.

**(M)** *Consider the sector `Σ_0 = α x^L C^L (W^L)^s D^L y^L q_0 ω` with all cells clean, and run machine steps.*
- *If a sector ending in `q_ok ω` is reached, then `f_η(xy)` is defined, `|f_η(xy)| <= |xy|`, and in that sector the
  output marks of the anchors, from left to right, are the letters of `f_η(xy)` followed by `none`'s.*
- *If `f_η(xy)` is defined and `|f_η(xy)| <= |xy|`, then such a sector is reached for all large `s`.*

Indeed, Copy writes `xy` into the first `W`-cells, followed by at least one blank cell. Run is a faithful simulation
of `𝕄` on the `W`-cells `0, …, s-1`, and it is stuck if `𝕄` leaves them; the cell to the left of `W`-cell `0` has base
`C`. Read copies the value, letter by letter, to the first anchors, and is stuck if there are too few anchors or no
blank. For the second statement, take `s` larger than `|xy|`, `|f_η(xy)|` and every tape position visited.

**Exit and cleanup.**

    (R5)  q_ok ω = Z ω
    (R6)  b^L Z = Z a^R   for an anchor b with output mark a ∈ Σ;      b^L Z = Z   for every other cell b;
          α Z = α Q.

Read from left to right, (R6) are the *cleanup steps*. Exactly one applies to a sector with head `Z`, unless `Z` is
its first letter. Applied to the final sector in (M) after (R5), cleanup gives `α Q f_η(xy)^R ω = raw(f_η(xy))`: `Z`
moves left, so the letter of a marked anchor is placed to the left of the letters produced before.

The presentation `K_η` has the letters above and the relations (R0)–(R6). It is finite and computed without running
`𝕄`.

**Grades of relations.** Both sides of (R1)–(R5) have the same grade; for the first relation in (R2) this is
`1+1+1+1 = 2+1+1`, and `W`-cells have grade 0. Cleanup steps do not increase the grade. In (R1)–(R6) both sides are
nonempty paths with the same source and target. This holds for `b^L Z = Z` too.

## 4. Components

Internal steps act on sectors with a validator or machine head. They keep the presence of `α` and `ω`, the number of
cells and the sequence of bases. Only finitely many sectors share these data. Let `Comp(S)` be the weakly connected component
of `S` in the graph whose edges are the internal steps. It is finite and computable from `S` (without running `𝕄` to
completion). By construction each sector has at most one outgoing internal step.

**Lemma 1.** *A component contains at most one sector ending in `q_ok ω`. If there is one, the forward path of every
sector of the component reaches it.*

*Proof.* In a finite graph with out-degree at most one, every forward path ends in a cycle or at a vertex without
outgoing edge. Adjacent vertices have the same end, so it is constant on a component. A sector ending in `q_ok ω` has no
outgoing step. ∎

**Lemma 2.** *A component contains at most one entry. If it contains an entry `E` and a sector `S_ok` ending in
`q_ok ω`, then `E = α x^L C^L (W^L)^s I D^R y^R ω` for some `x, y ∈ Σ*`, `s >= 0`, with all cells clean, `f_η(xy)` is
defined with `|f_η(xy)| <= |xy|`, and cleanup of `S_ok` after (R5) gives `raw(f_η(xy))`.*

*Proof.* Sectors with a validator head have at most one incoming internal step. This is seen from the letter next to
the head:

| head | produced by |
|---|---|
| `I` | `W^L I -> I W^R`, so clean `W^R` follows |
| `J` | `C^L I -> J C^R`, so `C^R` follows; or `a^L J -> J a^R`, so an anchor follows |
| `J'` | `αJ -> αJ'`, so `α` precedes; or `J'a^R -> a^L J'`, so an anchor precedes |
| `S` | `J'C^R -> C^L S`, so `C^L` precedes; or `S W^R -> W^L S`, so `W^L` precedes |
| `V` | `S D^R -> D^L V`, so `D^L` precedes; or `V a^R -> a^L V`, so an anchor precedes |

An entry has no incoming step, since `D^R` follows its head. Let `E` be an entry, and follow its forward path. The
heads occur in the order `I, J, J', S, V`, and each moves in one direction, so the path leaves the validator heads or
stops after finitely many steps.

*Case 1: it stops at a validator head.* All sectors on the path have at most one predecessor and one successor, the
first has no predecessor and the last no successor. So the path is the whole component. By the table, `E` is its only
entry, and it contains no machine head.

*Case 2: it reaches `q_0`.* Then `I` crossed clean `W`'s and met a clean `C`; `J` crossed clean anchors and met `α`;
`J'`, `S` and `V` crossed the same anchors, `C` and the `W`'s, then a clean `D` and clean anchors, and `V` met `ω`. So
`E` has the displayed form, and its forward path contains the sector `Σ_0` of (M). If `E'` is another entry of the
component, then Case 1 does not hold for `E'`, since the component contains a machine head. So `E'` has the displayed
form as well. It has the same sequence of bases as `E`, which determines `x, s, y`. So `E' = E`.

If `S_ok` is in the component of `E`, then Case 2 holds, by Lemma 1 the forward path of `E` reaches `S_ok`, and (M)
gives the rest. ∎

## 5. The evaluator

**Normal form `ν(S)` of a sector `S`.** It is a path with the same source and target as `S`.
- (i) *No head:* `ν(S) = S`.
- (ii) *Head `Q`:* move `Q` to the left across clean anchors by (R1) as long as possible.
- (iii) *Head `P`:* if the next letter is not the clean `D^R`, `ν(S) = S`. Otherwise delete all clean `W^L`
  immediately to the left of `P`. If the letter before `P` is now the clean `C^L`, so that the sector is
  `X C^L P D^R Y`, put `ν(S) = ν(X Q ω) ν(α Q Y)`, using (ii). If not, `ν(S)` is the trimmed sector.
- (iv) *Head `Z`:* apply cleanup steps until none applies. If the head became `Q`, the result has the form `αQ…`, and
  this is `ν(S)`. Otherwise `ν(S)` is the last sector.
- (v) *Validator or machine head:* compute `Comp(S)`. If it contains an entry `E`, let `E_P` be `E` with `I` replaced
  by `P`, and put `ν(S) = ν(E_P)`. Otherwise, if it contains a sector `X q_ok ω`, put `ν(S) = ν(X Z ω)`. Otherwise
  `ν(S)` is the shortlex least element of `Comp(S)`, for an order of the letters of `X_η` fixed once and for all.

By Lemmas 1 and 2 this is well defined. It never calls `f_η`.

**The algorithm `N_η`.** `N_η(ε) = ε`. If `w` contains `Ω` or is not a path, `N_η(w) = Ω`. Otherwise let `S_1, …, S_t` be
the sectors of `w`, and form the path `ν(S_1)…ν(S_t)`. In its list of sectors replace each maximal block of `t >= 2`
consecutive full raw sectors, with payloads `u_1, …, u_t`, by `raw(f_η(u_1⋯u_t))`. Blocks of length one are not changed.

**(a)** is clear: `raw(u)` is a single sector with `ν(raw(u)) = raw(u)`.

**Derivations of `ν`.** `ν(S)` is obtained from `S` by relations of `K_η` without increasing the grade. In (v), paths in
the component use internal steps in both directions, which keep the grade, and `E = E_P` by (R2). Moving `Q`, deleting `W`'s
and the replacement `C^L P D^R = QωαQ` keep the grade, and cleanup does not increase it.

**(b)** The arguments of `f_η` are words `u_1⋯u_t` whose length is at most the number of anchors in `ν(S_1)…ν(S_t)`. This is
at most `γ(ν(S_1)…ν(S_t)) <= γ(w)`.

## 6. Proof of (c) and (d)

Assume (H1)_m and (H2)_m.

**Termination and derivations.** Let `γ(w) <= m`. By (b) and (H1)_m, `N_η(w)` is defined. If `w` contains `Ω` or is not a
path, then `w = Ω` by (R0), without increasing the grade. Otherwise it remains to derive the block replacement. Two full
raw sectors are multiplied as follows, by (R1), (R2), (R3), (R4), (R5), (R6):

    α Q u^R ω α Q v^R ω  =  α u^L Q ω α Q v^R ω  =  α u^L C^L P D^R v^R ω
      =  α u^L C^L (W^L)^s P D^R v^R ω  =  α u^L C^L (W^L)^s I D^R v^R ω
      =  α u^L C^L (W^L)^s D^L v^L q_0 ω  =  (sector ending in q_ok ω)  =  raw(f_η(uv)).

Here `|uv| <= m`, so by (H1)_m and (M) a suitable `s` exists. The grade does not increase. For a longer block repeat this
from the left. By (H2)_m, `f_η(f_η(u_1⋯u_i) u_(i+1)) = f_η(u_1⋯u_(i+1))`, since `|u_1⋯u_(i+1)| <= m`.

**Invariance.** Let `w = pℓq` and `w' = pℓ'q`, where `ℓ = ℓ'` is a defining relation and `γ(w), γ(w') <= m`. We show
`N_η(w) = N_η(w')`. If `ℓ = ℓ'` is in (R0), or `p` or `q` contains `Ω`, both values are `Ω`. Otherwise `ℓ, ℓ'` are nonempty
paths with the same source and target. So `w` is a path iff `w'` is, and if not, both values are `Ω`. Let both be paths.

*Merge relation, `ℓ = QωαQ`, `ℓ' = C^L P D^R`.* Then `w` has consecutive sectors `XQω`, `αQY`, and `w'` has the sector
`X C^L P D^R Y` in their place. By (iii), `ν(X C^L P D^R Y) = ν(XQω) ν(αQY)`. The other sectors agree. So the values agree.

*All other relations* change one sector `S` of `w` into a sector `S'` of `w'`, and leave the others unchanged. It is enough
that `ν(S) = ν(S')`, except in the last case below.
- (R1): both have the same leftmost position of `Q`.
- `P D^R = W^L P D^R`: both have the same trimmed sector.
- `P D^R = I D^R`: the sector with `I` is an entry, and by Lemma 2 it is the only one in its component. By (v) its normal
  form is that of the sector with `P`.
- (R3), (R4): `Comp(S) = Comp(S')`.
- (R6): `S'` is obtained from `S` by its only cleanup step, so (iv) gives the same result. For `αZ = αQ` the sector `S'` has
  head `Q` directly after `α`; then (ii) changes nothing, and `ν(S') = S' = ν(S)` by (iv).
- (R5): `S = X q_ok ω`, `S' = X Z ω`. If `Comp(S)` has no entry, then `S` is its only sector ending in `q_ok ω`
  (Lemma 1), and `ν(S) = ν(XZω)` by (v). If `Comp(S)` has an entry `E`, then by Lemma 2
  `E = α x^L C^L (W^L)^s I D^R y^R ω` is clean, `f_η(xy)` is defined, and `ν(S') = raw(f_η(xy))`. By (v) and (iii),
  `ν(S) = ν(E_P) = ν(α x^L Q ω) ν(α Q y^R ω) = raw(x) raw(y)`. Let `u` and `u'` be the products of the payloads of the
  full raw sectors immediately before and after this place, as far as they are consecutive (`u = ε`, `u' = ε` if there
  are none). They are the same for `w` and `w'`. The block of `w` is replaced by `raw(f_η(u x y u'))`. The block of `w'`
  is replaced by `raw(f_η(u f_η(xy) u'))` if there is at least one neighbour, and is `raw(f_η(xy))` if there is none. By
  (b), `|u x y u'| <= γ(w) <= m`, so (H2)_m says that the results agree. (`u = u' = ε` can mean that there is no neighbour or
  that all neighbours have empty payload. In the second case the values are `raw(f_η(xy))` and `raw(f_η(f_η(xy)))`, which agree
  by (H2)_m too.) All other blocks agree.

**Contexts.** Let `N_η(u) = N_η(v)`, `γ(u), γ(v) <= m` and `γ(xuy), γ(xvy) <= m`. The derivation from `u` to `N_η(u)` has
grades at most `γ(u)`. In the context `x(−)y` all its words have grade at most `γ(xuy) <= m`. By invariance
`N_η(xuy) = N_η(x N_η(u) y)`. The same holds for `v`. So `N_η(xuy) = N_η(xvy)`. This proves (c).

**(d)** If the hypotheses hold for all `m`, then any derivation in `K_η` has bounded grade, so words equal in `K_η` have
equal `N_η`-values by invariance. The converse holds because `w = N_η(w)` in `K_η`. The last formula is the definition of
`N_η` on two consecutive full raw sectors. ∎

**Credit.** The construction is that of the source cited in the claim, rewritten here with every step checked.
