# P7, remaining part: design

Status: paper design, nothing here is checked in Lean. "[3d]" is the dimension-three proof,
sections 5 and 6. Section 9 lists what this design does **not** close; read it first.

`k = 2` throughout. `c★`, `r₀`, `r₁`, `N₀`, `K` are absolute. Choose them in this order:
`N₀ ≥ 20`; `r₀ ≥ 4 √N₀ + 4`; `r₁ = r₀ / 2`; `K`; `c★` large; then `β` large; then `L` large.
`l = C_l log₂ L`, `l₁ = 5000 (l + 1)`, `ρ₀ = ⌈log L⌉`, `m = C_m log L`.

## 0. Ideas that make the formalization small

1. **Strips carry no geometry.** A whole defect block is one object `B`. Its strip code is
   `[sign, B₁, …, Bₙ₋₂, sign]`; `B₁` carries all of the weight, size and displacement. So
   `Strips.ok b` is "`b` is the code of a block", injectivity is trivial, and the tail bound comes
   from `Strips.small_tail_of_count` with a count of blocks.
2. **Size is ours.** `sz B = K · (excess B + Σ_{R∈D} |R|)` with `K` large. This gives
   `n + |s| + 2 ≤ sz B`, hence `Strips.Good.d_le`, including the diagonal band of PLAN.md.
3. **The reference weight is a translated large box**, never the plane. No limits are needed.
4. **`rho` is defined as the true ratio** (mass of the class / reference weight). `hup`, `hlow` are
   then one estimate on `|Θ^Q − Θ♭|`.
5. **`abs_logRho_sub_le` is not used.** It bounds `log rho` of one interface `U`, whose walls
   include the standard groups; here the standard groups are already summed out, so the two boxes
   have to be compared on `Θ_R` (lemma L9).

## 1. Fields

Fix the staircase `g = stair a₀ c₀ M` of the stage (`M = L+1`, `a₀ = M − ⌈i/2⌉`,
`c₀ = M − ⌊i/2⌋`), so `T = i`, `Y = c₀ − a₀ ∈ {0,1}`. For a cell `x` put
`tm x := x 0 − x 1 − (a₀ − M)` (time of its centre) and `sm x := x 0 + x 1 + 1`.
A **path** is `σ : ℤ → ℤ` with `|σ (t+1) − σ t| = 1`. Its column field is
`diag σ x := flat (if σ (tm x) < sm x then 0 else 1)` (parity gives `σ (tm x) ≠ sm x`).
The path `p → q` of the outer step is `σ 0 = a₀ + M`, `σ T = M + c₀`; outside `[0,T]` it follows
the two rays (`σ t = σ 0 − t` for `t ≤ 0`, `σ t = σ T + (t − T)` for `t ≥ T`).

A class `κ = (b₀, S)` with `Special g Q b₀ S` is the same thing as its field
`a := compose b₀ S` (`b₀ = baseWall`, `S` = the walls of `a`), where `a` satisfies `IsConfig g a`
and every finite wall of `a` is in the group of `rest a` (`exists_special_group`). Write
`N u := Groups.load Groups.plaqs (insert b₀ S) u`.

**L1 (field ↔ class).** `compose` is injective on pairs with `Special g Q`, and for a field `a`
with the two properties above, `(rest a, family a)` is `Special g Q` if `a` agrees with `g`
off `Q`. Then `stepClass g Q H M (rest a) (family a)` is nonempty under `Low g (H/4) a`.
*Use:* `decomposition`, `stepData_stair`, `exists_config` (Slab, with `𝒯 = ∅`).

## 2. Decorations

`Θ^Q_R κ := Theta g Q H M β b₀ S R`.

**L2 (support).** `Θ^Q_R κ = 0` unless `R` is nonempty and `FootLinked R`.
*Sketch:* `ownC` is over `Phi Q H`. In `clC`, `csupp` of a cluster is connected: fats of allowed
groups are linked, feet in `Phi` are linked, and a bad pair has intersecting supports
(`suppC_meet`). A cluster which splits into two compatible parts has `cluster = 0`.

Define the relevance weight
`n_R κ := #{bad plaquettes q of walls of insert b₀ S with cells within r₁ of R}
          + Σ_{u : N u > N₀} #{w ∈ R | gap u w ≤ 2 √(N u)}`,
`ψ_R := exp (−c★ |R| / 2)`, `x_R κ := ψ_R · n_R κ`.

**L3 (irrelevant sets).** If `n_R κ = 0` and `n_R κ' = 0`, and near `R` (within `r₁`) both fields
are flat of heights `h`, `h'`, then `Θ^Q_R κ = Θ^Q_R κ'`; hence both are `0`.
*Sketch:* `theta_congr`. `h1`: `n_R = 0` means no cell `u` with `N u ≠ 0` has
`gap u R ≤ √(N u) + 2`, so a group with fat in `R` is `FarApart` from both. `h0`, `h2`: feet in
`R` see the same spins up to a vertical shift (`fval_shift`). Compare with flat height 0
(`theta_flat`); height 1 needs `theta_congr` with `g' = 1`, `b₀' = flat 1`, and `fval_shift`.

**L4 (bound).** `|Θ^Q_R κ| ≤ x_R κ`.
*Sketch:* if `n_R = 0`, L3 (take the flat height found next to `R`; `R` is connected and no
plaquette is near, so the height is constant). Else `exists_theta` with `c := c★`:
`|Θ| ≤ (2 + C|R| (1 + Σ_{v∈grow R} N v)) e^{−c★|R|}` and
`Σ_{v∈grow R} N v ≤ C' |R| n_R` (cells with `N ≤ N₀` contribute `≤ N₀` each; a cell with larger
`N` has its plaquettes next to `R`, counted in the first term, each at most 9 times). So
`|Θ| ≤ C'' |R|² n_R e^{−c★|R|} ≤ x_R`.

**Reference box.** `Qref := ` the cube of side `10 L`; `anchor R` := lex-least cell of `R`;
`v R := centre − anchor R`. For a field `a`,
`Θ♭_R a := Theta (g(· − v)) Qref H M β (class of a(· − v)) (R + v)`.
By definition `Θ♭_{R+u} (a(· − u)) = Θ♭_R a`. Apply L3, L4 to `Θ♭` as well (same proofs).
Env: `Sizes 2 (10L) H M Qref` holds, `8·3·|Qref| ≤ H` since `32768 L³ ≤ H`.

**L5 (equivariance).** Let `φ` be (i) a translation of cells by `w`, or (ii) the reflection
`x ↦ (−x 1 − 1, −x 0 − 1)` composed with the height flip `a ↦ (z ↦ 1 − a (−z − 1))` (check the
off-by-one against `flat`: it must send `flat h` to `flat (c − h)` with `c = 1`, so that heights
0 and 1 swap). Then `Theta g Q H M β b₀ S R = Theta (φ g) (φ Q) H M β (φ b₀) (φ S) (φ R)`.
*Use:* `fval_translate` / `cutSum_translate`; for (ii) the same with a reflection of bonds.
*Sketch:* `φ` induces bijections of bad plaquettes, walls, groups (`load`, `FarApart`,
`groupExcess` invariant), `pool`, `Phi`; `fC` by transport of clusters; then `Z` and `cluster`
are natural under an injective map of particles (`mob_congr` plus `Finset.sum_image`).

**Positive weights.** `q_R a := exp (Θ♭_R a + x_R a) − 1 ≥ 0` (`decoration_weight`).
`𝓡 a := {R | FootLinked R, |R| ≤ ρ₀, n_R a ≥ 1}` (finite on a finite stretch of the field).
`exp_sum_eq_decorations` gives
`exp (Σ_{R∈𝓡} Θ♭_R) = exp (−Σ_{R∈𝓡} x_R) · Σ_{D ⊆ 𝓡} Π_{R∈D} q_R`.

**L6 (the x-part is local).** `Σ_{R ∈ all linked, |R|≤ρ₀} x_R a = Σ_{plaquettes q} ψ̄ (dir q)
+ Σ_{u : N u > N₀} χ (N u)` with `ψ̄ d := Σ_{R near q} ψ_R ≤ e^{−c★/4}` and
`χ n := Σ_{R} ψ_R #{w∈R | gap 0 w ≤ 2√n} ≤ e^{−c★/4} n`. Both vertical directions have the
same `ψ̄` (swap of coordinates). *Sketch:* swap the sums; translation invariance; count of
linked sets through a cell (`LinkedSets`).

## 3. Clear times, blocks, gluing

`Clear (a, D) j`: there is a path `σ` such that
(a) `a x = diag σ x` for all `x` with `|tm x − j| ≤ r₀`, and all pieces there are path faces;
(b) no `u` with `N u > N₀` and `w` with `|tm w − j| ≤ r₀`, `gap u w ≤ 2√(N u)`;
(c) no `R ∈ D` has a cell `w` with `|tm w − j| ≤ r₀`.
`ClearF a j` := (a) and (b).

A **block** of duration `n ≥ 2` is `B = (n, s, a, D)`: `a` a field on the translate-normalized
base (`σ 0 = 0` at cell time 0, `σ n = s`), `Clear` at `0` and `n` with the straight extension
(each end continued by copies of its first/last step), `Clear` at no `j ∈ (0,n)`,
`D ⊆ 𝓡 a` with cells of times in `(r₀, n − r₀)`, every finite wall linked to the infinite one.
`e₁ B`, `e₂ B ∈ {±1}` := the first and last step. A **sign** is a single step.
Clearness at `0`, `n` forces `n ≥ 2 r₀ + 1 ≥ 3` for a defect.

`exc B :=` (vertical wall plaquettes) + (wall horizontal plaquettes minus projected cells) − `n`
(= `m(interface) − n`, Lean: `cost` of the field over a box minus that of `diag`).
`E B := exc B + Σ_{R∈D} |R|`, `size B := K · E B`.

**L7 (shape).** For a defect block: `E B ≥ 1`, `n ≤ C (exc B + Σ|R|)`, `|s| ≤ C (exc B + n)`,
`n + s` even. Hence `n + |s| + 2 ≤ size B` for `K` large.
*Sketch ([3d] "Defects are rare"):* each strip `j<t<j+1` has a vertical plaquette (heights at its
two far ends differ); a strip with exactly one and no horizontal wall plaquette is straight.
A projected cell is covered ≥ 3 times, so `exc ≥ (2/3)(#plaq − n)`. A time not clear is within
`r₀ + 1` of a non-straight strip, of a cell of some `R ∈ D`, or of the `2√N`-disc of a large cell
(≤ `C N` strips, and that cell has ≥ `N/3` excess over ≤ 10 strips). `E = 0` means every strip is
straight, so every time is clear, impossible for `n ≥ 2`. Parity: `t + s = 2 (x-advance)`.

**L8 (cut and glue).** Let `κ` satisfy `ClearF` at `j_L < j_R` and `D ⊆ 𝓡` avoid both.
The clear times of `(a,D)` in `[j_L, j_R]` cut it into a list of signs and defects
`Bs` with `Σ n = j_R − j_L`, `Σ s = σ j_R − σ j_L`, and `D` = disjoint union of the `D B`
(translated) plus the parts before `j_L` and after `j_R`. Conversely, given end data
`e` (field and decorations outside `[j_L, j_R]`) and any list `Bs` with these two totals whose
glued field agrees with `g` off `Q`, there is exactly one `(κ, D)` with that cut.
Gluing: with `t_i = j_L + Σ_{h<i} n_h`, `y_i = σ j_L + Σ_{h<i} s_h`, on `t_i ≤ tm x < t_{i+1}`
put `a x := a_{B_i} (x − w_i)` where `w_i` moves `(time, s)` by `(t_i, y_i)` (parity).
*Sketch:* bad pieces of the glued field = union of the blocks' bad pieces, the straight parts
forming one path, so walls = the blocks' finite walls plus one infinite wall. Loads agree with
the block loads because plaquettes count only near their pieces. A link `gap u u' ≤ √N u + √N u'`
across a clear strip of width `2r₀` needs a load `> N₀` reaching into it, excluded by (b); so
links within a block persist and no new ones appear: the group property holds in both directions.
Heights at junctions are 0 above and 1 below in every block, so no vertical shift is needed.
`q_R`, `R ∈ D B`, equals the value on the block by L3/`theta_congr` (all cells with `n_R` are in
the block) and the definition of `Θ♭`.

## 4. The strip model

`𝔅 := {defect blocks with size ≤ l}` (finite by L11). `τ := 𝔅 × Fin l`.
```
code B : List (Bool ⊕ τ) :=
  .inl (e₁ B = 1) :: (List.range (n−2)).map (fun j ↦ .inr (B, j+1)) ++ [.inl (e₂ B = 1)]
q  (B,j) := if j = 1 then wt B else 1
sz (B,j) := if j = 1 then size B − (n B − 1) else 1
d  (B,j) := if j = 1 then s B − e₁ B − e₂ B else 0
ok b := ∃ B ∈ 𝔅, b = code B
wt B := exp (−β exc B − X B + ψ̄_v · n B) · Π_{R∈D B} q_R (a B)
```
`X B` = the right side of L6 restricted to the plaquettes and large cells of the block;
`ψ̄_v` = `ψ̄` of a vertical plaquette.

**S1.** `Strips.Good`: `q_pos` needs `q_R > 0`; take `D ⊆ {R | q_R > 0}` in the definition of
blocks (terms with `q_R = 0` vanish). `sz_pos`, `d_le` from L7.
**S2.** `bsize (code B) = size B`, `bdisp (code B) = s B`, `length = n B`, `W (code B) = wt B`,
and `code` is injective (`(B,1)` occurs since `n ≥ 3`).
**S3.** `S.IsDefect 1 l (code B)`: irreducible for `r = 1` (both end strips are `inl`; at every
inner `j` one of the strips `j−1`, `j` is `inr`), `1 < length`, size, parity, `ok`.
A sign strip has `W = 1`: for a sign the formula for `wt` gives `exp (−ψ̄_v + ψ̄_v) = 1`.

**L11 (count of blocks).** There is an absolute `c₁`, independent of `c★`, `β`, `L`, with
`#{B | E B = e} ≤ exp (c₁ e)`; so `#{b | IsDefect 1 l b ∧ bsize b = n} ≤ exp ((c₁/K) n)`.
*Sketch ([3d] §5):* by L7 `#plaquettes ≤ C e` and `n ≤ C e`. Start at the fixed point (cell time
0, `s = 0`). Code the infinite wall restricted to times `(0,n)` as a connected set of ≤ `C e`
plaquettes from the start (lattice animals, `LinkedSets`); add the finite walls along the tree of
links as in the count of groups (`GroupCount`): a new wall at distance ≤ `√N u + √N u'` is paid
by `C · max(N u, N u')`. The field is determined by the plaquettes (heights known at the start).
Then `D`: each `R` is a linked set within `2√N + r₁` of a plaquette cell: choose its anchor and
shape, `C^{|R|}` each, total `exp (c (e + Σ|R|))`. Feed `card_le_of_code`.

**S4 (weights).** `wt B ≤ exp (−a · size B)` with `a := min(β/2, c★/16)/K`.
*Sketch:* `q_R ≤ 2 x_R e^{2x_R} ≤ ψ_R^{1/2} exp (4 ψ_R^{1/2} n_R)`; `Σ_R ψ_R^{1/2} n_R` is
bounded by L6 with `c★/2` for `c★`, giving `≤ e^{−c★/8}(#plaq + Σ N) ≤ exp(−c★/16) · C e`.
`X ≥ 0`, `ψ̄_v n ≤ e^{−c★/4} C e`. So `log wt ≤ −β exc − (c★/4) Σ|R| + ε e`.
Choose `c★ ≥ 16 K (c₁/K + 38)` and `β` the same. Then `small_tail_of_count` and
`good_of_small` give `Kinds.Good`.

**S5 (`Kinds.Symm`).** `φ (B,j) := (mirror B, j)`, mirror = reflection (ii) of L5 applied to
field and `D`. It preserves times, sends `s ↦ −s`, negates `e₁, e₂`, keeps `exc`, `|R|`, and
`q_R` by L5. So `q`, `sz` are invariant, `d` is negated, `code (mirror B) = (code B).map
(flipS φ)`, which is the `okf` of `Strips.symm`.

## 5. Which classes, which words

`m := 10 l₁` (see 9.4). `j_L a` := least `j ∈ [m, 2m]` with `ClearF a j`; `j_R a` := greatest
in `[T − 2m, T − m]`.
`e` := end data (the field at times outside `[j_L, j_R]`). Put `T_e := j_R − j_L`,
`Y_e := σ j_R − σ j_L`.
`K_e := (S.kinds 1 l T_e Y_e l₁)`. Every word `w` over `K_e` glues (L8) to a field `a_w`;
`Fits w` := `a_w` agrees with `g` off `Q` and `Low g (H/4) a_w`.
`keys_e := image of {w ∈ K_e.full | Fits w}` under `w ↦ (rest a_w, family a_w)`
`Typ_e := {κ ∈ keys_e | every block of the field of κ (with D = ∅) has size ≤ l/2}`.
`X := {S.expand 1 l w | w ∈ K_e.full, Fits w}`; `parse` of `exists_wordModel_of_strips` is then
immediate, `dur`, `disp` by `wdur_kinds`, `wdisp_kinds`.

**L12 (reference weight).** For `x = expand w`, `w` fitting, with class `κ`:
`Σ_{x ∈ X over κ} W x = F_e · exp (−β m κ) · Σ_{D allowed} exp (−Σ_𝓡 x_R) Π_D q_R`,
`F_e > 0` depending only on `e`, where `m κ = cost(V₀ κ) − cost ∅` and allowed means: avoids the
strips at `j_L, j_R` and every block has size ≤ `l`.
*Use:* L8 (bijection decorations ↔ lists of blocks), L6 (additivity), `n`, `exc` additive.
Decorations on the two end sides sum to a factor of `e` alone.

Put `Z_all κ := exp (−β m κ + Σ_{R∈𝓡 κ} Θ♭_R κ)`.

**L13 (allowed decorations are most).** For `κ ∈ Typ_e`:
`c₀ F_e Z_all κ ≤ Σ_{x over κ} W x`, and for every fitting `κ`: `Σ_{x over κ} W x ≤ F_e' Z_all κ`
(same `F_e`, `c₀ > 0` absolute).
*Sketch:* the law `Π q / Π (1+q)` on `D ⊆ 𝓡` is a product of independent choices. Avoiding the
two junction strips has probability `≥ exp (−Σ_{R meeting them} q_R) ≥ 1/2` (the field is
straight there). A block larger than `l` with all field blocks `≤ l/2` needs decorations of total
size `≥ l/(2K)` chained to one field block: union bound `L · exp (−c★ l/(8K)) ≤ 1/4`.
The end factor: `F_e := Σ_{D on the ends} Π q` times `exp` of the x-part of the ends.

**`rho`.** `mass κ := Σ_{U ∈ stepClass g Q H L b₀ S} massOf β (ground g) (cylinder Q H H) U`.
`rho w := if Fits w then mass κ_w / (Λ_e · Z_all κ_w) else 0`, `Λ_e := exp C*_e` (L14).
`rho` is a function of the class, so `rho (expand w)` in `exists_wordModel_of_strips` is this.
`mass_typ κ := if κ ∈ Typ_e then mass κ else 0`. By L13,
`mass_typ κ = Λ_e Z_all rho ≤ (Λ_e / (c₀ F_e)) Σ_{x over κ} W x rho x`: this is `mass_le`.
`key w := κ_w` if fitting, else any element of `keys_e` (`rho = 0` there).
For P8 the converse `mass κ ≥ (Λ_e/F_e) Σ W rho` also holds by L13.

**L15 (assembly lemma to add).** `exists_wordModel_of_strips` must export its data:
`∃ M, M.key = fun w ↦ key (S.expand r l w) ∧ M.rho = fun w ↦ rho (S.expand r l w) ∧
M.b = b / S.lam r l ^ T` (same proof, stronger conclusion).

## 6. `hup`, `hlow`

**L9 (two boxes).** `Q ⊆ Q'`, both with `Env`, `R` linked, `d := gap R Qᶜ ≥ 1`:
`|Θ^Q_R κ − Θ^{Q'}_R κ| ≤ x_R κ^{1/2} · exp (−c★|R|/8 − β d/64)`.
*Sketch.* If `n_R = 0` both vanish. `ownC` is equal (`R ∈ Phi Q H`, `fval_eq_plane`). For `clC`
(class and flat): by `sum_cluster` and Möbius inversion,
`clC R = Σ_{R'⊆R} (−1)^{|R∖R'|} log Z(P|R')`, `P|R'` = polymers with support in `R'`.
These polymer sets are the same for `Q` and `Q'` (`mem_pool_iff`, `IsAllowed`, `Phi`).
Feet inside `Q` give the same `fC` (`fval_eq_plane`), so `rest` is equal and only the group
activities differ, by `exp (−Σ_{F ∈ Phi Q' \ Phi Q} DC F G)`. Such a feet meeting `G ⊆ R` has
`≥ d` cells, so the sum is `≤ |fat G| e^{−β d/16}` (`abs_fC_le`). Interpolate
`w_s = w + s (w' − w)`; the bounds of `abs_vw_le` hold for all `s ∈ [0,1]`, so
`d/ds log Z = Σ_A (w'−w)_A · Z(P ∖ nbr A)/Z(P)` with `Z ratio ≤ e^{|supp A|}` (from the
pointwise bound of `exists_gas`, `c ≥ 1`). With `exists_sum_le`:
`|Δ log Z| ≤ |R'| e^{−β d/32}`. Hence `|Δ clC| ≤ 2^{|R|+1} |R| e^{−β d/32}`. Also
`|Δ clC| ≤ 2 (bound of L4)`. Take the geometric mean; `c★` absorbs `2^{|R|/2}`.

**L10 (sum over R).** For two fields `a, a₀` with the same ends, both fitting:
`|log rho(a) − log rho(a₀)| ≤ C₀ + ε Σ_{u ∈ cells(a) ∪ cells(a₀)} (1 + N u)
 (exp (−d u / 4) + 1_{d u² / 16 ≤ N u})`, `d u := gap u Qᶜ`, `cells` = middle cells with `N ≠ 0`,
`ε = e^{−c★/32}`.
*Sketch.* `true_mass_near` (both sides) + `sum_stepWeight_eq_Z`/`exists_theta`:
`log mass = const + (−β m + Σ_{R∈rangeC} Θ^Q_R) ± 1`. So
`log rho = const' + Σ_{small R} (Θ^Q_R − Θ♭_R) + Σ_{|R|>ρ₀} Θ^Q_R ± 1`.
Large `R`: `Σ ≤ (total load) · e^{−c★ρ₀/4} ≤ L^9 e^{−c★ log L/4} ≤ 1`.
Small `R` with no relevant middle cell of `a` or `a₀`: the two fields agree near `R`, so the
terms cancel (`theta_congr`). Small `R` relevant to `u`, `R ⊆ Q`: L5 turns `Θ♭_R` into
`Θ^{Q'}_R` for a translate `Q'` of `Qref` containing `Q`; apply L9 and
`d R + |R| + 2√(N u) + r₁ ≥ d u`. `R ⊄ Q`: bound each term by L4 and use the same inequality with
`d R = 0`. In both cases: either `2√(N u) ≥ d u / 2`, i.e. `N u ≥ d u²/16`, or
`|R| + d R ≥ d u/2 − r₁`. Sum over `R` through `u` with `exp(−c★|R|/8)`.

**L14.** Take `a₀` := the field of a word of signs only, the most balanced one, and
`C*_e := log (mass a₀ / Z_all a₀)`. Its own sum in L10 is `≤ C` (cells at time `τ` from an end
have `d ≥ τ/4 − C`). So `|log rho a| ≤ C₀' + ε Σ_{u∈cells a} (…)`.

**L16 (`hup`, `hlow`).** With `κ = 4096`, `a = 1`, `b = 1`, for fitting `u ++ v` with `K.Win u`:
`|log rho (expand (u++v))| ≤ C0 + 2ε' · K.cost2 4096 u v`.
*Sketch.* Assign each cell to the letter whose strip contains its time: `M_j := ε'' Σ_cells (1+N)`,
`≤ K.sz u[j]` for `K` large; `d_j` := least distance from letter `j` to the two **near** sides
(top and left for `u`, bottom and right for `v.reverse`). `cellTerm M (min d d') ≤ cellTerm M d +
cellTerm M d'`. Near sides: from the junction point `(x₀,y₀)` inside `Q`, after time `τ` the path
is `(τ+Δσ)/2` to the right and `(τ−Δσ)/2` down; for `j ≥ K.lastFast u` the prefix of `j+1`
letters is not fast, so `|Δσ| ≤ 3τ/4` and both are `≥ τ/8`; cells are within `sz` of the path
point, so `d_j ≥ τ_j/8 − sz`. Far sides: `Win u` gives `τ ≤ T_e/2 + 4l + 2`, so their distance
is `≥ T_e/32`, contributing `≤ Σ M e^{−T_e/128} ≤ 1`, with no indicator since `M ≤ l < d²/16`.
Apply `cellSum_le_cost2`. Then
`hup : rho ≤ exp (C0 + ε* cost2)` (non-fitting: `rho = 0`);
`hlow : exp (−(C0 + ε* cost2)) ≤ rho` needs `Fits (u++v)` for regular words and their `ker`
images:
**L17.** If `K.Regular (u++v)`, or `u++v` is a `ker`-image of a regular `x`, then `Fits (u++v)`.
*Sketch:* regular: no fast beginning from time `l₁/2` to half way, from both ends, so the path
stays `≥ τ/8 − 5 l₁` inside; defects have size `≤ l` and near the ends the total size is
`≤ 5 l₁` (`Light`). A defect or sign closer than that to the side through `p` lies in the first
`~l₁` time, where it could cross the top side: **this needs quiet ends and is not automatic**, see
9(4). `ker` images replace the ends by signs, a monotone path inside the square.

## 7. Weight comparison, in one line
(special group weight) `mass κ` = `Λ_e Z_all rho`, and `Λ_e Z_all rho ≤ b · Σ_{words over κ}
wwt · rho` with `b = Λ_e / (c₀ F_e λ^{T_e})` (`wwt_kinds`: `wwt w = λ^{T_e} W (expand w)`).

## 8. Assembly

For `n ≥ 6`, `F` bounded in `[lo,hi]`, `keys := ⋃_e Typ_e`:

**L18.** (variant of `mass_mul_vari_le_of_model`) With `M : WordModel K keys' mass_typ`,
`keys ⊆ keys'`, `mass_typ` = `mass` on `keys`, `0` off it:
`(Σ_keys mass) Var_keys(meanOf F) ≤ M.b * (M.total * variance (trueLaw M.rho) (classMean …))`.
*Proof:* `WordModel.mass_mul_vari_le` with `keys'`, then restrict: for the mean `m` over `keys'`
weighted by `mass_typ`, `mass_mul_vari_le_sum` on `keys`.

Steps, in order (`keys := ⋃_e Typ_e`, a disjoint union):
1. `mass_mul_vari_biUnion` over `κ ∈ keys`: variance = Σ mass κ · Var(F | κ) + Σ mass-weighted
   variance of the class means `g κ`.
2. First part: `exists_given_vari_le`, once, for all of `keys` (it gives `givenBound`).
3. Second part: split over `e` (again `mass_mul_vari_biUnion`, on the set of classes):
   Σ_e mass(Typ_e) · vari(Typ_e, g) + `E₃`, `E₃` := variance of the means over end data
   (**open**, P8).
4. For each `e`: L18, then `variance_le_wordBound` with `ρ := M.rho`, `ε := ε*`, `C0`,
   `κ := 4096`, `Symm` from S5, `K.Good` from S4, `hup`/`hlow` from L16, and
   `g w := classMean …` as in `WordModel.lean`.
`M.b * M.total ≤ C · mass(keys_e)` by L13, so the word terms stay mass-weighted.
`exists_step_vari_le` itself takes one `WordModel` whose mass is `mass` on all its keys; with the
typicality restriction and end data, state a new theorem from the four steps (same ingredients).
Atypical classes are added at the end by their probability (9.3).

## 9. Not closed here (be honest before building)

1. **`Kinds.Good.Y_le : |Y| ≤ 1` is too strong.** `Y_e = σ j_R − σ j_L` can be `O(m)`: walls
   linked at the ends cannot be excluded (probability `e^{−cβ}`, not `L^{−c}`), so the junctions
   must be inside. Change to `|Y| ≤ K.l₁` (also in `good_of_small`). Uses: `LawFinal.exact_none0`,
   `choose_middle_ge`, `LawGap.exact_eq`, one bound in `Moves.lean`, `free_mass_ge` in
   `TrueStep.lean`. The loss is `exp (C Y²/T) ≤ L^C`; `exact_none0_ge` and `free_mass_ge` change
   their constants and so does `wordBound`. Do this first.
2. **Variance between end data `E₃`** and **short steps `T < C₃ log L`** (no word model): both need
   the path comparison of P8 (redraw a stretch of length `O(log L)`), [3d] "Short steps".
3. **Atypical special groups** (no clear time within `m`, or a block larger than `l/2`): need
   true probability `≤ L^{−c}`. Route: `mass ≤ e^{C + ε Σ size} Λ Z_all` (L10, crude) and the
   count L11 with block size unrestricted. Not designed in detail.
4. **L17 near the ends.** A regular word may start with a defect which leaves the square, so
   `rho = 0` while `hlow` asks `rho > 0`. Fix either by strengthening `Kinds.Regular` with
   `Quiet` (check `sum_bad_le`: the probability of a defect among the first `l₁` letters is only
   `ε l₁`, **not small**), or better by taking `m ≫ l₁`: choose the junctions at depth
   `j_L ∈ [m, 2m]` with `m = 10 l₁`, so the junction is `≥ m/8` inside the square and no letter
   of a regular word (size `≤ l`, total near an end `≤ 5 l₁`) can reach a side. The end data then
   have length `O(log L)`, still fine for P8. **Use this second choice**; in section 5 read
   `[m, 2m]` and `[T−2m, T−m]`. It needs a typical path at depth `m` (`p`'s side reached only
   after a slow path), added to the typicality in 3.
5. **Likely hardest in Lean:** L8 (cut and glue of walls), L11 (count), L5 (equivariance), L9.
   L11 has no existing Lean lemma that applies as stated.
6. Constants in L7, L11 (`C`, `c₁`, `K`) were argued as in the paper, not computed. L2's claim that
   fats of allowed groups are linked, and L5's reflection formula, should be checked first.

## 10. Changes made while formalizing

* **9.1.** `Kinds.Good.Y_le` is now `|Y| ≤ 1 + l₁ / 100`, not `|Y| ≤ l₁`: the words of
  `free_mass_ge` begin with `|Y|` signs in front, which costs `2^{-|Y|}`. So typicality must ask
  `|Y_e| ≤ l₁ / 100`. Constants: `h2` is `(T+1)² exp(2 − 5T/1000)`, the margin of `h3` is
  `3 l₁ / 100`.
* **L1** (`Stepped/Field.lean`) goes through `existsUnique_sites`: it needs `IsInterface a`,
  `Low g H a` (not `H/4`), and no standard groups.
* **L3** (`Stepped/Relevance.lean`) needs no flat heights: `n_R = 0` gives `¬MeetsS` and
  `FarApart` directly. The only condition on the constants is `√N₀ + 1 ≤ r₁`.
* **L4** (`Stepped/Bound.lean`): `c ≥ 24`; `Σ_{v ∈ grow R} N v ≤ 9 |R| n_R`.
* **L6** (`Stepped/Psi.lean`) is the inequality used for bounds (`sum_exp_linked_le`,
  `sum_exp_relevance_le`). The exact identity with `ψ̄ (dir q)`, `χ n` (needed in L12 and for
  `W sign = 1`) is still to do, with the translation invariance of `relPlaq`.
* **L5 (ii) is false as stated.** `foot K` is the set of cells under the *lower* ends of the
  bonds of a cluster, so it does not commute with a reflection of bonds: `Θ_R` of the reflected
  data is not `Θ_{φR}`. Fix: use everywhere (in `Θ♭` and in L10)
  `Θsym_R (data) := (Θ_R (data) + Θ_{φR} (φ data)) / 2`. It is exactly equivariant under `φ`
  (an involution), its sum over `R` is the logarithm of the partition function of the class
  because `φ` keeps the class weights, and L2, L3, L4 hold for it since `FootLinked`, `n_R`,
  `Env` are kept by `φ`. So no reflection of bonds or clusters is needed: only of walls
  (`Stepped/CellSym.lean`). `Stepped/Transport.lean` is then used for translations only.
* **L7, L8** (`Stepped/Excess.lean` to `Extract.lean`).  The excess is defined time by time,
  `texc a t` (plaquettes over the bad pieces of time `t` minus their flat counts, minus 1), so
  `exc B = ∑ texc` and additivity is free (`Cost.sum_plates_sub`).  There is one gluing
  operation, `glue s j a b` (`a` before time `j`, `b` after).  The two fields need to agree only at
  the time `j` (not on a window); both must be `Clear` there.  Constants: `7 ≤ r₀`, `27 ≤ N₀`,
  `4√N₀ + 10 < r₀`, and `108 ≤ N₀` for the duration bound.  Cutting at a clear time is gluing with
  a straight field, so no separate decomposition of walls is needed.  No common ground state:
  straight tails give finitely many finite walls (`few_of_tail`).
* **Blocks** (section 3): `Block r N₀ s` is (duration, end positions, field); decorations are to be
  added as a separate component.  `attach` and `exists_block` are the two directions of L8.
* **The strip model** (`Stepped/Decorated.lean` to `Weight.lean`).  A defect block has tails which
  continue its *first* step (`Block.SymNormal`: the block, or its mirror image according to the
  first step, is `Normal`), so the set of defects is invariant under the mirror image.  The field
  does not determine the path of a `Block` at the times inside, so the path of a defect is the
  canonical one (`canonPath`); `Θ♭` uses it, and `Θ♭` of a block is the mean of the values on the
  block and on its mirror image.  Count: `exists_card_defects`, `exists_count_words`.  Weights:
  `wt_le`, `exists_small_tail` (first `c`, depending on `r`, `rm`, then `β`).
* **Open in L12: the environment of a block field.**  `Θ♭` (`thAt`) is evaluated over any heights
  for which the translated field is an environment of the reference box, and is `0` if there are
  none.  L4 and the weight bound do not need existence.  Locality (`q_R` of a glued field equals that
  of the block) does: still to construct `g` for a defect block.  Its far field is not that of a
  path (`|v - u|` may exceed `n`), but for `Normal` blocks it is the two-valued step
  `g x = 0 ↔ h (x 0) ≤ x 1`, `h` taking one value for `x 0 ≤ 0` and one for `x 0 > 0`.  Tameness
  follows from `few_of_tail`, `Escapes` uses the direction `e₁`.
* **L13 and typicality (changed).**  The sketch "all field blocks `≤ l/2`, then a decorated block
  larger than `l` needs decorations of size `≥ l/2K`" is false: two field blocks of size `l/2`
  joined by one small `R` are already too large.  Typicality is now: **every window of `ℓ` times
  has excess `wexc ≤ E`**, with `ℓ` a fixed multiple of `log L` and `E = ℓ / C` (P8 needs the
  probability of the complement).  Then every window has at least `ℓ/2` times which are clear
  with the large radius `D₀ = r + 2N₀ + 2rm + 4` (`Windows.lean`).  Only sets reaching such a time
  can cover it; they see a straight field, so `n_R ≤ 4 D₀` uniformly and the tilted sum is linear
  in `ℓ` with factor `e^{-c/4}`.  Other relevant sets near the window are at most a constant times
  `E` (`Cover.lean`).  So with probability `≥ 1 − (k−j) e^{−ℓ}` every decorated block has
  duration `≤ ℓ`, excess `≤ E` and decorations of total size `≤ ℓ/(2(2r+1)) + C' E`
  (`exists_allowed_cuts` in `Allowed.lean`), hence size `≤ l` if `ℓ = l / const`.  The smallness
  condition on `c` is `48 e^{8 D₀} e^{−c/4} (2rm+5)² + 1 ≤ c / (8(2r+1))`.

## 11. Section 9, points 2 and 3: design

### 11.1 End data (point 2, `E₃`)
Let `K_e` be the classes with end data `e`, `m` the mass, `g` the conditional mean of `F`,
`e₀` the **reference end data**: both end stretches are straight (monotone paths of signs), with
`T_{e₀}`, `Y_{e₀}` fixed by the reference.  For `κ ∈ K_e` let `φ κ ∈ K_{e₀}` be obtained by
cutting at the junctions (`exists_cut`) and gluing the same middle blocks to straight ends; the
stretch of length `O(log L)` which was removed is replaced by a sign stretch with the same
duration and displacement (possible since `t + s` is even and `|s| ≤ t` for the straight part;
where `|s| > t` the end data is atypical).
**Redraw lemma** (`Stepped/Redraw.lean`, abstract): if for every `κ' ∈ K_{e₀}`
`(Σ_{κ ∈ K_e, φκ = κ'} m κ) · m(K_{e₀}) ≤ A · m κ' · m(K_e)`, then
`(mean_e g − mean_{e₀} g)² ≤ 2 E_e (g − g∘φ)² + 2 A Var_{e₀} g`.
Summing over `e` with weights `m(K_e)` gives `E₃` (the variance around `mean_{e₀}` is an upper
bound for the variance around the total mean).
* `A` must **not** depend on `β`, because `Var_{e₀}` carries the word error `L^{−90}`.  It does
  not: in the word model `φ` only prepends and appends signs, of weight `≥ 1/3` each, and `rho`
  changes by at most `e^{C₀ + ε cost}` (L16).  So `A ≤ L^{c C}` with `C` from the length of the
  end stretches; the error exponent of the word bound is chosen larger.
* `E_e (g − g∘φ)²` is a move which changes two stretches of `O(log L)` plaquettes: it is the
  comparison of section 6 of the paper (P8, cube by cube), and may cost `L^{cβ}` times the
  Dirichlet form.
* `Var_{e₀} g` is bounded by the word model of `e₀` alone (L13, L18).  So the word model, L13
  and L16 are needed **only for `e₀`** on the lower side; for other `e` only the upper bound of L13.

### 11.2 Short steps
`T ≤ C₃ log L`: no word model.  The same lemma with `K_{e₀}` a single class (the straight
field): `Var g ≤ 2 E (g − g(ref))² `, a move over the whole step.  Classes with more than
`4 C₃ log L` plaquettes have probability `≤ L^{−β}` (energy against the count L11).

### 11.3 Atypical special groups (point 3)
They are handled by their probability: they contribute `≤ 2 P · Osc(F)²` to the variance.
Needed: `P (atypical) ≤ L^{−c}`.  Route: the upper bound `mass κ ≤ Λ_e e^{C} Σ_{x over κ} W x ρ x`
holds for every class (L10 and L13 upper), with `ρ x ≤ e^{C₀ + ε Σ size}`.  Each atypical event is
an event on the word: a window of `ℓ` times with excess `> E`, no clear time within `m` of an end,
or a fast beginning at depth `m`.  Each has free weight `≤ L^{−c}` by the exponential tail of the
letters (`sum_bad_le`, `sum_weight_fast_le`), and the tilt `e^{ε Σ size}` is absorbed by half of
the decay of the weights.  The lower bound for the total is `free_mass_ge` for `e₀`, at a cost
`L^{c'}` with `c'` independent of `β`, so `c` is chosen larger than `c'`.

## 12. OPEN FLAW: sets with more than `N₀` cells (found while assembling L14 with L16)

`exists_log_ratio` bounds the sets with `card > N₀` crudely, by `sum_large_thetas_le`:
`e^{-c N₀/4} (C |Pl| + 98 sum plaqs)`.  `Pl` grows like the duration `T` of the word (up to `L`),
while `N₀` is a constant (`4 √N₀ + 10 < r₀`).  So this is NOT bounded by `C0 + ε cost2`, and `rho`
cannot be estimated from it as the code stands.  Section 5 (L10) needs the card cutoff
`ρ₀ ≈ C log L`, but the Lean code uses `card ≤ N₀` for every decoration (`midSets`, cuts,
`Codable.dec`, the locality lemmas).  The two parameters must be separated.

Why `card ≤ N₀` is used: `load_of_fat` (a group inside `R` has loads `≤ card R / 4`), which gives
exact locality of `Θ_R` at a clear time only if these loads are small against `r₀`.

Proposed repair:
1. `Clear.apart`: `∀ R ∈ D, ∀ w ∈ R, r + R.card < |tm s w - j|` (margin growing with the set).
   A group inside `R` has loads `≤ card R / 4`, so its reach is `≤ card R`, and `theta_left`,
   `Same.theta`, `thAt_inner`, the cancellations and `thMean_inner` hold with no bound on `card R`
   (the field loads are still handled by the large cells).
2. Everywhere "inside `(r, n - r)`" becomes "inside `(r + card R, n - r - card R)`", and `midSets`,
   `exists_cut`, `Codable.dec` take `card ≤ ρ₀` with `ρ₀` independent of `N₀`.
3. `Allowed.lean`/`Cover.lean`: the cover of a set has length `O(r + card R)`, so the tilt must be
   `c/32` instead of `c/4`; the counting of relevant sets near a window must use the weights
   `e^{-c card/2}` (`sum_exp_linked_le`), not `e^{5 N₀}`.
4. `tm_le_of_linked`, `abs_tm_linked`: replace `2 N₀` by `2 card R`.
Unaffected: the confinement and cell estimates (`LinearConfine` to `SquareDepth`), `Words/`,
the strip model (the size `Kc * ex` already counts `sum card R`), the weights `q_R`.

### 12.1 The counting of section 12, solved

A large set can be near a deep clear time `u` where the straightness radius `D₀` says nothing.
Take deep times which are also **light** (`MaxTimes.lean`): every `[u-d, u+d]`, `d >= D₀`, carries
excess `<= d`.  Then a set of `n` cells within `r + n` of `u` has `nR = O(n + rm)^{O(1)}`, so
`x_R = e^{-c n/2} nR` is bounded by a constant for every `n`.  By `card_not_light` only `8` times
the total excess of times are lost, which is the same order as the times already excluded.  The
cover count stays linear in `n` (`(2r+7) n` for a linked set of `n` cells), so the tilt `c/4`
is unchanged.
