import GroupApproximation.Aspherical.Glue

/-!
# Transports over a wall

Proofs of three of the statements of `WallStatement.lean`.

* `extendsOverWall`: a transport on the complement of a wall extends over the wall, with a prescribed
  value for every crossing.  On the strip `W × ℝ` the extension is written down: move the path away
  from the wall to height `1` and remember what the vertical way costs.  Then the two parts are glued
  by `gluesOverCover`.
* `uniqueOverWall`: two transports that agree on the complement and on the crossings agree on every
  path with ends off the wall.  They differ by a change of coordinates at the points of the wall.
* `faithfulOverWall`: a presentation of the group gives that the transport is faithful.  The loops of
  `X` themselves are a transport, and `uniqueOverWall` compares it with the given one.
-/

namespace GroupApproximation.Aspherical

open Topology Set
open scoped unitInterval

/-! ## More on transports -/

namespace Transport

variable {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]

theorem hol_symm (T : Transport X G) {x y : X} (p : Path x y) : T.hol p.symm = (T.hol p)⁻¹ := by
  have h : T.hol p * T.hol p.symm = 1 := by
    rw [← T.hol_trans, T.hol_congr (Path.Homotopic.trans_symm p), T.hol_refl]
  exact eq_inv_of_mul_eq_one_right h

theorem ev_const (T : Transport X G) (x : X) : T.ev (ContinuousMap.const I x) = 1 :=
  T.hol_refl x

/-- Another choice of coordinates: values at the two ends are multiplied in. -/
def gauge (T : Transport X G) (g : X → G) : Transport X G where
  hol {x y} p := g x * T.hol p * (g y)⁻¹
  hol_trans {x y z} p q := by
    change g x * T.hol (p.trans q) * (g z)⁻¹ =
      g x * T.hol p * (g y)⁻¹ * (g y * T.hol q * (g z)⁻¹)
    rw [T.hol_trans]
    group
  hol_congr {x y _ _} h := congrArg (fun a ↦ g x * a * (g y)⁻¹) (T.hol_congr h)

theorem ev_gauge (T : Transport X G) (g : X → G) (γ : C(I, X)) :
    (T.gauge g).ev γ = g (γ 0) * T.ev γ * (g (γ 1))⁻¹ := rfl

/-- Transports that agree on the maps into every set of an open cover are equal. -/
theorem ext_of_cover {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (R R' : Transport X G)
    (h : ∀ i (γ : C(I, X)), (∀ t, γ t ∈ U i) → R.ev γ = R'.ev γ) : R = R' := by
  have e : ∀ {x y : X} (p : Path x y) (S : Set X) (hS : ∀ t, p t ∈ S),
      (R.comap (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))).hol (within p hS) =
        R.hol p := by
    intro x y p S hS
    change R.hol ((within p hS).map continuous_subtype_val) = R.hol p
    rw [R.hol_eq_ev ((within p hS).map continuous_subtype_val), R.hol_eq_ev p]
    exact congrArg R.ev (ContinuousMap.ext fun t ↦ rfl)
  obtain ⟨Q, -, hQ⟩ := gluesOverCover X G ι U hU hc
    (fun i ↦ R.comap ⟨Subtype.val, continuous_subtype_val⟩)
    (fun i j x y p hi hj ↦ (e p (U i) hi).trans (e p (U j) hj).symm)
  have h1 : R = Q := hQ R fun i ↦ rfl
  have h2 : R' = Q := by
    refine hQ R' fun i ↦ Transport.ext_hol fun x y p ↦ ?_
    change R'.hol (p.map continuous_subtype_val) = R.hol (p.map continuous_subtype_val)
    rw [R'.hol_eq_ev, R.hol_eq_ev]
    exact (h i _ fun t ↦ (p t).2).symm
  exact h1.trans h2.symm

end Transport

theorem evIn_comp {X G : Type*} [TopologicalSpace X] [Group G] {S : Set X} (T : Transport S G)
    (γ : C(I, S)) :
    evIn T ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).comp γ) = T.ev γ := by
  have h : ∀ t, ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).comp γ) t ∈ S :=
    fun t ↦ (γ t).2
  rw [evIn_eq T h]
  exact congrArg T.ev (ContinuousMap.ext fun t ↦ Subtype.ext rfl)

/-! ## The strip `W × ℝ` -/

section Strip

variable {W : Type*} [TopologicalSpace W]

theorem coe_zero_I : ((0 : I) : ℝ) = 0 := rfl

theorem coe_one_I : ((1 : I) : ℝ) = 1 := rfl

/-- The vertical way from `q` to height `b`. -/
def lineTo (q : W × ℝ) (b : ℝ) : C(I, W × ℝ) :=
  ⟨fun t ↦ (q.1, (1 - (t : ℝ)) * q.2 + (t : ℝ) * b), by fun_prop⟩

/-- The vertical way from height `-1` to height `1`. -/
def crossLine (v : W) : C(I, W × ℝ) := ⟨fun t ↦ (v, 2 * (t : ℝ) - 1), by fun_prop⟩

/-- The copy of `W` at height `b`. -/
def level (b : ℝ) : C(W, W × ℝ) := ⟨fun v ↦ (v, b), by fun_prop⟩

/-- Move a path in the strip vertically to height `b`. -/
def fan (δ : C(I, W × ℝ)) (b : ℝ) : C(I × I, W × ℝ) :=
  ⟨fun z ↦ ((δ z.2).1, (1 - (z.1 : ℝ)) * (δ z.2).2 + (z.1 : ℝ) * b), by fun_prop⟩

/-- The triangle between the ways from `q` to the heights `-1` and `1`. -/
def bend (q : W × ℝ) : C(I × I, W × ℝ) :=
  ⟨fun z ↦ (q.1, (1 - (z.1 : ℝ)) * q.2 + (z.1 : ℝ) * (2 * (z.2 : ℝ) - 1)), by fun_prop⟩

theorem lineTo_zero (q : W × ℝ) (b : ℝ) : lineTo q b 0 = q := by
  refine Prod.ext rfl ?_
  change (1 - ((0 : I) : ℝ)) * q.2 + ((0 : I) : ℝ) * b = q.2
  rw [coe_zero_I]
  ring

theorem lineTo_one (q : W × ℝ) (b : ℝ) : lineTo q b 1 = (q.1, b) := by
  refine Prod.ext rfl ?_
  change (1 - ((1 : I) : ℝ)) * q.2 + ((1 : I) : ℝ) * b = b
  rw [coe_one_I]
  ring

theorem lineTo_self (v : W) (b : ℝ) : lineTo (v, b) b = ContinuousMap.const I (v, b) := by
  refine ContinuousMap.ext fun t ↦ Prod.ext rfl ?_
  change (1 - (t : ℝ)) * b + (t : ℝ) * b = b
  ring

theorem crossLine_zero (v : W) : crossLine v 0 = (v, -1) := by
  refine Prod.ext rfl ?_
  change 2 * ((0 : I) : ℝ) - 1 = -1
  rw [coe_zero_I]
  norm_num

theorem crossLine_one (v : W) : crossLine v 1 = (v, 1) := by
  refine Prod.ext rfl ?_
  change 2 * ((1 : I) : ℝ) - 1 = 1
  rw [coe_one_I]
  norm_num

theorem row_fan (δ : C(I, W × ℝ)) (b : ℝ) (t : I) : row (fan δ b) t = lineTo (δ t) b := rfl

theorem col_fan_zero (δ : C(I, W × ℝ)) (b : ℝ) : col (fan δ b) 0 = δ := by
  refine ContinuousMap.ext fun u ↦ Prod.ext rfl ?_
  change (1 - ((0 : I) : ℝ)) * (δ u).2 + ((0 : I) : ℝ) * b = (δ u).2
  rw [coe_zero_I]
  ring

theorem col_fan_one (δ : C(I, W × ℝ)) (b : ℝ) :
    col (fan δ b) 1 = (level b).comp (ContinuousMap.fst.comp δ) := by
  refine ContinuousMap.ext fun u ↦ Prod.ext rfl ?_
  change (1 - ((1 : I) : ℝ)) * (δ u).2 + ((1 : I) : ℝ) * b = b
  rw [coe_one_I]
  ring

theorem row_bend_zero (q : W × ℝ) : row (bend q) 0 = lineTo q (-1) := by
  refine ContinuousMap.ext fun s ↦ Prod.ext rfl ?_
  change (1 - (s : ℝ)) * q.2 + (s : ℝ) * (2 * ((0 : I) : ℝ) - 1) =
    (1 - (s : ℝ)) * q.2 + (s : ℝ) * (-1)
  rw [coe_zero_I]
  ring

theorem row_bend_one (q : W × ℝ) : row (bend q) 1 = lineTo q 1 := by
  refine ContinuousMap.ext fun s ↦ Prod.ext rfl ?_
  change (1 - (s : ℝ)) * q.2 + (s : ℝ) * (2 * ((1 : I) : ℝ) - 1) =
    (1 - (s : ℝ)) * q.2 + (s : ℝ) * 1
  rw [coe_one_I]
  ring

theorem col_bend_zero (q : W × ℝ) : col (bend q) 0 = ContinuousMap.const I q := by
  refine ContinuousMap.ext fun u ↦ Prod.ext rfl ?_
  change (1 - ((0 : I) : ℝ)) * q.2 + ((0 : I) : ℝ) * (2 * (u : ℝ) - 1) = q.2
  rw [coe_zero_I]
  ring

theorem col_bend_one (q : W × ℝ) : col (bend q) 1 = crossLine q.1 := by
  refine ContinuousMap.ext fun u ↦ Prod.ext rfl ?_
  change (1 - ((1 : I) : ℝ)) * q.2 + ((1 : I) : ℝ) * (2 * (u : ℝ) - 1) = 2 * (u : ℝ) - 1
  rw [coe_one_I]
  ring

/-- Up to height `1` is the same as down to height `-1` and then up. -/
theorem ev_bend {G : Type*} [Group G] (S : Transport (W × ℝ) G) (q : W × ℝ) :
    S.ev (lineTo q (-1)) * S.ev (crossLine q.1) = S.ev (lineTo q 1) := by
  have e := S.square (bend q)
  rwa [row_bend_zero, row_bend_one, col_bend_zero, col_bend_one, S.ev_const, one_mul] at e

/-- A path in the strip, compared with its copy at height `b`. -/
theorem ev_fan {G : Type*} [Group G] (S : Transport (W × ℝ) G) (δ : C(I, W × ℝ)) (b : ℝ) :
    S.ev (lineTo (δ 0) b) * S.ev ((level b).comp (ContinuousMap.fst.comp δ)) =
      S.ev δ * S.ev (lineTo (δ 1) b) := by
  have e := S.square (fan δ b)
  rwa [row_fan, row_fan, col_fan_zero, col_fan_one] at e

theorem between_pos {s t : ℝ} (hs : 0 < s) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 < (1 - t) * s + t * 1 := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have h2 := mul_nonneg (sub_nonneg.2 h1) hs.le
    linarith

theorem between_neg {s t : ℝ} (hs : s < 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * s + t * (-1) < 0 := by
  have h2 := between_pos (neg_pos.2 hs) h0 h1
  have h3 : (1 - t) * s + t * (-1) = -((1 - t) * -s + t * 1) := by ring
  rw [h3]
  exact neg_lt_zero.2 h2

/-- A path in the strip that never meets the wall stays on one side. -/
theorem one_side (δ : C(I, W × ℝ)) (h : ∀ t, (δ t).2 ≠ 0) :
    (∀ t, 0 < (δ t).2) ∨ ∀ t, (δ t).2 < 0 := by
  have hf : Continuous fun t ↦ (δ t).2 := continuous_snd.comp δ.continuous
  by_cases hp : ∀ t, 0 < (δ t).2
  · exact Or.inl hp
  · obtain ⟨a, ha⟩ := not_forall.1 hp
    refine Or.inr fun t ↦ ?_
    by_contra ht
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨a, not_lt.1 ha⟩ ⟨t, not_lt.1 ht⟩
    exact h u hu

end Strip

namespace Wall

variable {X W G : Type*} [TopologicalSpace X] [TopologicalSpace W] [Group G] (w : Wall X W)

/-! ## The strip in the space -/

/-- The strip, as a continuous map. -/
def stripMap : C(W × ℝ, X) := ⟨w.strip, w.isOpenEmbedding.continuous⟩

theorem isOpen_rest : IsOpen w.rest := w.isClosed_middle.isOpen_compl

theorem strip_mem_rest_iff (q : W × ℝ) : w.strip q ∈ w.rest ↔ q.2 ≠ 0 :=
  ⟨fun h h0 ↦ absurd (mem_image_of_mem w.strip (show q ∈ {q : W × ℝ | q.2 = 0} from h0)) h,
    fun h ↦ w.strip_mem_rest q.1 h⟩

theorem rest_or (x : X) : x ∈ w.rest ∨ ∃ q : W × ℝ, q.2 = 0 ∧ w.strip q = x :=
  (Classical.em (∃ q : W × ℝ, q.2 = 0 ∧ w.strip q = x)).symm

/-- The two open sets: the complement of the wall, and the strip. -/
def pieces (b : Bool) : Set X := cond b w.rest (range w.strip)

theorem isOpen_pieces : ∀ b, IsOpen (w.pieces b)
  | true => w.isOpen_rest
  | false => w.isOpenEmbedding.isOpen_range

theorem mem_pieces (x : X) : ∃ b, x ∈ w.pieces b := by
  rcases w.rest_or x with h | ⟨q, -, h⟩
  · exact ⟨true, h⟩
  · exact ⟨false, (⟨q, h⟩ : x ∈ range w.strip)⟩

/-- The coordinates in the strip. -/
noncomputable def inv : C(range w.strip, W × ℝ) where
  toFun y := (mem_range.1 y.2).choose
  continuous_toFun := by
    refine w.isOpenEmbedding.toIsEmbedding.toIsInducing.continuous_iff.2 ?_
    have h : (w.strip ∘ fun y : range w.strip ↦ (mem_range.1 y.2).choose) = Subtype.val :=
      funext fun y ↦ (mem_range.1 y.2).choose_spec
    rw [h]
    exact continuous_subtype_val

theorem strip_inv (y : range w.strip) : w.strip (w.inv y) = y := (mem_range.1 y.2).choose_spec

/-- Transports on the complement and on the strip that agree where both are defined come from a
transport on the space. -/
theorem exists_glue (T₀ : Transport w.rest G) (S : Transport (W × ℝ) G)
    (h : ∀ δ : C(I, W × ℝ), (∀ t, (δ t).2 ≠ 0) → evIn T₀ (w.stripMap.comp δ) = S.ev δ) :
    ∃ R : Transport X G, R.comap w.incl = T₀ ∧ R.comap w.stripMap = S := by
  have key : ∀ {x y : X} (p : Path x y) (h0 : ∀ t, p t ∈ w.rest) (h1 : ∀ t, p t ∈ range w.strip),
      T₀.hol (within p h0) = (S.comap w.inv).hol (within p h1) := by
    intro x y p h0 h1
    have e1 : w.stripMap.comp (w.inv.comp (into p.toContinuousMap h1)) = p.toContinuousMap :=
      ContinuousMap.ext fun t ↦ w.strip_inv ⟨p t, h1 t⟩
    have e2 := h (w.inv.comp (into p.toContinuousMap h1)) fun t ↦ by
      refine (w.strip_mem_rest_iff _).1 ?_
      have e3 : w.strip (w.inv ⟨p t, h1 t⟩) = p t := w.strip_inv ⟨p t, h1 t⟩
      change w.strip (w.inv ⟨p t, h1 t⟩) ∈ w.rest
      rw [e3]
      exact h0 t
    rw [e1, evIn_eq T₀ (γ := p.toContinuousMap) h0] at e2
    rw [T₀.hol_eq_ev, (S.comap w.inv).hol_eq_ev, Transport.ev_comap]
    exact e2
  let T : ∀ b, Transport (w.pieces b) G := fun b ↦
    match b with
    | true => T₀
    | false => S.comap w.inv
  have compat : ∀ (i j : Bool) (x y : X) (p : Path x y) (hi : ∀ t, p t ∈ w.pieces i)
      (hj : ∀ t, p t ∈ w.pieces j), (T i).hol (within p hi) = (T j).hol (within p hj) := by
    rintro (_ | _) (_ | _) x y p hi hj
    · rfl
    · exact (key p hj hi).symm
    · exact key p hi hj
    · rfl
  obtain ⟨R, hR, -⟩ := gluesOverCover X G Bool w.pieces w.isOpen_pieces w.mem_pieces T compat
  refine ⟨R, hR true, Transport.ext_hol fun x y p ↦ ?_⟩
  have hf : R.comap (⟨Subtype.val, continuous_subtype_val⟩ : C(range w.strip, X)) =
      S.comap w.inv := hR false
  let r : C(W × ℝ, range w.strip) :=
    ⟨fun q ↦ ⟨w.strip q, mem_range_self q⟩, w.isOpenEmbedding.continuous.subtype_mk _⟩
  have hr : w.inv.comp (r.comp p.toContinuousMap) = p.toContinuousMap :=
    ContinuousMap.ext fun t ↦ w.isOpenEmbedding.injective (w.strip_inv (r (p t)))
  have e : (R.comap (⟨Subtype.val, continuous_subtype_val⟩ : C(range w.strip, X))).ev
      (r.comp p.toContinuousMap) = (S.comap w.inv).ev (r.comp p.toContinuousMap) := by rw [hf]
  rw [Transport.ev_comap, Transport.ev_comap, hr] at e
  rw [Transport.hol_eq_ev, S.hol_eq_ev, Transport.ev_comap]
  exact e

/-- Two transports on the space are equal if they agree on the complement and on the strip. -/
theorem ext_pieces (R R' : Transport X G)
    (h0 : ∀ γ : C(I, X), (∀ t, γ t ∈ w.rest) → R.ev γ = R'.ev γ)
    (h1 : ∀ δ : C(I, W × ℝ), R.ev (w.stripMap.comp δ) = R'.ev (w.stripMap.comp δ)) : R = R' := by
  refine Transport.ext_of_cover w.isOpen_pieces w.mem_pieces R R' ?_
  rintro (_ | _) γ hγ
  · have hγ' : ∀ t, γ t ∈ range w.strip := hγ
    have e : w.stripMap.comp (w.inv.comp (into γ hγ')) = γ :=
      ContinuousMap.ext fun t ↦ w.strip_inv ⟨γ t, hγ' t⟩
    have e1 := h1 (w.inv.comp (into γ hγ'))
    rwa [e] at e1
  · exact h0 γ hγ

/-! ## Squares through the wall -/

theorem hol_cross (R : Transport X G) (v : W) :
    R.hol (w.cross v) = R.ev (w.stripMap.comp (crossLine v)) :=
  R.hol_eq_ev (w.cross v)

/-- The square swept by the crossings along a path in the wall. -/
theorem cross_square (R : Transport X G) {v v' : W} (p : Path v v') :
    (R.comap w.incl).hol (p.map w.before.continuous) * R.hol (w.cross v') =
      R.hol (w.cross v) * (R.comap w.incl).hol (p.map w.after.continuous) := by
  let K : C(I × I, X) := w.stripMap.comp ⟨fun z ↦ (p z.1, 2 * (z.2 : ℝ) - 1),
    (p.continuous.comp continuous_fst).prodMk (by fun_prop)⟩
  have r0 : row K 0 = ((p.map w.before.continuous).map w.incl.continuous).toContinuousMap :=
    ContinuousMap.ext fun s ↦ congrArg (fun r : ℝ ↦ w.strip (p s, r))
      (by rw [coe_zero_I]; norm_num : 2 * ((0 : I) : ℝ) - 1 = -1)
  have r1 : row K 1 = ((p.map w.after.continuous).map w.incl.continuous).toContinuousMap :=
    ContinuousMap.ext fun s ↦ congrArg (fun r : ℝ ↦ w.strip (p s, r))
      (by rw [coe_one_I]; norm_num : 2 * ((1 : I) : ℝ) - 1 = 1)
  have c0 : col K 0 = (w.cross v).toContinuousMap :=
    ContinuousMap.ext fun t ↦ congrArg (fun u : W ↦ w.strip (u, 2 * (t : ℝ) - 1)) p.source
  have c1 : col K 1 = (w.cross v').toContinuousMap :=
    ContinuousMap.ext fun t ↦ congrArg (fun u : W ↦ w.strip (u, 2 * (t : ℝ) - 1)) p.target
  have e := R.square K
  rw [r0, r1, c0, c1, ← R.hol_eq_ev, ← R.hol_eq_ev, ← R.hol_eq_ev, ← R.hol_eq_ev] at e
  exact e

/-! ## The extension -/

theorem evIn_level (T₀ : Transport w.rest G) {b : ℝ} (hb : b ≠ 0) (β : C(I, W)) :
    evIn T₀ (w.stripMap.comp ((level b).comp β)) = T₀.ev ((w.side hb).comp β) :=
  evIn_comp T₀ ((w.side hb).comp β)

theorem evIn_lineTo_self (T₀ : Transport w.rest G) (v : W) {b : ℝ} (hb : b ≠ 0) :
    evIn T₀ (w.stripMap.comp (lineTo (v, b) b)) = 1 := by
  rw [lineTo_self]
  exact (evIn_comp T₀ (ContinuousMap.const I (w.side hb v))).trans (T₀.ev_const _)

open Classical in
/-- What the vertical way from a point of the strip to height `1` costs. -/
noncomputable def cost (T₀ : Transport w.rest G) (c : W → G) (q : W × ℝ) : G :=
  if 0 < q.2 then evIn T₀ (w.stripMap.comp (lineTo q 1))
  else if q.2 < 0 then evIn T₀ (w.stripMap.comp (lineTo q (-1))) * c q.1 else 1

theorem cost_pos (T₀ : Transport w.rest G) (c : W → G) {q : W × ℝ} (h : 0 < q.2) :
    w.cost T₀ c q = evIn T₀ (w.stripMap.comp (lineTo q 1)) :=
  if_pos h

theorem cost_neg (T₀ : Transport w.rest G) (c : W → G) {q : W × ℝ} (h : q.2 < 0) :
    w.cost T₀ c q = evIn T₀ (w.stripMap.comp (lineTo q (-1))) * c q.1 :=
  (if_neg (not_lt.2 h.le)).trans (if_pos h)

/-- The transport on the strip. -/
noncomputable def onStrip (T₀ : Transport w.rest G) (c : W → G) : Transport (W × ℝ) G :=
  ((T₀.comap w.after).comap ContinuousMap.fst).gauge (w.cost T₀ c)

theorem ev_onStrip (T₀ : Transport w.rest G) (c : W → G) (δ : C(I, W × ℝ)) :
    (w.onStrip T₀ c).ev δ = w.cost T₀ c (δ 0) *
      T₀.ev (w.after.comp (ContinuousMap.fst.comp δ)) * (w.cost T₀ c (δ 1))⁻¹ := by
  rw [onStrip, Transport.ev_gauge, Transport.ev_comap, Transport.ev_comap]

theorem fan_rel (T₀ : Transport w.rest G) (δ : C(I, W × ℝ)) {b : ℝ} (hb : b ≠ 0)
    (h : ∀ z, (fan δ b z).2 ≠ 0) :
    evIn T₀ (w.stripMap.comp (lineTo (δ 0) b)) *
        T₀.ev ((w.side hb).comp (ContinuousMap.fst.comp δ)) =
      evIn T₀ (w.stripMap.comp δ) * evIn T₀ (w.stripMap.comp (lineTo (δ 1) b)) := by
  have hK : ∀ z, (w.stripMap.comp (fan δ b)) z ∈ w.rest := fun z ↦
    (w.strip_mem_rest_iff (fan δ b z)).2 (h z)
  have e : evIn T₀ (w.stripMap.comp (row (fan δ b) 0)) *
        evIn T₀ (w.stripMap.comp (col (fan δ b) 1)) =
      evIn T₀ (w.stripMap.comp (col (fan δ b) 0)) *
        evIn T₀ (w.stripMap.comp (row (fan δ b) 1)) := evIn_square T₀ hK
  rwa [row_fan, row_fan, col_fan_zero, col_fan_one, w.evIn_level T₀ hb] at e

theorem calc_neg {L M A B D c d : G} (e : L * B = D * M) (h : B * d = c * A) :
    D = L * c * A * (M * d)⁻¹ := by
  have hD : D = L * B * M⁻¹ := eq_mul_inv_of_mul_eq e.symm
  have hA : A = c⁻¹ * (B * d) := by
    rw [h]
    group
  rw [hD, hA]
  group

theorem onStrip_agrees (T₀ : Transport w.rest G) (c : W → G)
    (hc : ∀ (v v' : W) (p : Path v v'), T₀.hol (p.map w.before.continuous) * c v' =
      c v * T₀.hol (p.map w.after.continuous))
    (δ : C(I, W × ℝ)) (h : ∀ t, (δ t).2 ≠ 0) :
    evIn T₀ (w.stripMap.comp δ) = (w.onStrip T₀ c).ev δ := by
  rw [ev_onStrip]
  rcases one_side δ h with hp | hn
  · have e := w.fan_rel T₀ δ one_ne_zero fun z ↦
      (between_pos (hp z.2) z.1.2.1 z.1.2.2).ne'
    rw [w.cost_pos T₀ c (hp 0), w.cost_pos T₀ c (hp 1)]
    exact eq_mul_inv_of_mul_eq e.symm
  · have hm : (-1 : ℝ) ≠ 0 := by norm_num
    have e := w.fan_rel T₀ δ hm fun z ↦ (between_neg (hn z.2) z.1.2.1 z.1.2.2).ne
    have e' := hc _ _ (asPath (ContinuousMap.fst.comp δ))
    rw [T₀.hol_eq_ev, T₀.hol_eq_ev] at e'
    rw [w.cost_neg T₀ c (hn 0), w.cost_neg T₀ c (hn 1)]
    exact calc_neg e e'

end Wall

/-- **A transport extends over a wall.** -/
theorem extendsOverWall.{u, v} : ExtendsOverWall.{u, v} := by
  intro X W _ _ G _ w T₀ c hc
  obtain ⟨R, h0, h1⟩ := w.exists_glue T₀ (w.onStrip T₀ c) (w.onStrip_agrees T₀ c hc)
  refine ⟨R, h0, fun v ↦ ?_⟩
  have hm : (-1 : ℝ) ≠ 0 := by norm_num
  have k0 : w.cost T₀ c (v, -1) = c v := by
    have e := w.cost_neg T₀ c (q := (v, -1)) (by norm_num)
    rw [w.evIn_lineTo_self T₀ v hm, one_mul] at e
    exact e
  have k1 : w.cost T₀ c (v, 1) = 1 := by
    have e := w.cost_pos T₀ c (q := (v, 1)) (by norm_num)
    rwa [w.evIn_lineTo_self T₀ v one_ne_zero] at e
  have k2 : T₀.ev (w.after.comp (ContinuousMap.fst.comp (crossLine v))) = 1 :=
    T₀.ev_const (w.after v)
  rw [w.hol_cross, ← Transport.ev_comap, h1, w.ev_onStrip, crossLine_zero, crossLine_one, k0, k1, k2,
    mul_one, inv_one, mul_one]

/-! ## Uniqueness -/

namespace Wall

variable {X W G : Type*} [TopologicalSpace X] [TopologicalSpace W] [Group G] (w : Wall X W)

open Classical in
/-- The difference of two transports at the points of the wall. -/
noncomputable def jump (T T' : Transport X G) (x : X) : G :=
  if h : ∃ q : W × ℝ, q.2 = 0 ∧ w.strip q = x then
    T.ev (w.stripMap.comp (lineTo h.choose 1)) * (T'.ev (w.stripMap.comp (lineTo h.choose 1)))⁻¹
  else 1

theorem jump_rest (T T' : Transport X G) {x : X} (hx : x ∈ w.rest) : w.jump T T' x = 1 := by
  have h : ¬ ∃ q : W × ℝ, q.2 = 0 ∧ w.strip q = x := by
    rintro ⟨q, h0, rfl⟩
    exact (w.strip_mem_rest_iff q).1 hx h0
  exact dif_neg h

theorem jump_wall (T T' : Transport X G) {q : W × ℝ} (hq : q.2 = 0) :
    w.jump T T' (w.strip q) =
      T.ev (w.stripMap.comp (lineTo q 1)) * (T'.ev (w.stripMap.comp (lineTo q 1)))⁻¹ := by
  have h : ∃ q' : W × ℝ, q'.2 = 0 ∧ w.strip q' = w.strip q := ⟨q, hq, rfl⟩
  have e : h.choose = q := w.isOpenEmbedding.injective h.choose_spec.2
  have e1 : w.jump T T' (w.strip q) = T.ev (w.stripMap.comp (lineTo h.choose 1)) *
      (T'.ev (w.stripMap.comp (lineTo h.choose 1)))⁻¹ := dif_pos h
  rw [e1, e]

theorem ev_eq_of_rest {T T' : Transport X G} (h : T.comap w.incl = T'.comap w.incl)
    (γ : C(I, X)) (hγ : ∀ t, γ t ∈ w.rest) : T.ev γ = T'.ev γ := by
  have e : (T.comap w.incl).ev (into γ hγ) = (T'.comap w.incl).ev (into γ hγ) := by rw [h]
  rw [Transport.ev_comap, Transport.ev_comap] at e
  exact e

theorem ev_lineTo_one {T T' : Transport X G} (h : T.comap w.incl = T'.comap w.incl)
    (hc : ∀ v, T.hol (w.cross v) = T'.hol (w.cross v)) (q : W × ℝ) :
    T.ev (w.stripMap.comp (lineTo q 1)) =
      w.jump T T' (w.strip q) * T'.ev (w.stripMap.comp (lineTo q 1)) := by
  rcases lt_trichotomy q.2 0 with hq | hq | hq
  · have e := ev_bend (T.comap w.stripMap) q
    have e' := ev_bend (T'.comap w.stripMap) q
    rw [Transport.ev_comap, Transport.ev_comap, Transport.ev_comap, ← w.hol_cross] at e e'
    have e1 : T.ev (w.stripMap.comp (lineTo q (-1))) = T'.ev (w.stripMap.comp (lineTo q (-1))) :=
      w.ev_eq_of_rest h _ fun t ↦
        (w.strip_mem_rest_iff (lineTo q (-1) t)).2 (between_neg hq t.2.1 t.2.2).ne
    rw [w.jump_rest T T' ((w.strip_mem_rest_iff q).2 hq.ne), one_mul, ← e, ← e', e1, hc]
  · rw [w.jump_wall T T' hq, inv_mul_cancel_right]
  · have e1 : T.ev (w.stripMap.comp (lineTo q 1)) = T'.ev (w.stripMap.comp (lineTo q 1)) :=
      w.ev_eq_of_rest h _ fun t ↦
        (w.strip_mem_rest_iff (lineTo q 1 t)).2 (between_pos hq t.2.1 t.2.2).ne'
    rw [w.jump_rest T T' ((w.strip_mem_rest_iff q).2 hq.ne'), one_mul, e1]

theorem calc_jump {D D' L L' M M' A g h : G} (e : L * A = D * M) (e' : L' * A = D' * M')
    (hL : L = g * L') (hM : M = h * M') : D = g * D' * h⁻¹ := by
  have hD : D = L * A * M⁻¹ := eq_mul_inv_of_mul_eq e.symm
  have hD' : D' = L' * A * M'⁻¹ := eq_mul_inv_of_mul_eq e'.symm
  rw [hD, hD', hL, hM]
  group

/-- Two transports that agree on the complement and on the crossings differ by a change of
coordinates at the points of the wall. -/
theorem eq_gauge {T T' : Transport X G} (h : T.comap w.incl = T'.comap w.incl)
    (hc : ∀ v, T.hol (w.cross v) = T'.hol (w.cross v)) : T = T'.gauge (w.jump T T') := by
  refine w.ext_pieces _ _ (fun γ hγ ↦ ?_) fun δ ↦ ?_
  · rw [Transport.ev_gauge, w.jump_rest T T' (hγ 0), w.jump_rest T T' (hγ 1), one_mul, inv_one,
      mul_one]
    exact w.ev_eq_of_rest h γ hγ
  · rw [Transport.ev_gauge]
    have e := ev_fan (T.comap w.stripMap) δ 1
    have e' := ev_fan (T'.comap w.stripMap) δ 1
    rw [Transport.ev_comap, Transport.ev_comap, Transport.ev_comap, Transport.ev_comap] at e e'
    have e1 : T.ev (w.stripMap.comp ((level 1).comp (ContinuousMap.fst.comp δ))) =
        T'.ev (w.stripMap.comp ((level 1).comp (ContinuousMap.fst.comp δ))) :=
      w.ev_eq_of_rest h _ fun t ↦ w.strip_mem_rest (δ t).1 one_ne_zero
    rw [e1] at e
    exact calc_jump e e' (w.ev_lineTo_one h hc (δ 0)) (w.ev_lineTo_one h hc (δ 1))

end Wall

/-- **The extension over a wall is unique**, for paths that begin and end off the wall. -/
theorem uniqueOverWall.{u, v} : UniqueOverWall.{u, v} := by
  intro X W _ _ G _ w T T' h hc x y p
  have e1 : T.hol p = (T'.gauge (w.jump T T')).hol p :=
    congrArg (fun R : Transport X G ↦ R.hol p) (w.eq_gauge h hc)
  have e2 : (T'.gauge (w.jump T T')).hol p =
      w.jump T T' (w.incl x) * T'.hol p * (w.jump T T' (w.incl y))⁻¹ := rfl
  rw [e1, e2, w.jump_rest T T' (x := w.incl x) x.2, w.jump_rest T T' (x := w.incl y) y.2, one_mul,
    inv_one, mul_one]

/-! ## The transport of the loops -/

section Loops

variable {X : Type*} [TopologicalSpace X]

theorem symm_trans_trans {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) : a.symm.trans (a.trans b) = b := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- If a conjugate of a loop is contractible, then so is the loop. -/
theorem homotopic_refl_of_conj {x y : X} (u : Path y x) (p : Path x x)
    (h : ((u.trans p).trans u.symm).Homotopic (Path.refl y)) : p.Homotopic (Path.refl x) := by
  have h1 := Path.Homotopic.Quotient.eq.2 h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at h1
  have h3 : (Path.Homotopic.Quotient.mk u).symm.trans
      ((((Path.Homotopic.Quotient.mk u).trans (Path.Homotopic.Quotient.mk p)).trans
        (Path.Homotopic.Quotient.mk u).symm).trans (Path.Homotopic.Quotient.mk u)) =
      Path.Homotopic.Quotient.mk p := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, symm_trans_trans]
  rw [h1, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans] at h3
  exact Path.Homotopic.Quotient.eq.1 h3.symm

/-- The transport with values in the loops at `b` that belongs to the choice of a path from `b` to
every point. -/
noncomputable def loopTransport {b : X} (k : ∀ x, Path b x) :
    Transport X (FundamentalGroup X b)ᵐᵒᵖ where
  hol {x y} p := MulOpposite.op (FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk (k x)).trans (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (k y)).symm))
  hol_trans {x y z} p q := by
    have h : ((Path.Homotopic.Quotient.mk (k x)).trans
          (Path.Homotopic.Quotient.mk (p.trans q))).trans (Path.Homotopic.Quotient.mk (k z)).symm =
        (((Path.Homotopic.Quotient.mk (k x)).trans (Path.Homotopic.Quotient.mk p)).trans
          (Path.Homotopic.Quotient.mk (k y)).symm).trans
        (((Path.Homotopic.Quotient.mk (k y)).trans (Path.Homotopic.Quotient.mk q)).trans
          (Path.Homotopic.Quotient.mk (k z)).symm) := by
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
        symm_trans_trans]
    exact congrArg (fun r : Path.Homotopic.Quotient b b ↦
      MulOpposite.op (FundamentalGroup.fromPath r)) h
  hol_congr {x y _ _} h := congrArg (fun r : Path.Homotopic.Quotient x y ↦
    MulOpposite.op (FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (k x)).trans r).trans (Path.Homotopic.Quotient.mk (k y)).symm)))
    (Path.Homotopic.Quotient.eq.2 h)

/-- The transport of the loops is faithful. -/
theorem loopTransport_faithful {b : X} (k : ∀ x, Path b x) : (loopTransport k).Faithful := by
  intro x p hp
  refine homotopic_refl_of_conj (k x) p (Path.Homotopic.Quotient.eq.1 ?_)
  have h : FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (k x)).trans (Path.Homotopic.Quotient.mk p)).trans
        (Path.Homotopic.Quotient.mk (k x)).symm) = (1 : FundamentalGroup X b) :=
    MulOpposite.op_injective hp
  exact h

/-- The chosen paths themselves have the value `1`. -/
theorem loopTransport_self {b : X} (k : ∀ x, Path b x) (h : (k b).Homotopic (Path.refl b)) (x : X) :
    (loopTransport k).hol (k x) = 1 := by
  have e : ((Path.Homotopic.Quotient.mk (k b)).trans (Path.Homotopic.Quotient.mk (k x))).trans
      (Path.Homotopic.Quotient.mk (k x)).symm = Path.Homotopic.Quotient.refl b := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    exact Path.Homotopic.Quotient.eq.2 h
  exact congrArg (fun r : Path.Homotopic.Quotient b b ↦
    MulOpposite.op (FundamentalGroup.fromPath r)) e

/-- A faithful transport separates the homotopy classes of paths with the same ends. -/
theorem Transport.Faithful.homotopic {G : Type*} [Group G] {T : Transport X G} (hT : T.Faithful)
    {x y : X} {p q : Path x y} (h : T.hol p = T.hol q) : p.Homotopic q := by
  have h1 : T.hol (p.trans q.symm) = 1 := by
    rw [T.hol_trans, T.hol_symm, h, mul_inv_cancel]
  have h2 := Path.Homotopic.Quotient.eq.2 (hT x _ h1)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h2
  have h3 : ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q).symm).trans
      (Path.Homotopic.Quotient.mk q) = Path.Homotopic.Quotient.mk p := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [h2, Path.Homotopic.Quotient.refl_trans] at h3
  exact Path.Homotopic.Quotient.eq.1 h3.symm

end Loops

/-- The vertical way from a point of the strip to height `1`. -/
def Wall.ray {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] (w : Wall X W) (q : W × ℝ) :
    Path (w.strip q) (w.incl (w.after q.1)) where
  toContinuousMap := w.stripMap.comp (lineTo q 1)
  source' := congrArg w.strip (lineTo_zero q 1)
  target' := congrArg w.strip (lineTo_one q 1)

/-- **The extension over a wall is faithful**, if the group has the universal property of the HNN
extension. -/
theorem faithfulOverWall.{u, v} : FaithfulOverWall.{u, v} := by
  intro X W _ _ _ G₀ G _ _ w v₀ T₀ ι T hfull hfaith hT huniv
  -- a path to every point; to the points off the wall one with the value `1`
  have hk : ∀ x : X, ∃ k : Path (w.incl (w.after v₀)) x, ∀ h : x ∈ w.rest,
      ∃ k' : Path (w.after v₀) (⟨x, h⟩ : w.rest),
        T₀.hol k' = 1 ∧ k = k'.map w.incl.continuous := by
    intro x
    rcases w.rest_or x with hx | ⟨q, hq, rfl⟩
    · obtain ⟨k', hk'⟩ := hfull (w.after v₀) ⟨x, hx⟩ 1
      exact ⟨k'.map w.incl.continuous, fun _ ↦ ⟨k', hk', rfl⟩⟩
    · obtain ⟨k', -⟩ := hfull (w.after v₀) (w.after q.1) 1
      exact ⟨(k'.map w.incl.continuous).trans (w.ray q).symm,
        fun h ↦ absurd hq ((w.strip_mem_rest_iff q).1 h)⟩
  choose k hk using hk
  have hb : (k (w.incl (w.after v₀))).Homotopic (Path.refl _) := by
    obtain ⟨k', h1, h2⟩ := hk (w.incl (w.after v₀)) (w.after v₀).2
    rw [h2]
    exact (hfaith _ k' h1).map w.incl
  have base : ∀ x : w.rest, ∃ k' : Path (w.after v₀) x,
      T₀.hol k' = 1 ∧ ((loopTransport k).comap w.incl).hol k' = 1 := by
    intro x
    obtain ⟨k', h1, h2⟩ := hk (w.incl x) x.2
    refine ⟨k', h1, ?_⟩
    have e := loopTransport_self k hb (w.incl x)
    rw [h2] at e
    exact e
  -- the homomorphism on the group of the complement
  choose ρ hρ using fun g ↦ hfull (w.after v₀) (w.after v₀) g
  have hsame : ∀ {x y : w.rest} (p q : Path x y), T₀.hol p = T₀.hol q →
      ((loopTransport k).comap w.incl).hol p = ((loopTransport k).comap w.incl).hol q :=
    fun p q h ↦ ((loopTransport k).comap w.incl).hol_congr (hfaith.homotopic h)
  obtain ⟨f, hf⟩ : ∃ f : G₀ →* (FundamentalGroup X (w.incl (w.after v₀)))ᵐᵒᵖ,
      ∀ g, f g = ((loopTransport k).comap w.incl).hol (ρ g) :=
    ⟨MonoidHom.mk' (fun g ↦ ((loopTransport k).comap w.incl).hol (ρ g)) fun g h ↦
      (hsame (ρ (g * h)) ((ρ g).trans (ρ h)) (by rw [hρ, T₀.hol_trans, hρ, hρ])).trans
        (((loopTransport k).comap w.incl).hol_trans _ _), fun _ ↦ rfl⟩
  have hA : ∀ {x y : w.rest} (p : Path x y),
      ((loopTransport k).comap w.incl).hol p = f (T₀.hol p) := by
    intro x y p
    obtain ⟨kx, h1, h2⟩ := base x
    obtain ⟨ky, h3, h4⟩ := base y
    have e := hsame ((kx.trans p).trans ky.symm) (ρ (T₀.hol p)) (by
      rw [T₀.hol_trans, T₀.hol_trans, T₀.hol_symm, h1, h3, hρ, one_mul, inv_one, mul_one])
    rw [((loopTransport k).comap w.incl).hol_trans, ((loopTransport k).comap w.incl).hol_trans,
      ((loopTransport k).comap w.incl).hol_symm, h2, h4, one_mul, inv_one, mul_one] at e
    rw [hf]
    exact e
  -- the homomorphism on the whole group
  obtain ⟨F, hF, hFs⟩ := huniv _ f ((loopTransport k).hol (w.cross v₀)) (fun p ↦ by
    rw [← hA (p.map w.before.continuous), ← hA (p.map w.after.continuous)]
    exact w.cross_square (loopTransport k) p)
  have hc : (T.push F).comap w.incl = (loopTransport k).comap w.incl := by
    refine Transport.ext_hol fun x y p ↦ ?_
    have e1 : (T.comap w.incl).hol p = (T₀.push ι).hol p := by rw [hT]
    have e2 : F ((T.comap w.incl).hol p) = F ((T₀.push ι).hol p) := congrArg F e1
    exact (e2.trans (DFunLike.congr_fun hF (T₀.hol p))).trans (hA p).symm
  have hcross : ∀ v, (T.push F).hol (w.cross v) = (loopTransport k).hol (w.cross v) := by
    intro v
    have q : Path v₀ v := PathConnectedSpace.somePath v₀ v
    have e1 := w.cross_square (T.push F) q
    have e2 := w.cross_square (loopTransport k) q
    have e3 : (T.push F).hol (w.cross v₀) = (loopTransport k).hol (w.cross v₀) := hFs
    rw [hc, e3] at e1
    exact mul_left_cancel (e1.trans e2.symm)
  have main : ∀ (x : w.rest) (p : Path (w.incl x) (w.incl x)), T.hol p = 1 →
      p.Homotopic (Path.refl _) := by
    intro x p hp
    have e1 := uniqueOverWall X W _ w (T.push F) (loopTransport k) hc hcross x x p
    have e2 : (T.push F).hol p = 1 := (congrArg F hp).trans (map_one F)
    exact loopTransport_faithful k _ p (e1.symm.trans e2)
  intro x p hp
  rcases w.rest_or x with hx | ⟨q, -, rfl⟩
  · exact main ⟨x, hx⟩ p hp
  · refine homotopic_refl_of_conj (w.ray q).symm p (main (w.after q.1) _ ?_)
    rw [T.hol_trans, T.hol_trans, hp, mul_one, T.hol_symm (w.ray q).symm, mul_inv_cancel]

end GroupApproximation.Aspherical
