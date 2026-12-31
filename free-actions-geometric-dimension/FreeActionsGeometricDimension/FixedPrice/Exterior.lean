/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.FinRange
public import FreeActionsGeometricDimension.FixedPrice.Greendlinger
public import FreeActionsGeometricDimension.FixedPrice.Statement

/-!
# Letters outside a set of columns

Let `x : V → G` and let `S` be a set of letters.  Read a word `w` as a path in the Cayley graph of `G` that
starts at `g`.  `Lam x S g w` lists the edges of this path whose letter is not in `S`; such an edge is a pair
`(h, some v)`, the edge from `h` to `h * x v`.

For the group `RowGroup c` of a row system, the list `Lam` of a word depends, modulo the lists of the rows, only
on the value of the word (`transfer`).  Together with the Greendlinger lemma this gives `exists_shortcut`:
if the rows outside `S` are good and have at least 91 columns outside `S`, then for a word for a generator
`j ∉ S` whose list `Lam` is reduced, either its only edge outside `S` is the edge from `1` with the letter `j`,
or it has a part with at least 88 letters, the first and the last of them outside `S`, whose value is also the
value of a word with at most 12 letters.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

open Equiv

/-! ### Words and their values -/

section Words

variable {V G : Type*} [Group G] (x : V → G) (S : Set V)

theorem invRev_cons (l : V × Bool) (w : List (V × Bool)) :
    FreeGroup.invRev (l :: w) = FreeGroup.invRev w ++ [bar l] := by
  rw [invRev_eq, List.map_cons, List.reverse_cons]
  rfl

theorem val_invRev : ∀ w : List (V × Bool), val x (FreeGroup.invRev w) = (val x w)⁻¹
  | [] => by
    rw [val_nil, inv_one]
    exact val_nil x
  | l :: w => by
    rw [invRev_cons, val_append, val_invRev w, val_cons, val_nil, mul_one, stp_bar, val_cons,
      mul_inv_rev]

open Classical in
/-- The letters of `w` that are not in `S`, without their signs. -/
noncomputable def ext (w : List (V × Bool)) : List V :=
  (w.map Prod.fst).filter fun v => v ∉ S

variable {S}

theorem ext_nil : ext S [] = [] := rfl

theorem ext_cons_mem {l : V × Bool} (h : l.1 ∈ S) (w : List (V × Bool)) :
    ext S (l :: w) = ext S w := by
  classical
  rw [ext, List.map_cons, List.filter_cons_of_neg (by simpa using h)]
  rfl

theorem ext_cons_notMem {l : V × Bool} (h : l.1 ∉ S) (w : List (V × Bool)) :
    ext S (l :: w) = l.1 :: ext S w := by
  classical
  rw [ext, List.map_cons, List.filter_cons_of_pos (by simpa using h)]
  rfl

theorem ext_append (u w : List (V × Bool)) : ext S (u ++ w) = ext S u ++ ext S w := by
  rw [ext, List.map_append, List.filter_append]
  rfl

theorem length_ext_le (w : List (V × Bool)) : (ext S w).length ≤ w.length := by
  refine (List.length_filter_le _ _).trans ?_
  simp

theorem mem_ext {l : V × Bool} {w : List (V × Bool)} (h : l ∈ w) (hS : l.1 ∉ S) :
    l.1 ∈ ext S w :=
  List.mem_filter.2 ⟨List.mem_map_of_mem h, by simpa using hS⟩

theorem ext_invRev (w : List (V × Bool)) : ext S (FreeGroup.invRev w) = (ext S w).reverse := by
  have h1 : (FreeGroup.invRev w).map Prod.fst = (w.map Prod.fst).reverse := by
    rw [invRev_eq, List.map_reverse, List.map_map]
    rfl
  rw [ext, h1, List.filter_reverse]
  rfl

theorem ext_of_forall : ∀ w : List (V × Bool), (∀ l ∈ w, l.1 ∈ S) → ext S w = []
  | [], _ => rfl
  | l :: w, h => by
    rw [ext_cons_mem (h l List.mem_cons_self)]
    exact ext_of_forall w fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem forall_of_ext {w : List (V × Bool)} (h : ext S w = []) : ∀ l ∈ w, l.1 ∈ S := by
  intro l hl
  by_contra hS
  have h1 := mem_ext hl hS
  rw [h] at h1
  exact List.not_mem_nil h1

/-! ### The list of the edges outside `S` -/

variable (S)

open Classical in
/-- The edge that belongs to the letter `l`, read at `g`, if `l` is not in `S`. -/
noncomputable def eLet (g : G) (l : V × Bool) : List ((G × Option V) × Bool) :=
  if l.1 ∈ S then [] else [((cond l.2 g (g * (x l.1)⁻¹), some l.1), l.2)]

/-- The edges outside `S` of the path that starts at `g` and reads the word. -/
noncomputable def Lam : G → List (V × Bool) → List ((G × Option V) × Bool)
  | _, [] => []
  | g, l :: w => eLet x S g l ++ Lam (g * stp x l) w

variable {S}

theorem eLet_mem {l : V × Bool} (h : l.1 ∈ S) (g : G) : eLet x S g l = [] := ite_eq_left h

theorem eLet_notMem {l : V × Bool} (h : l.1 ∉ S) (g : G) :
    eLet x S g l = [((cond l.2 g (g * (x l.1)⁻¹), some l.1), l.2)] := ite_eq_right h

theorem Lam_nil (g : G) : Lam x S g [] = [] := rfl

theorem Lam_cons (g : G) (l : V × Bool) (w : List (V × Bool)) :
    Lam x S g (l :: w) = eLet x S g l ++ Lam x S (g * stp x l) w := rfl

theorem Lam_append : ∀ (u : List (V × Bool)) (g : G) (w : List (V × Bool)),
    Lam x S g (u ++ w) = Lam x S g u ++ Lam x S (g * val x u) w
  | [], g, w => by rw [List.nil_append, Lam_nil, List.nil_append, val_nil, mul_one]
  | l :: u, g, w => by
    rw [List.cons_append, Lam_cons, Lam_cons, Lam_append u, val_cons, List.append_assoc, mul_assoc]

theorem Lam_labels : ∀ (w : List (V × Bool)) (g : G),
    (Lam x S g w).map (fun f => f.1.2) = (ext S w).map some
  | [], _ => rfl
  | l :: w, g => by
    by_cases h : l.1 ∈ S
    · rw [Lam_cons, eLet_mem x h, List.nil_append, ext_cons_mem h]
      exact Lam_labels w _
    · rw [Lam_cons, eLet_notMem x h, ext_cons_notMem h, List.map_cons, ← Lam_labels w (g * stp x l),
        List.map_append]
      rfl

theorem length_Lam (w : List (V × Bool)) (g : G) : (Lam x S g w).length = (ext S w).length := by
  have h := congrArg List.length (Lam_labels x (S := S) w g)
  rwa [List.length_map, List.length_map] at h

theorem ext_of_Lam {w : List (V × Bool)} {g : G} (h : Lam x S g w = []) : ext S w = [] := by
  have h1 := length_Lam x (S := S) w g
  rw [h] at h1
  exact List.length_eq_zero_iff.1 h1.symm

theorem Lam_of_forall {w : List (V × Bool)} (h : ∀ l ∈ w, l.1 ∈ S) (g : G) : Lam x S g w = [] := by
  have h1 := length_Lam x (S := S) w g
  rw [ext_of_forall w h] at h1
  exact List.length_eq_zero_iff.1 h1

/-- Where an edge with a sign starts. -/
def fsta (f : (G × Option V) × Bool) : G := cond f.2 f.1.1 (f.1.1 * f.1.2.elim 1 x)

/-- Where an edge with a sign ends. -/
def fend (f : (G × Option V) × Bool) : G := cond f.2 (f.1.1 * f.1.2.elim 1 x) f.1.1

theorem fsta_bar (f : (G × Option V) × Bool) : fsta x (bar f) = fend x f := by
  obtain ⟨a, b⟩ := f
  cases b <;> rfl

theorem fend_bar (f : (G × Option V) × Bool) : fend x (bar f) = fsta x f := by
  obtain ⟨a, b⟩ := f
  cases b <;> rfl

theorem eLet_spec {l : V × Bool} {g : G} {f : (G × Option V) × Bool} (h : l.1 ∉ S)
    (e : eLet x S g l = [f]) :
    fsta x f = g ∧ fend x f = g * stp x l ∧ f.1.2 = some l.1 ∧ f.2 = l.2 := by
  rw [eLet_notMem x h] at e
  have e1 := (List.cons.inj e).1
  rw [← e1]
  obtain ⟨v, b⟩ := l
  cases b
  · exact ⟨inv_mul_cancel_right g (x v), rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A letter of `Lam` comes from a letter of the word. -/
theorem Lam_split : ∀ (w : List (V × Bool)) (g : G) (X Y : List ((G × Option V) × Bool))
    (f : (G × Option V) × Bool), Lam x S g w = X ++ f :: Y →
    ∃ (u : List (V × Bool)) (l : V × Bool) (u' : List (V × Bool)),
      w = u ++ l :: u' ∧ Lam x S g u = X ∧ l.1 ∉ S ∧
      eLet x S (g * val x u) l = [f] ∧ Lam x S (g * val x u * stp x l) u' = Y
  | [], g, X, Y, f, h => by
    rw [Lam_nil] at h
    exact absurd h.symm (by simp)
  | l :: w, g, X, Y, f, h => by
    rw [Lam_cons] at h
    by_cases hS : l.1 ∈ S
    · rw [eLet_mem x hS, List.nil_append] at h
      obtain ⟨u, l', u', h1, h2, h3, h4, h5⟩ := Lam_split w _ X Y f h
      refine ⟨l :: u, l', u', by rw [h1, List.cons_append], ?_, h3, ?_, ?_⟩
      · rw [Lam_cons, eLet_mem x hS, List.nil_append, h2]
      · rw [val_cons, ← mul_assoc]
        exact h4
      · rw [val_cons, ← mul_assoc]
        exact h5
    · have he := eLet_notMem x hS g
      rw [he, List.singleton_append] at h
      cases X with
      | nil =>
        have h6 := List.cons.inj h
        refine ⟨[], l, w, rfl, rfl, hS, ?_, ?_⟩
        · rw [val_nil, mul_one, he, h6.1]
        · rw [val_nil, mul_one]
          exact h6.2
      | cons f₁ X =>
        have h6 := List.cons.inj h
        obtain ⟨u, l', u', h1, h2, h3, h4, h5⟩ := Lam_split w _ X Y f h6.2
        refine ⟨l :: u, l', u', by rw [h1, List.cons_append], ?_, h3, ?_, ?_⟩
        · rw [Lam_cons, he, h2, h6.1, List.singleton_append]
        · rw [val_cons, ← mul_assoc]
          exact h4
        · rw [val_cons, ← mul_assoc]
          exact h5

theorem Lam_split_append {w : List (V × Bool)} {g : G} {X Y : List ((G × Option V) × Bool)}
    (h : Lam x S g w = X ++ Y) :
    ∃ w₁ w₂ : List (V × Bool), w = w₁ ++ w₂ ∧ Lam x S g w₁ = X ∧ Lam x S (g * val x w₁) w₂ = Y := by
  cases Y with
  | nil =>
    rw [List.append_nil] at h
    exact ⟨w, [], (List.append_nil w).symm, h, rfl⟩
  | cons f Y =>
    obtain ⟨u, l, u', h1, h2, -, h4, h5⟩ := Lam_split x w g X Y f h
    exact ⟨u, l :: u', h1, h2, by rw [Lam_cons, h4, h5, List.singleton_append]⟩

theorem eLet_bar (g : G) (l : V × Bool) :
    eLet x S g (bar l) = FreeGroup.invRev (eLet x S (g * (stp x l)⁻¹) l) := by
  by_cases h : l.1 ∈ S
  · rw [eLet_mem x h, eLet_mem x (l := bar l) h]
    rfl
  · rw [eLet_notMem x h, eLet_notMem x (l := bar l) h]
    obtain ⟨v, b⟩ := l
    cases b
    · have h1 : g * ((x v)⁻¹)⁻¹ * (x v)⁻¹ = g := inv_mul_cancel_right g (x v)⁻¹
      change [((g, some v), true)] = [((g * ((x v)⁻¹)⁻¹ * (x v)⁻¹, some v), true)]
      rw [h1]
    · rfl

theorem Lam_invRev : ∀ (w : List (V × Bool)) (g : G),
    Lam x S g (FreeGroup.invRev w) = FreeGroup.invRev (Lam x S (g * (val x w)⁻¹) w)
  | [], _ => rfl
  | l :: w, g => by
    have h1 : g * (val x (l :: w))⁻¹ = g * (val x w)⁻¹ * (stp x l)⁻¹ := by
      rw [val_cons, mul_inv_rev, mul_assoc]
    have h2 : g * (val x w)⁻¹ * (stp x l)⁻¹ * stp x l = g * (val x w)⁻¹ :=
      inv_mul_cancel_right _ _
    rw [invRev_cons, Lam_append, Lam_invRev w, val_invRev, Lam_cons x _ (bar l), Lam_nil,
      List.append_nil, eLet_bar, h1, Lam_cons, h2]
    simp only [invRev_eq, List.map_append, List.reverse_append]

/-- `Lam` of a word is reduced, unless the word has a part `l R l⁻¹` where `R` is a word in `S` with the
value `1`. -/
theorem Lam_reduced : ∀ (w : List (V × Bool)) (g : G),
    (∀ (u : List (V × Bool)) (l : V × Bool) (R u' : List (V × Bool)),
      w = u ++ l :: (R ++ bar l :: u') → (∀ y ∈ R, y.1 ∈ S) → l.1 ∉ S → val x R = 1 → False) → FreeGroup.IsReduced (Lam x S g w)
  | [], _, _ => List.isChain_nil
  | l :: w, g, h => by
    have ih := Lam_reduced w (g * stp x l) fun u l' R u' h1 h2 h3 h4 =>
      h (l :: u) l' R u' (by rw [h1, List.cons_append]) h2 h3 h4
    rw [Lam_cons]
    by_cases hS : l.1 ∈ S
    · rw [eLet_mem x hS, List.nil_append]
      exact ih
    · have he := eLet_notMem x hS g
      obtain ⟨f, hf⟩ : ∃ f, eLet x S g l = [f] := ⟨_, he⟩
      obtain ⟨-, f2, f3, f4⟩ := eLet_spec x hS hf
      rw [hf, List.singleton_append]
      rcases hL : Lam x S (g * stp x l) w with _ | ⟨y, Y⟩
      · exact List.isChain_singleton f
      · rw [hL] at ih
        refine List.isChain_cons_cons.2 ⟨fun h1 => ?_, ih⟩
        by_contra h2
        obtain ⟨R, l', u', h3, h4, h5, h6, -⟩ := Lam_split x w _ [] Y y hL
        obtain ⟨y1, -, y3, y4⟩ := eLet_spec x h5 h6
        have hlab : l'.1 = l.1 := by
          rw [← h1, f3] at y3
          exact (Option.some.inj y3).symm
        have hsgn : l'.2 = !l.2 := by
          have h7 : ∀ a b : Bool, ¬ a = b → b = !a := by decide
          rw [← y4, ← f4]
          exact h7 _ _ h2
        have hl' : l' = bar l := Prod.ext hlab hsgn
        have hy : y = bar f :=
          Prod.ext h1.symm ((y4.trans hsgn).trans (congrArg Bool.not f4.symm))
        rw [hy, fsta_bar, f2] at y1
        have hR : val x R = 1 := by
          have h9 : g * stp x l * 1 = g * stp x l * val x R := by
            rw [mul_one]
            exact y1
          exact (mul_left_cancel h9).symm
        exact h [] l R u' (by rw [h3, hl', List.nil_append]) (forall_of_ext (ext_of_Lam x h4)) hS hR

end Words

/-! ### The group of a row system -/

section Presented

variable {V T : Type} (c : T → Fin 100 → V)

/-- The generators of the group of a row system. -/
noncomputable def gen (v : V) : RowGroup c := PresentedGroup.of v

/-- The word of a row. -/
def rowL (t : T) : List (V × Bool) := (List.ofFn (c t)).map fun v => (v, true)

theorem mk_cons (l : V × Bool) (w : List (V × Bool)) :
    FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w :=
  (FreeGroup.mul_mk (L₁ := [l]) (L₂ := w)).symm

theorem mk_positive : ∀ l : List V,
    FreeGroup.mk (l.map fun v => (v, true)) = (l.map FreeGroup.of).prod
  | [] => FreeGroup.one_eq_mk.symm
  | v :: l => by
    rw [List.map_cons, mk_cons, mk_positive l, List.map_cons, List.prod_cons]
    rfl

theorem mk_rowL (t : T) : FreeGroup.mk (rowL c t) = rowWord c t := by
  rw [rowL, mk_positive, List.map_ofFn]
  rfl

theorem val_gen : ∀ w : List (V × Bool),
    val (gen c) w = PresentedGroup.mk (Set.range (rowWord c)) (FreeGroup.mk w)
  | [] => (map_one (PresentedGroup.mk (Set.range (rowWord c)))).symm
  | l :: w => by
    rw [val_cons, mk_cons, map_mul, val_gen w]
    congr 1
    obtain ⟨v, b⟩ := l
    cases b
    · exact (map_inv (PresentedGroup.mk (Set.range (rowWord c))) (FreeGroup.of v)).symm
    · rfl

theorem val_rowL (t : T) : val (gen c) (rowL c t) = 1 := by
  rw [val_gen, mk_rowL]
  exact PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure ⟨t, rfl⟩)

theorem length_rowL (t : T) : (rowL c t).length = 100 := by
  rw [rowL, List.length_map, List.length_ofFn]

variable {c}

theorem mem_rowL {t : T} {l : V × Bool} (h : l ∈ rowL c t) : l.1 ∈ Set.range (c t) ∧ l.2 = true := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
  exact ⟨List.mem_ofFn.1 hv, rfl⟩

theorem rowL_nodup {t : T} (h : Function.Injective (c t)) : (rowL c t).Nodup :=
  (List.nodup_ofFn.2 h).map fun _ _ e => (Prod.ext_iff.1 e).1

theorem ext_rowL_nodup {S : Set V} {t : T} (h : Function.Injective (c t)) :
    (ext S (rowL c t)).Nodup := by
  have h1 : (rowL c t).map Prod.fst = List.ofFn (c t) := by
    rw [rowL, List.map_map]
    exact List.map_id _
  rw [ext, h1]
  exact (List.nodup_ofFn.2 h).filter _

variable (c) (S : Set V) {Q : Type} [Group Q] (q : FreeGroup (RowGroup c × Option V) →* Q)

/-- The generator `v` moves `(g, k)` to `(g x_v, k e)`, where `e` is the edge from `g` with the letter `v`. -/
noncomputable def shift (v : V) : Perm (RowGroup c × Q) where
  toFun y := (y.1 * gen c v, y.2 * q (FreeGroup.mk (eLet (gen c) S y.1 (v, true))))
  invFun y := (y.1 * (gen c v)⁻¹,
    y.2 * (q (FreeGroup.mk (eLet (gen c) S (y.1 * (gen c v)⁻¹) (v, true))))⁻¹)
  left_inv y := by
    refine Prod.ext (mul_inv_cancel_right _ _) ?_
    try dsimp only
    rw [mul_inv_cancel_right y.1, mul_inv_cancel_right]
  right_inv y := by
    refine Prod.ext (inv_mul_cancel_right _ _) ?_
    try dsimp only
    rw [inv_mul_cancel_right]

theorem shift_act : ∀ (w : List (V × Bool)) (g : RowGroup c) (k : Q),
    (FreeGroup.lift (fun v => (shift c S q v)⁻¹) (FreeGroup.mk w))⁻¹ (g, k) =
      (g * val (gen c) w, k * q (FreeGroup.mk (Lam (gen c) S g w)))
  | [], g, k => by
    rw [Lam_nil, val_nil, ← FreeGroup.one_eq_mk, ← FreeGroup.one_eq_mk, map_one, map_one, inv_one,
      Perm.one_apply, mul_one, mul_one]
  | l :: w, g, k => by
    have hl : (FreeGroup.lift (fun v => (shift c S q v)⁻¹) (FreeGroup.mk [l]))⁻¹ (g, k) =
        (g * stp (gen c) l, k * q (FreeGroup.mk (eLet (gen c) S g l))) := by
      obtain ⟨v, b⟩ := l
      cases b
      · have h1 : FreeGroup.lift (fun v => (shift c S q v)⁻¹) (FreeGroup.mk [(v, false)]) =
            shift c S q v := by
          change FreeGroup.lift (fun v => (shift c S q v)⁻¹) (FreeGroup.of v)⁻¹ = _
          rw [map_inv, FreeGroup.lift_apply_of, inv_inv]
        have h2 : eLet (gen c) S g (v, false) =
            FreeGroup.invRev (eLet (gen c) S (g * (gen c v)⁻¹) (v, true)) :=
          eLet_bar (gen c) g (v, true)
        rw [h1, h2, ← FreeGroup.inv_mk, map_inv]
        rfl
      · have h1 : FreeGroup.lift (fun v => (shift c S q v)⁻¹) (FreeGroup.mk [(v, true)]) =
            (shift c S q v)⁻¹ := by
          change FreeGroup.lift (fun v => (shift c S q v)⁻¹) (FreeGroup.of v) = _
          rw [FreeGroup.lift_apply_of]
        rw [h1, inv_inv]
        rfl
    rw [mk_cons, map_mul, mul_inv_rev, Perm.mul_apply, hl, shift_act w, val_cons, Lam_cons,
      ← FreeGroup.mul_mk, map_mul, mul_assoc, mul_assoc]

/-- Modulo the lists of the rows, `Lam` of a word depends only on the value of the word. -/
theorem transfer (N : Subgroup (FreeGroup (RowGroup c × Option V))) [N.Normal]
    (hN : ∀ t g, FreeGroup.mk (Lam (gen c) S g (rowL c t)) ∈ N) {w w' : List (V × Bool)}
    (h : val (gen c) w = val (gen c) w') (g : RowGroup c) :
    QuotientGroup.mk' N (FreeGroup.mk (Lam (gen c) S g w)) =
      QuotientGroup.mk' N (FreeGroup.mk (Lam (gen c) S g w')) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = FreeGroup.lift fun v => (shift c S (QuotientGroup.mk' N) v)⁻¹ :=
    ⟨_, rfl⟩
  have hk : Subgroup.normalClosure (Set.range (rowWord c)) ≤ Φ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨t, rfl⟩
    have h1 : (Φ (rowWord c t))⁻¹ = 1 := by
      refine Equiv.ext fun y => ?_
      obtain ⟨g, k⟩ := y
      have h2 : QuotientGroup.mk' N (FreeGroup.mk (Lam (gen c) S g (rowL c t))) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (hN t g)
      rw [← mk_rowL, hΦ, shift_act, val_rowL, h2, mul_one, mul_one, Perm.one_apply]
    exact MonoidHom.mem_ker.2 (inv_eq_one.1 h1)
  have h1 : Φ (FreeGroup.mk w) = Φ (FreeGroup.mk w') := by
    have h2 : (FreeGroup.mk w)⁻¹ * FreeGroup.mk w' ∈
        Subgroup.normalClosure (Set.range (rowWord c)) := by
      refine PresentedGroup.mk_eq_one_iff.1 ?_
      rw [map_mul, map_inv, ← val_gen, ← val_gen, h, inv_mul_cancel]
    have h3 : Φ ((FreeGroup.mk w)⁻¹ * FreeGroup.mk w') = 1 :=
      MonoidHom.mem_ker.1 (hk h2)
    rw [map_mul, map_inv] at h3
    exact inv_mul_eq_one.1 h3
  have h2 : (Φ (FreeGroup.mk w))⁻¹ (g, 1) = (Φ (FreeGroup.mk w'))⁻¹ (g, 1) := by rw [h1]
  rw [hΦ, shift_act, shift_act] at h2
  have h3 := congrArg Prod.snd h2
  change 1 * _ = 1 * _ at h3
  rwa [one_mul, one_mul] at h3

end Presented

/-! ### Cells of the rows outside `S` -/

section RowCells

variable {V T : Type} (c : T → Fin 100 → V) (S : Set V) (j : V)

/-- The boundaries: the row `t` read from `g`, for all rows with a column outside `S`, and one more cell for the
generator `j`, with the new letter `(1, none)`. -/
noncomputable def bdC : Option (RowGroup c × {t : T // ∃ i, c t i ∉ S}) →
    List (RowGroup c × Option V)
  | none => [(1, none), (1, some j)]
  | some y => (Lam (gen c) S y.1 (rowL c y.2.1)).map Prod.fst

variable {c S j}

theorem Lam_rowL_sign {t : T} {g : RowGroup c} {f : (RowGroup c × Option V) × Bool}
    (hf : f ∈ Lam (gen c) S g (rowL c t)) :
    ∃ (u : List (V × Bool)) (v : V) (u' : List (V × Bool)),
      rowL c t = u ++ (v, true) :: u' ∧ v ∉ S ∧
      f = ((g * val (gen c) u, some v), true) := by
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hf
  obtain ⟨u, l, u', h1, -, h3, h4, -⟩ := Lam_split (gen c) _ g X Y f hXY
  obtain ⟨f1, -, f3, f4⟩ := eLet_spec (gen c) h3 h4
  have hl : l.2 = true := (mem_rowL (c := c) (t := t) (l := l) (by
    rw [h1]
    exact List.mem_append_right _ List.mem_cons_self)).2
  have hl' : l = (l.1, true) := Prod.ext rfl hl
  refine ⟨u, l.1, u', by rw [← hl']; exact h1, h3, ?_⟩
  obtain ⟨⟨a, o⟩, b⟩ := f
  have hb : b = true := f4.trans hl
  subst hb
  exact Prod.ext (Prod.ext f1 f3) rfl

theorem cellR_some (y : RowGroup c × {t : T // ∃ i, c t i ∉ S}) :
    cellR (bdC c S j) (some y) = Lam (gen c) S y.1 (rowL c y.2.1) := by
  change ((Lam (gen c) S y.1 (rowL c y.2.1)).map Prod.fst).map (fun a => (a, true)) = _
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun f hf => ?_).trans (List.map_id _)
  obtain ⟨u, v, u', _, _, h⟩ := Lam_rowL_sign hf
  subst h
  rfl

theorem mem_bdC_some {y : RowGroup c × {t : T // ∃ i, c t i ∉ S}} {a : RowGroup c × Option V}
    (ha : a ∈ bdC c S j (some y)) :
    ∃ (u : List (V × Bool)) (v : V) (u' : List (V × Bool)),
      rowL c y.2.1 = u ++ (v, true) :: u' ∧ v ∉ S ∧
      a = (y.1 * val (gen c) u, some v) := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
  obtain ⟨u, v, u', h1, h2, h3⟩ := Lam_rowL_sign hf
  exact ⟨u, v, u', h1, h2, congrArg Prod.fst h3⟩

/-- What we need of the rows with a column outside `S`. -/
def Saturated (c : T → Fin 100 → V) (S : Set V) : Prop :=
  ∀ t, (∃ i, c t i ∉ S) → ¬ IsBad c t ∧ 91 ≤ (ext S (rowL c t)).length

theorem Saturated.injective (hS : Saturated c S) {t : T} (ht : ∃ i, c t i ∉ S) :
    Function.Injective (c t) := by
  by_contra h
  exact (hS t ht).1 (Or.inl h)

theorem small_bdC (hS : Saturated c S) {w : List (V × Bool)}
    (hred : FreeGroup.IsReduced (Lam (gen c) S 1 w))
    (hne : Lam (gen c) S 1 w ≠ [((1, some j), true)]) :
    Small (bdC c S j) none (1, none) (1, some j) (Lam (gen c) S 1 w) where
  nodup := by
    rintro (_ | ⟨g, t⟩)
    · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
      exact Option.some_ne_none j (Prod.ext_iff.1 (List.mem_singleton.1 h)).2.symm
    · have h1 := ext_rowL_nodup (S := S) (hS.injective t.2)
      have h2 := h1.map (Option.some_injective V)
      rw [← Lam_labels (gen c) (rowL c t.1) g] at h2
      refine List.Nodup.of_map Prod.snd ?_
      change (((Lam (gen c) S g (rowL c t.1)).map Prod.fst).map Prod.snd).Nodup
      rw [List.map_map]
      exact h2
  two := by
    have key : ∀ (y : RowGroup c × {t : T // ∃ i, c t i ∉ S}) (a b : RowGroup c × Option V),
        a ≠ b → a ∈ bdC c S j none → b ∈ bdC c S j none → a ∈ bdC c S j (some y) →
        b ∈ bdC c S j (some y) → False := by
      intro y a b hab ha hb ha' hb'
      obtain ⟨_, v, _, _, _, h1⟩ := mem_bdC_some ha'
      obtain ⟨_, v', _, _, _, h2⟩ := mem_bdC_some hb'
      have h3 : ∀ a : RowGroup c × Option V, a ∈ bdC c S j none → a.2 ≠ none →
          a = (1, some j) := by
        intro a ha hn
        rcases List.mem_cons.1 ha with h | h
        · exact (hn (congrArg Prod.snd h)).elim
        · exact List.mem_singleton.1 h
      refine hab ((h3 a ha ?_).trans (h3 b hb ?_).symm)
      · rw [h1]
        exact Option.some_ne_none v
      · rw [h2]
        exact Option.some_ne_none v'
    rintro (_ | y) (_ | y') a b hab ha hb ha' hb'
    · rfl
    · exact (key y' a b hab ha hb ha' hb').elim
    · exact (key y a b hab ha' hb' ha hb).elim
    · obtain ⟨u₁, v₁, r₁, h1, -, a1⟩ := mem_bdC_some ha
      obtain ⟨u₂, v₂, r₂, h2, -, b1⟩ := mem_bdC_some hb
      obtain ⟨u₃, v₃, r₃, h3, -, a2⟩ := mem_bdC_some ha'
      obtain ⟨u₄, v₄, r₄, h4, -, b2⟩ := mem_bdC_some hb'
      have e13 : v₃ = v₁ := by
        rw [a1] at a2
        exact (Option.some.inj (Prod.ext_iff.1 a2).2).symm
      have e24 : v₄ = v₂ := by
        rw [b1] at b2
        exact (Option.some.inj (Prod.ext_iff.1 b2).2).symm
      rw [e13] at h3
      rw [e24] at h4
      have hn := rowL_nodup (hS.injective y.2.2)
      have uniq : ∀ {l : V × Bool} {p p' q q' : List (V × Bool)},
          rowL c y.2.1 = p ++ l :: q → rowL c y.2.1 = p' ++ l :: q' → p = p' := by
        intro l p p' q q' e e'
        have n1 := hn
        have n2 := hn
        rw [e] at n1
        rw [e'] at n2
        exact (split_unique (e.symm.trans e') (notMem_of_nodup_append_cons' n1).1
          (notMem_of_nodup_append_cons' n2).1).1
      have hv : v₁ ≠ v₂ := by
        intro h
        rw [← h] at h2 b1
        rw [← uniq h1 h2] at b1
        exact hab (a1.trans b1.symm)
      have hmem : ∀ {t : T} {p q : List (V × Bool)} {v : V},
          rowL c t = p ++ (v, true) :: q → v ∈ Set.range (c t) := by
        intro t p q v e
        exact (mem_rowL (c := c) (t := t) (l := (v, true)) (by
          rw [e]
          exact List.mem_append_right _ List.mem_cons_self)).1
      have ht : y'.2.1 = y.2.1 := by
        by_contra h
        exact (hS y.2.1 y.2.2).1 (Or.inr ⟨y'.2.1, h, v₁, v₂, hv, hmem h1, hmem h2, hmem h3,
          hmem h4⟩)
      rw [ht] at h3
      have hu := uniq h1 h3
      rw [a1, ← hu] at a2
      have hg : y.1 = y'.1 := mul_right_cancel (Prod.ext_iff.1 a2).1
      exact congrArg some (Prod.ext hg (Subtype.ext ht.symm))
  special := rfl
  notMem := by
    rintro (_ | y) hy h
    · exact hy rfl
    · obtain ⟨_, v, _, _, _, h1⟩ := mem_bdC_some h
      exact Option.some_ne_none v (Prod.ext_iff.1 h1).2.symm
  seven := by
    rintro (_ | y) hy
    · exact absurd rfl hy
    · have h1 := (hS y.2.1 y.2.2).2
      have h2 : (bdC c S j (some y)).length = (ext S (rowL c y.2.1)).length := by
        change ((Lam (gen c) S y.1 (rowL c y.2.1)).map Prod.fst).length = _
        rw [List.length_map, length_Lam]
      omega
  red := hred
  w_ne := by
    intro f hf h
    obtain ⟨X, Y, hXY⟩ := List.append_of_mem hf
    obtain ⟨u, l, u', -, -, h3, h4, -⟩ := Lam_split (gen c) _ 1 X Y f hXY
    obtain ⟨-, -, f3, -⟩ := eLet_spec (gen c) h3 h4
    rw [h] at f3
    exact Option.some_ne_none l.1 f3.symm
  w_ne_e := hne

/-- A word for the generator `j ∉ S` gives a trivial word in the cells. -/
theorem mk_mem_cells (hj : j ∉ S) {w : List (V × Bool)} (hw : val (gen c) w = gen c j) :
    FreeGroup.mk (((1, none), true) :: Lam (gen c) S 1 w) ∈
      Subgroup.normalClosure (Set.range fun y => FreeGroup.mk (cellR (bdC c S j) y)) := by
  obtain ⟨N, hN⟩ : ∃ N, N =
      Subgroup.normalClosure (Set.range fun y => FreeGroup.mk (cellR (bdC c S j) y)) := ⟨_, rfl⟩
  have hNn : N.Normal := by
    rw [hN]
    exact Subgroup.normalClosure_normal
  have hrow : ∀ t g, FreeGroup.mk (Lam (gen c) S g (rowL c t)) ∈ N := by
    intro t g
    by_cases ht : ∃ i, c t i ∉ S
    · have h1 : FreeGroup.mk (cellR (bdC c S j) (some (g, ⟨t, ht⟩))) ∈ N := by
        rw [hN]
        exact Subgroup.subset_normalClosure ⟨some (g, ⟨t, ht⟩), rfl⟩
      rw [cellR_some] at h1
      exact h1
    · have h1 : ∀ l ∈ rowL c t, l.1 ∈ S := by
        intro l hl
        obtain ⟨i, hi⟩ := (mem_rowL hl).1
        by_contra h
        exact ht ⟨i, by rw [hi]; exact h⟩
      rw [Lam_of_forall (gen c) h1, ← FreeGroup.one_eq_mk]
      exact N.one_mem
  have hj1 : val (gen c) [(j, true)] = gen c j := by
    rw [val_cons, val_nil, mul_one]
    rfl
  have h1 := transfer c S N hrow (hw.trans hj1.symm) 1
  have h2 : Lam (gen c) S 1 [(j, true)] = [((1, some j), true)] := by
    have h3 : eLet (gen c) S 1 (j, true) = [((1, some j), true)] :=
      eLet_notMem (gen c) (l := (j, true)) hj 1
    rw [Lam_cons, h3, Lam_nil, List.append_nil]
  rw [h2] at h1
  rw [← hN, mk_cons]
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change QuotientGroup.mk' N _ = 1
  rw [map_mul, h1, ← map_mul, ← mk_cons]
  refine (QuotientGroup.eq_one_iff _).2 ?_
  rw [hN]
  exact Subgroup.subset_normalClosure ⟨none, rfl⟩

theorem exists_append_of_isRotated {β : Type*} {l l' : List β} (h : l.IsRotated l') :
    ∃ X Y, l = X ++ Y ∧ l' = Y ++ X := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨l.take (n % l.length), l.drop (n % l.length), (List.take_append_drop _ _).symm,
    List.rotate_eq_drop_append_take_mod⟩

/-- A cell is the list `Lam` of a word of 100 letters with the value `1`. -/
theorem exists_cell_word (hS : Saturated c S) (y : RowGroup c × {t : T // ∃ i, c t i ∉ S})
    (s : Bool) : ∃ W : List (V × Bool), W.length = 100 ∧ val (gen c) W = 1 ∧
      91 ≤ (ext S W).length ∧ (ext S W).Nodup ∧
      Lam (gen c) S y.1 W = cellWord (cellR (bdC c S j)) (some y, s) := by
  have h1 := (hS y.2.1 y.2.2).2
  have h2 := ext_rowL_nodup (S := S) (hS.injective y.2.2)
  cases s
  · refine ⟨FreeGroup.invRev (rowL c y.2.1), ?_, ?_, ?_, ?_, ?_⟩
    · rw [invRev_eq, List.length_reverse, List.length_map, length_rowL]
    · rw [val_invRev, val_rowL, inv_one]
    · rw [ext_invRev, List.length_reverse]
      exact h1
    · rw [ext_invRev]
      exact List.nodup_reverse.2 h2
    · rw [Lam_invRev, val_rowL, inv_one, mul_one, ← cellR_some (j := j) y]
      rfl
  · refine ⟨rowL c y.2.1, length_rowL c _, val_rowL c _, h1, h2, ?_⟩
    rw [← cellR_some (j := j) y]
    rfl

/-- **The shortcut.**  See the head of the file. -/
theorem exists_shortcut (hS : Saturated c S) (hj : j ∉ S) {w : List (V × Bool)}
    (hw : val (gen c) w = gen c j) (hred : FreeGroup.IsReduced (Lam (gen c) S 1 w)) :
    Lam (gen c) S 1 w = [((1, some j), true)] ∨
      ∃ (w₁ : List (V × Bool)) (l₁ : V × Bool) (w₂ : List (V × Bool)) (l₂ : V × Bool)
        (w₃ ζ : List (V × Bool)),
        w = w₁ ++ l₁ :: (w₂ ++ l₂ :: w₃) ∧ l₁.1 ∉ S ∧ l₂.1 ∉ S ∧
        (∀ y ∈ w₂ ++ [l₂], y.1 ≠ l₁.1) ∧ (∀ y ∈ l₁ :: w₂, y.1 ≠ l₂.1) ∧ 86 ≤ w₂.length ∧
        ζ.length ≤ 12 ∧ val (gen c) ζ = val (gen c) (l₁ :: (w₂ ++ [l₂])) := by
  by_cases hne : Lam (gen c) S 1 w = [((1, some j), true)]
  · exact Or.inl hne
  right
  obtain ⟨y, hy, s, J, v, hJ, hv, hrot⟩ :=
    greendlinger (small_bdC hS hred hne) (mk_mem_cells hj hw)
  rcases y with _ | y
  · exact absurd rfl hy
  obtain ⟨W, hW1, hW2, hW3, hW4, hW5⟩ := exists_cell_word (j := j) hS y s
  rw [← hW5] at hrot
  obtain ⟨X, Y, hX, hY⟩ := exists_append_of_isRotated hrot
  obtain ⟨W₁, W₂, hW, hY1, hX1⟩ := Lam_split_append (gen c) hY
  -- the row, read from the place where the piece begins
  obtain ⟨g', hg'⟩ : ∃ g', g' = y.1 * val (gen c) W₁ := ⟨_, rfl⟩
  have hval : val (gen c) W₂ * val (gen c) W₁ = 1 := by
    rw [hW, val_append] at hW2
    exact mul_eq_one_comm.1 hW2
  have hL : Lam (gen c) S g' (W₂ ++ W₁) = FreeGroup.invRev J ++ v := by
    have h1 : g' * val (gen c) W₂ = y.1 := by
      rw [hW, val_append] at hW2
      rw [hg', mul_assoc, hW2, mul_one]
    rw [Lam_append, h1, hg', hX1, hY1, hX]
  have hlen : (W₂ ++ W₁).length = 100 := by
    rw [hW, List.length_append] at hW1
    rw [List.length_append]
    omega
  have hext : 91 ≤ (ext S (W₂ ++ W₁)).length := by
    rw [hW, ext_append, List.length_append] at hW3
    rw [ext_append, List.length_append]
    omega
  have hextn : (ext S (W₂ ++ W₁)).Nodup := by
    rw [hW, ext_append] at hW4
    rw [ext_append]
    exact List.perm_append_comm.nodup_iff.1 hW4
  have hJv : (FreeGroup.invRev J).length + v.length = (ext S (W₂ ++ W₁)).length := by
    rw [← length_Lam (gen c) (W₂ ++ W₁) g', hL, List.length_append]
  have hJlen : (FreeGroup.invRev J).length = J.length := by
    rw [invRev_eq, List.length_reverse, List.length_map]
  -- the first and the last letter of the piece
  obtain ⟨X₁, X₂, hJ⟩ := hJ
  rcases J with _ | ⟨a, J₁⟩
  · rw [hJlen, List.length_nil] at hJv
    omega
  rcases List.eq_nil_or_concat' J₁ with h0 | ⟨J₂, b, rfl⟩
  · rw [hJlen, h0, List.length_singleton] at hJv
    omega
  have hLw : Lam (gen c) S 1 w = X₁ ++ a :: (J₂ ++ b :: X₂) := by
    rw [← hJ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨w₁, l₁, r₁, e1, -, n1, a1, k1⟩ := Lam_split (gen c) w 1 X₁ _ a hLw
  obtain ⟨w₂, l₂, w₃, e2, k2, n2, a2, -⟩ := Lam_split (gen c) r₁ _ J₂ X₂ b k1
  obtain ⟨sa, -, -, -⟩ := eLet_spec (gen c) n1 a1
  obtain ⟨-, fb, -, -⟩ := eLet_spec (gen c) n2 a2
  have hJ' : FreeGroup.invRev (a :: (J₂ ++ [b])) ++ v =
      [] ++ bar b :: (FreeGroup.invRev J₂ ++ bar a :: v) := by
    simp only [invRev_eq, List.map_cons, List.map_append, List.reverse_cons, List.reverse_append,
      List.map_nil, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
  rw [hJ'] at hL
  obtain ⟨u₁, m₁, r₂, e3, k3, n3, a3, k4⟩ := Lam_split (gen c) (W₂ ++ W₁) g' [] _ _ hL
  obtain ⟨u₂, m₂, u₃, e4, -, n4, a4, k6⟩ := Lam_split (gen c) r₂ _ _ v _ k4
  obtain ⟨sb, -, -, -⟩ := eLet_spec (gen c) n3 a3
  obtain ⟨-, fa, -, -⟩ := eLet_spec (gen c) n4 a4
  rw [fsta_bar] at sb
  rw [fend_bar] at fa
  -- the letters of the piece are different
  have hpiece : Lam (gen c) S (1 * val (gen c) w₁) (l₁ :: (w₂ ++ [l₂])) = a :: (J₂ ++ [b]) := by
    rw [Lam_cons, a1, Lam_append, k2, Lam_cons, a2, Lam_nil, List.append_nil,
      List.singleton_append]
  have hnd : (ext S (l₁ :: (w₂ ++ [l₂]))).Nodup := by
    have h1 := hextn.map (Option.some_injective V)
    rw [← Lam_labels (gen c) _ g', hL, ← hJ', List.map_append] at h1
    have h2 := h1.of_append_left
    have h3 : (FreeGroup.invRev (a :: (J₂ ++ [b]))).map (fun f => f.1.2) =
        ((a :: (J₂ ++ [b])).map fun f => f.1.2).reverse := by
      rw [invRev_eq, List.map_reverse, List.map_map]
      rfl
    rw [h3, List.nodup_reverse, ← hpiece, Lam_labels] at h2
    exact List.Nodup.of_map some h2
  have hlenJ : (a :: (J₂ ++ [b])).length ≤ w₂.length + 2 := by
    rw [← hpiece, length_Lam]
    have h1 : (l₁ :: (w₂ ++ [l₂])).length = w₂.length + 2 := by simp
    exact (length_ext_le _).trans h1.le
  refine ⟨w₁, l₁, w₂, l₂, w₃, u₃ ++ u₁, by rw [e1, e2], n1, n2, ?_, ?_, by omega, ?_, ?_⟩
  · intro z hz h
    rw [ext_cons_notMem n1] at hnd
    refine (List.nodup_cons.1 hnd).1 ?_
    rw [← h]
    exact mem_ext hz (by rw [h]; exact n1)
  · intro z hz h
    have h1 : l₁ :: (w₂ ++ [l₂]) = (l₁ :: w₂) ++ [l₂] := rfl
    rw [h1, ext_append, ext_cons_notMem n2] at hnd
    refine (notMem_of_nodup_append_cons' hnd).1 ?_
    rw [← h]
    exact mem_ext hz (by rw [h]; exact n2)
  · have h1 := length_ext_le (S := S) u₂
    have h2 := ext_of_Lam (gen c) k3
    have h3 := congrArg List.length k6
    rw [length_Lam] at h3
    rw [e3, e4, List.length_append, List.length_cons, List.length_append, List.length_cons] at hlen
    rw [e3, e4, ext_append, ext_cons_notMem n3, ext_append, ext_cons_notMem n4, h2,
      List.length_append, List.length_cons, List.length_append, List.length_cons,
      List.length_nil] at hext
    rw [List.length_append]
    omega
  · have h1 : val (gen c) (W₂ ++ W₁) = 1 := by rw [val_append, hval]
    rw [e3, e4, val_append, val_cons, val_append, val_cons] at h1
    have h2 : val (gen c) u₃ = (fsta (gen c) a)⁻¹ * g' := by
      rw [fa]
      refine eq_inv_mul_of_mul_eq ?_
      have h3 : g' * val (gen c) u₁ * stp (gen c) m₁ * val (gen c) u₂ * stp (gen c) m₂ *
          val (gen c) u₃ = g' * (val (gen c) u₁ * (stp (gen c) m₁ * (val (gen c) u₂ *
            (stp (gen c) m₂ * val (gen c) u₃)))) := by
        simp only [mul_assoc]
      rw [h3, h1, mul_one]
    have h4 : val (gen c) u₁ = g'⁻¹ * fend (gen c) b := by
      rw [sb, inv_mul_cancel_left]
    have h5 : val (gen c) (l₁ :: (w₂ ++ [l₂])) = (fsta (gen c) a)⁻¹ * fend (gen c) b := by
      rw [sa, fb, val_cons, val_append, val_cons, val_nil, mul_one]
      simp only [one_mul, mul_assoc, inv_mul_cancel_left]
    rw [h5, val_append, h2, h4, mul_assoc, mul_inv_cancel_left]

end RowCells

end FreeActionsGeometricDimension.FixedPrice
