/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.BarArrowTable
public import HenryConjecture641.StrictCat.BarChecks
public import HenryConjecture641.StrictCat.BarsOver
public import HenryConjecture641.StrictCat.Fresh
public import HenryConjecture641.StrictCat.OfParts
public import Mathlib.Tactic.DeriveFintype

/-!
# On the 188 cells around the two bars the cup product has the value 1

`cellCertificate`: over every strict cup product there is a finite diagram of pastings with a cycle
of dimension 6 on which the cup product of the two classes of degree 3 is 1.

The diagram of the two crossing bars is in print: Zhenyu Sun, *Counterexamples to homotopical
pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026. The cells, their pastings and
the chains are in `BarCells`, the finite checks in `BarChecks`; here they are put together.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

deriving instance Fintype for St
deriving instance Fintype for Col
deriving instance Fintype for Arr
deriving instance Fintype for Pr
deriving instance Fintype for CertCell

/-! ## Sums over lists -/

section Sums

variable {α : Type} [DecidableEq α]

/-- The function that is 1 on the list. -/
def ind (l : List α) (a : α) : ZMod 2 := if a ∈ l then 1 else 0

theorem mem_of_ind {l : List α} {a : α} (h : ind l a ≠ 0) : a ∈ l :=
  Classical.byContradiction fun h' => h (ite_eq_right h')

theorem sum_ind [Fintype α] {l : List α} (hl : l.Nodup) (F : α → ZMod 2) :
    ∑ a, ind l a * F a = (l.map F).sum := by
  rw [← List.sum_toFinset F hl]
  have h₁ : ∑ a ∈ l.toFinset, ind l a * F a = ∑ a, ind l a * F a :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [ind, ite_eq_right fun h => ha (List.mem_toFinset.2 h), zero_mul]
  rw [← h₁]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ind, ite_eq_left (List.mem_toFinset.1 ha), one_mul]

theorem sum_ind_one [Fintype α] {l : List α} (hl : l.Nodup) :
    ∑ a, ind l a = (l.map fun _ => (1 : ZMod 2)).sum := by
  rw [← sum_ind hl]
  exact Finset.sum_congr rfl fun a _ => (mul_one _).symm

/-- A functional that is given by a list. -/
def ofList (l : List (α × ℤ)) (v : α) : ℤ := (l.map fun p => if v = p.1 then p.2 else 0).sum

theorem ofList_zero {l : List (α × ℤ)} {v : α} (h : ∀ p ∈ l, p.1 ≠ v) : ofList l v = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right fun h' => h p hp h'.symm

theorem sum_ofList [Fintype α] (F : α → ℤ) (l : List (α × ℤ)) :
    ∑ v, F v * ofList l v = (l.map fun p => F p.1 * p.2).sum := by
  induction l with
  | nil => exact Finset.sum_eq_zero fun v _ => mul_zero _
  | cons p l ih =>
    have h₁ (v : α) : F v * ofList (p :: l) v =
        F v * (if v = p.1 then p.2 else 0) + F v * ofList l v := by
      rw [ofList, List.map_cons, List.sum_cons, mul_add]
      rfl
    rw [Finset.sum_congr rfl fun v _ => h₁ v, Finset.sum_add_distrib, ih, List.map_cons,
      List.sum_cons]
    refine congrArg (· + _) ?_
    rw [Finset.sum_eq_single p.1]
    · rw [ite_eq_left rfl]
    · intro v _ hv
      rw [ite_eq_right hv, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

end Sums

/-! ## The pastings as parts of the table -/

namespace Part

variable {D : NUCat.{0}} {T : ArrowTable D} (S : Part T)

/-- The criterion for a part of a table of arrows. -/
theorem acyclic (v : T.A) (hv : v ∈ S.S)
    (h₀ : ∀ b ∈ S.S, T.dim b = 0 → (∀ e ∈ S.S, 0 < T.dim e → T.f true e ≠ b) → b = v)
    (h₂ : ∀ b ∈ S.S, ∀ b' ∈ S.S, 0 < T.dim b → 0 < T.dim b' →
      (∀ e ∈ S.S, 0 < T.dim e → T.f true e ≠ b) → (∀ e ∈ S.S, 0 < T.dim e → T.f true e ≠ b') →
        T.f true b = T.f true b' → b = b') : S.cx.Acyclic := by
  have ht (b : S.glob.B) (hb : ¬ S.glob.IsTgt b) (e : T.A) (he : e ∈ S.S) (hd : 0 < T.dim e) :
      T.f true e ≠ b.1 := fun h =>
    hb ⟨⟨e, he⟩, hd, Subtype.ext ((S.glob_f true ⟨e, he⟩ hd).trans h)⟩
  refine Glob.acyclic (G := S.glob) ⟨v, hv⟩ (fun b hb hb' => ?_) fun b b' hb hb' h => ?_
  · exact Subtype.ext (h₀ b.1 b.2 hb (ht b hb'))
  · refine Subtype.ext (h₂ b.1 b.2 b'.1 b'.2 hb.1 hb'.1 (ht b hb.2) (ht b' hb'.2) ?_)
    rw [← S.glob_f true b hb.1, ← S.glob_f true b' hb'.1, h]

end Part

section Table

variable {E : NUCat.{0}} {D : Cells E.carrier} (H : D.Drawn E.str) (hD : D.HasDims E.str)

namespace CertCell

/-- The pasting of a cell. -/
noncomputable def part (e : CertCell) : Part (H.table hD) where
  S := (e.arrs.toFinset : Finset Arr)
  closed s a ha h := by
    have h₁ : (a : Arr) ∈ e.arrs := List.mem_toFinset.1 ha
    have h₂ : Arr.face s a ∈ e.arrs := e.face_mem a h₁ h s
    exact List.mem_toFinset.2 h₂
  rk := Arr.rk
  rk_s a _ h := Arr.rk_src a h
  rk_t a _ h := Arr.rk_tgt a h
  dual a := (ofList (Arr.dl e.side a) : BarCell → ℤ)
  dual_dim a ha v hv := by
    have h₁ : (a : Arr) ∈ e.arrs := List.mem_toFinset.1 ha
    have h₂ : BarCell.dim v ≠ Arr.dim a := hv
    exact ofList_zero fun p hp h =>
      h₂ ((congrArg BarCell.dim h).symm.trans (e.dl_dim a h₁ p hp))
  mk_dual a ha b hb h := by
    have h₁ : (a : Arr) ∈ e.arrs := List.mem_toFinset.1 ha
    have h₂ : (b : Arr) ∈ e.arrs := List.mem_toFinset.1 hb
    have h₃ : Arr.dim b = Arr.dim a := h
    exact (sum_ofList (fun v : BarCell => (BarCell.tab b true v : ℤ)) (Arr.dl e.side a)).trans
      (e.dl_eq a h₁ b h₂ h₃)

theorem mem_part {e : CertCell} {a : Arr} : a ∈ (e.part H hD).S ↔ a ∈ e.arrs :=
  List.mem_toFinset (l := e.arrs)

theorem part_acyclic (e : CertCell) : (e.part H hD).cx.Acyclic := by
  refine (e.part H hD).acyclic e.base ((mem_part H hD).2 e.base_mem) (fun b hb h h' => ?_)
    fun b hb b' hb' h₁ h₂ h₃ h₄ h => ?_
  · rcases e.base_eq b ((mem_part H hD).1 hb) h with k | ⟨c, hc, k₁, k₂⟩
    · exact k
    · exact absurd k₂ (h' c ((mem_part H hD).2 hc) k₁)
  · rcases e.fresh_eq b ((mem_part H hD).1 hb) b' ((mem_part H hD).1 hb') h₁ h₂ h with
      k | ⟨c, hc, k₁, k₂⟩ | ⟨c, hc, k₁, k₂⟩
    · exact k
    · exact absurd k₂ (h₃ c ((mem_part H hD).2 hc) k₁)
    · exact absurd k₂ (h₄ c ((mem_part H hD).2 hc) k₁)

end CertCell

/-- The program `Arr.reachC` finds only composites. -/
theorem reach_of_reachC (S : Part (H.table hD)) {r : ℕ}
    (hr : ∀ n : ℕ, r.testBit n = true → Arr.dec n ∈ S.S) :
    ∀ k n : ℕ, Arr.reachC r k n = true → S.Reach (Arr.dec n)
  | 0, n, h => .mem (hr n h)
  | k + 1, n, h => by
    rw [Arr.reachC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .mem (hr n h)
    · obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true, force_eq, force_eq] at h
      obtain ⟨l, b, c, rfl, h₁, h₂⟩ := Arr.of_splitC ht
      have h₃ : S.Reach (Arr.dec b.code) := reach_of_reachC S hr k b.code h.1
      have h₄ : S.Reach (Arr.dec c.code) := reach_of_reachC S hr k c.code h.2
      rw [Arr.dec_code] at h₃ h₄
      have h₅ : (H.table hD).Comp l b c (Arr.dec n) := ⟨h₁, h₂⟩
      exact .comp h₅ h₃ h₄

/-- **The table of the 188 cells.** -/
noncomputable def certTable : PartTable (H.table hD) where
  Q := CertCell
  deg := CertCell.deg
  bd e := ind e.bdl
  ζ := ind CertCell.tops
  bd_deg e f h := e.bdl_deg f (mem_of_ind h)
  ζ_deg e h := CertCell.tops_deg e (mem_of_ind h)
  bd_bd e g := (sum_ind e.bdl_nodup fun f => ind f.bdl g).trans (e.bdl_bdl g)
  ends e h := (sum_ind_one e.bdl_nodup).trans (e.bdl_ends h)
  closed f := (sum_ind CertCell.tops_nodup fun e => ind e.bdl f).trans (CertCell.tops_closed f)
  part e := e.part H hD
  acyclic e := e.part_acyclic H hD
  low := Arr.dim_le
  reach e f h a ha := by
    have h₁ := e.reach f (mem_of_ind h) a ((CertCell.mem_part H hD).1 ha)
    have h₂ := reach_of_reachC H hD (e.part H hD)
      (fun _ h' => (CertCell.mem_part H hD).2 (CertCell.mem_of_bits h')) 2 _ h₁
    exact (congrArg (e.part H hD).Reach (Arr.dec_code a)).mp h₂

end Table

/-! ## The value -/

/-- The values of the two classes on the arrows of dimension 3. -/
def Arr.z₁ (a : Arr) : ZMod 2 :=
  if a.dim = 3 then (a.value ((1, 0) : ZMod 2 × ZMod 2) (0, 1)).1 else 0
def Arr.z₂ (a : Arr) : ZMod 2 :=
  if a.dim = 3 then (a.value ((1, 0) : ZMod 2 × ZMod 2) (0, 1)).2 else 0

namespace CertCell

/-- In degree 3 the chain `w` begins with the value of the first class on `m`. -/
theorem wl_zero : ∀ e : CertCell, e.deg = 3 →
    (e.wl.map fun _ => (1 : ZMod 2)).sum = (e.ml.map Arr.z₁).sum := by decide +kernel

/-- **The value is 1**: only the cell `fine a a` contributes, with the arrow `b2`. -/
theorem value_one : (tops.map fun e => (e.wl.map Arr.z₂).sum).sum = 1 := by decide +kernel

end CertCell

/-- **The certificate.** Over every strict cup product there is a finite diagram of pastings with a
cycle on which the cup product of the two classes is 1. -/
theorem cellCertificate : CellCertificate := by
  refine cellCertificate_of_parts fun S => ?_
  obtain ⟨D, H, hD, hv⟩ := exists_bars S.p_triv
  have h₁ (a : Arr) : S.fstVal (H.table hD) a = a.z₁ := by
    change (if a.dim = 3 then (EM.val (S.p.toFun (D.val S.E.str a))).1 else 0) = _
    by_cases h : a.dim = 3
    · rw [ite_eq_left h, hv a h.le, Arr.z₁, ite_eq_left h]
    · rw [ite_eq_right h, Arr.z₁, ite_eq_right h]
  have h₂ (a : Arr) : S.sndVal (H.table hD) a = a.z₂ := by
    change (if a.dim = 3 then (EM.val (S.p.toFun (D.val S.E.str a))).2 else 0) = _
    by_cases h : a.dim = 3
    · rw [ite_eq_left h, hv a h.le, Arr.z₂, ite_eq_left h]
    · rw [ite_eq_right h, Arr.z₂, ite_eq_right h]
  have sum_bd (c : CertCell → List Arr) (hc : ∀ e, (c e).Nodup) (e : CertCell) (v : BarCell) :
      ∑ f, ind e.bdl f * ∑ a, ind (c f) a * Arr.mu a v =
        (e.bdl.map fun f => ((c f).map fun a => Arr.mu a v).sum).sum := by
    rw [← sum_ind e.bdl_nodup]
    exact Finset.sum_congr rfl fun f _ => congrArg (ind e.bdl f * ·) (sum_ind (hc f) _)
  have k₁ (e : CertCell) (h : e.deg = 3) :
      ∑ a : Arr, ind e.wl a = ∑ a : Arr, ind e.ml a * S.fstVal (H.table hD) a := by
    refine (sum_ind_one (CertCell.wl_nodup e)).trans ((CertCell.wl_zero e h).trans ?_)
    refine (sum_ind (CertCell.ml_nodup e) Arr.z₁).symm.trans ?_
    exact Finset.sum_congr rfl fun a _ => congrArg (ind e.ml a * ·) (h₁ a).symm
  have k₂ (e : CertCell) (v : BarCell) (h : 1 ≤ e.deg) (h' : e.deg ≤ 3) :
      ∑ a : Arr, ind e.ml a * ((a.face true).mu v + (a.face false).mu v) =
        ∑ f, ind e.bdl f * ∑ a : Arr, ind f.ml a * a.mu v := by
    refine (sum_ind (CertCell.ml_nodup e) fun a : Arr =>
      (a.face true).mu v + (a.face false).mu v).trans ?_
    exact (CertCell.ml_bd e h h' v).trans (sum_bd CertCell.ml CertCell.ml_nodup e v).symm
  have k₃ (e : CertCell) (v : BarCell) (h : 4 ≤ e.deg) (h' : e.deg ≤ 6) :
      ∑ a : Arr, ind e.wl a * ((a.face true).mu v + (a.face false).mu v) =
        ∑ f, ind e.bdl f * ∑ a : Arr, ind f.wl a * a.mu v := by
    refine (sum_ind (CertCell.wl_nodup e) fun a : Arr =>
      (a.face true).mu v + (a.face false).mu v).trans ?_
    exact (CertCell.wl_bd e h h' v).trans (sum_bd CertCell.wl CertCell.wl_nodup e v).symm
  have k₄ : ∑ e, ind CertCell.tops e * ∑ a : Arr, ind e.wl a * S.sndVal (H.table hD) a = 1 := by
    refine Eq.trans ?_ CertCell.value_one
    refine Eq.trans ?_ (sum_ind CertCell.tops_nodup _)
    refine Finset.sum_congr rfl fun e _ => congrArg (ind CertCell.tops e * ·) ?_
    refine Eq.trans ?_ (sum_ind (CertCell.wl_nodup e) Arr.z₂)
    exact Finset.sum_congr rfl fun a _ => congrArg (ind e.wl a * ·) (h₂ a)
  letI fin : Fintype (H.table hD).A := inferInstanceAs (Fintype Arr)
  exact ⟨H.table hD, fin, certTable H hD,
    fun e => (ind (CertCell.ml e) : Arr → ZMod 2),
    fun e => (ind (CertCell.wl e) : Arr → ZMod 2),
    { m_mem := fun (e : CertCell) (a : Arr) h =>
        (CertCell.mem_part H hD).2 (CertCell.ml_mem e a (mem_of_ind h))
      w_mem := fun (e : CertCell) (a : Arr) h =>
        (CertCell.mem_part H hD).2 (CertCell.wl_mem e a (mem_of_ind h))
      m_dim := fun (e : CertCell) (a : Arr) h h' => CertCell.ml_dim e h a (mem_of_ind h')
      w_dim := fun (e : CertCell) (a : Arr) h h' => CertCell.wl_dim e h a (mem_of_ind h')
      m_zero := fun (e : CertCell) h =>
        (sum_ind_one (CertCell.ml_nodup e)).trans (CertCell.ml_zero e h)
      w_zero := k₁
      m_bd := k₂
      w_bd := k₃
      value := k₄ }⟩

end HenryConjecture641.Lib
