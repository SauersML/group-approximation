/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.BarNumbers

/-!
# The finite checks on the 188 pastings

For every cell of `BarCells`: the arrows of its pasting are closed under source and target, each of
them has a functional that is zero on the others, at most one point and no two fresh arrows with the
same target prevent the pasting from being without holes, and the arrows of the cells in the
boundary are composites. At the end stand the boundaries of the two chains `ml` and `wl`. How the
checks are kept small is written in `BarNumbers`.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

/-! ## The arrows of a pasting -/

/-- The dimensions that occur. -/
def dims : List ℕ := [0, 1, 2, 3, 4]

namespace CertCell

/-- The numbers of the arrows of dimension `d`: the arrows `gens` with all their ends. -/
def codes (e : CertCell) (d : ℕ) : List ℕ :=
  nodupC (e.gens.flatMap fun a => force a.code (Arr.hullC d))

/-- **The arrows of the pasting.** -/
def arrs (e : CertCell) : List Arr := (dims.flatMap e.codes).map Arr.dec

/-- The arrows of the pasting as one number. -/
def bits (e : CertCell) : ℕ := mask (dims.flatMap e.codes)

/-- The number of the lowest point. -/
def low (e : CertCell) : ℕ :=
  cond (e.bits.testBit 0) 0 (cond (e.bits.testBit 1) 1 2)

/-- The lowest point. -/
def base (e : CertCell) : Arr := Arr.dec e.low

/-- `p` holds for all arrows of the pasting; it gets the dimension and the number. -/
def allA (e : CertCell) (p : ℕ → ℕ → Bool) : Bool := dims.all fun d => allB (e.codes d) (p d)

/-- `p` holds for all pairs of arrows of the same dimension. -/
def allP (e : CertCell) (p : ℕ → ℕ → ℕ → Bool) : Bool :=
  dims.all fun d => allB (e.codes d) fun n => allB (e.codes d) (p d n)

theorem codes_ok : ∀ e : CertCell,
    e.allA (fun d n => decide ((Arr.dec n).dim = d ∧ (Arr.dec n).code = n)) = true := by
  decide +kernel

theorem of_codes {e : CertCell} {d n : ℕ} (hd : d ∈ dims) (hn : n ∈ e.codes d) :
    ((Arr.dec n).dim = d ∧ (Arr.dec n).code = n) ∧ Arr.dec n ∈ e.arrs := by
  have h₁ := List.all_eq_true.1 (codes_ok e) d hd
  have h₂ := of_allB h₁ hn
  exact ⟨of_decide_eq_true h₂, List.mem_map.2 ⟨n, List.mem_flatMap.2 ⟨d, hd, hn⟩, rfl⟩⟩

theorem code_mem {e : CertCell} {a : Arr} (h : a ∈ e.arrs) :
    a.dim ∈ dims ∧ a.code ∈ e.codes a.dim := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
  obtain ⟨d, hd, hn⟩ := List.mem_flatMap.1 hn
  obtain ⟨⟨h₁, h₂⟩, _⟩ := of_codes hd hn
  rw [h₁, h₂]
  exact ⟨hd, hn⟩

theorem of_allA {e : CertCell} {p : ℕ → ℕ → Bool} (h : e.allA p = true) {a : Arr}
    (ha : a ∈ e.arrs) : p a.dim a.code = true := by
  have h₁ : allB (e.codes a.dim) (p a.dim) = true := List.all_eq_true.1 h a.dim (code_mem ha).1
  exact of_allB h₁ (code_mem ha).2

theorem of_allP {e : CertCell} {p : ℕ → ℕ → ℕ → Bool} (h : e.allP p = true) {a b : Arr}
    (ha : a ∈ e.arrs) (hb : b ∈ e.arrs) (hd : b.dim = a.dim) :
    p a.dim a.code b.code = true := by
  have h₁ : allB (e.codes a.dim) (fun n => allB (e.codes a.dim) (p a.dim n)) = true :=
    List.all_eq_true.1 h a.dim (code_mem ha).1
  have h₂ : allB (e.codes a.dim) (p a.dim a.code) = true := of_allB h₁ (code_mem ha).2
  have h₃ : b.code ∈ e.codes a.dim := by
    rw [← hd]
    exact (code_mem hb).2
  exact of_allB h₂ h₃

theorem mem_of_bits {e : CertCell} {n : ℕ} (h : e.bits.testBit n = true) : Arr.dec n ∈ e.arrs :=
  List.mem_map.2 ⟨n, testBit_mask.1 h, rfl⟩

theorem mem_of_bits' {e : CertCell} {a : Arr} (h : e.bits.testBit a.code = true) : a ∈ e.arrs := by
  have h' := mem_of_bits h
  rw [Arr.dec_code] at h'
  exact h'

/-! ### Faces -/

theorem face_ok : ∀ e : CertCell, e.allA (fun d n => Nat.beq d 0 ||
    (e.bits.testBit (Arr.faceC false n) && e.bits.testBit (Arr.faceC true n))) = true := by
  decide +kernel

theorem face_mem (e : CertCell) (a : Arr) (ha : a ∈ e.arrs) (h : 0 < a.dim) (s : Bool) :
    a.face s ∈ e.arrs := by
  have h₁ := of_allA (face_ok e) ha
  rw [Bool.or_eq_true, Bool.and_eq_true, Arr.faceC_code, Arr.faceC_code] at h₁
  rcases h₁ with h₁ | h₁
  · exact absurd (Nat.eq_of_beq_eq_true h₁) (Nat.ne_of_gt h)
  · cases s
    · exact mem_of_bits' h₁.1
    · exact mem_of_bits' h₁.2

/-! ### Functionals -/

theorem dl_dim_ok : ∀ e : CertCell, forceB e.side (fun s => e.allA (Arr.dlDim s)) = true := by
  decide +kernel

theorem dl_dim (e : CertCell) (a : Arr) (ha : a ∈ e.arrs) (p : BarCell × ℤ)
    (hp : p ∈ a.dl e.side) : p.1.dim = a.dim := by
  have h := dl_dim_ok e
  rw [forceB_eq] at h
  have h₁ := of_allA h ha
  rw [Arr.dlDim, Arr.dec_code] at h₁
  have h₂ := List.all_eq_true.1 h₁ p hp
  exact Nat.eq_of_beq_eq_true h₂

theorem dl_ok : ∀ e : CertCell,
    forceB e.side (fun s => e.allP fun _ => Arr.pairC s) = true := by decide +kernel

theorem dl_eq (e : CertCell) (a : Arr) (ha : a ∈ e.arrs) (b : Arr) (hb : b ∈ e.arrs)
    (h : b.dim = a.dim) :
    ((a.dl e.side).map fun p => (BarCell.tab b true p.1 : ℤ) * p.2).sum =
      if b = a then 1 else 0 := by
  have h₁ := dl_ok e
  rw [forceB_eq] at h₁
  have h₂ := of_allP h₁ ha hb h
  rw [Arr.pairC, decide_eq_true_eq, Arr.dec_code, Arr.dec_code] at h₂
  refine Eq.trans h₂ ?_
  by_cases h' : b = a
  · rw [ite_eq_left h', ite_eq_left (congrArg Arr.code h')]
  · rw [ite_eq_right h', ite_eq_right fun k => h' (Arr.eq_of_code k)]

/-! ### Targets -/

/-- Is the arrow `n` of dimension `d` the target of another arrow? -/
def isTgt (e : CertCell) (d n : ℕ) : Bool :=
  decide (d + 1 ∈ dims) && anyB (e.codes (d + 1)) fun c => Nat.beq (Arr.faceC true c) n

theorem of_isTgt {e : CertCell} {a : Arr} (h : e.isTgt a.dim a.code = true) :
    ∃ c ∈ e.arrs, 0 < c.dim ∧ c.face true = a := by
  rw [isTgt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, h'⟩ := of_anyB h.2
  obtain ⟨⟨h₁, _⟩, h₂⟩ := of_codes h.1 hc
  refine ⟨Arr.dec c, h₂, ?_, Arr.eq_of_code (Nat.eq_of_beq_eq_true h')⟩
  rw [h₁]
  exact Nat.succ_pos _

theorem low_ok : ∀ e : CertCell, e.bits.testBit e.low = true := by decide +kernel

theorem base_mem (e : CertCell) : e.base ∈ e.arrs := mem_of_bits (low_ok e)

theorem base_ok : ∀ e : CertCell,
    allB (e.codes 0) (fun n => Nat.beq n e.low || e.isTgt 0 n) = true := by decide +kernel

theorem base_eq (e : CertCell) (b : Arr) (hb : b ∈ e.arrs) (h : b.dim = 0) :
    b = e.base ∨ ∃ c ∈ e.arrs, 0 < c.dim ∧ c.face true = b := by
  have h₁ := (code_mem hb).2
  rw [h] at h₁
  have h₂ := of_allB (base_ok e) h₁
  rw [Bool.or_eq_true] at h₂
  rcases h₂ with k | k
  · refine Or.inl ?_
    rw [base, ← Nat.eq_of_beq_eq_true k, Arr.dec_code]
  · refine Or.inr (of_isTgt ?_)
    rw [h]
    exact k

/-- Two arrows with the same target are equal, or one of them is itself a target. -/
def freshC (e : CertCell) (d a b : ℕ) : Bool :=
  decide (Arr.faceC true a = Arr.faceC true b →
    a = b ∨ e.isTgt d a = true ∨ e.isTgt d b = true)

theorem fresh_ok : ∀ e : CertCell, e.allP e.freshC = true := by decide +kernel

theorem fresh_eq (e : CertCell) (b : Arr) (hb : b ∈ e.arrs) (b' : Arr) (hb' : b' ∈ e.arrs)
    (h : 0 < b.dim) (h' : 0 < b'.dim) (k : b.face true = b'.face true) :
    b = b' ∨ (∃ c ∈ e.arrs, 0 < c.dim ∧ c.face true = b) ∨
      ∃ c ∈ e.arrs, 0 < c.dim ∧ c.face true = b' := by
  have hd : b'.dim = b.dim := by
    have h₁ := Arr.face_dim true b h
    have h₂ := Arr.face_dim true b' h'
    rw [k] at h₁
    omega
  have h₁ := of_allP (fresh_ok e) hb hb' hd
  rw [freshC, decide_eq_true_eq] at h₁
  have h₂ : Arr.faceC true b.code = Arr.faceC true b'.code := by
    rw [Arr.faceC_code, Arr.faceC_code, k]
  rcases h₁ h₂ with h₃ | h₃ | h₃
  · exact Or.inl (Arr.eq_of_code h₃)
  · exact Or.inr (Or.inl (of_isTgt h₃))
  · refine Or.inr (Or.inr (of_isTgt ?_))
    rw [hd]
    exact h₃

/-! ### Composites -/

theorem reach_ok : ∀ e : CertCell,
    (e.bdl.all fun f => f.allA fun _ n => Arr.reachC e.bits 2 n) = true := by decide +kernel

/-- The arrows of a cell of the boundary are composed of arrows of the cell. -/
theorem reach (e f : CertCell) (hf : f ∈ e.bdl) (a : Arr) (ha : a ∈ f.arrs) :
    Arr.reachC e.bits 2 a.code = true := by
  have h := List.all_eq_true.1 (reach_ok e) f hf
  have h₁ := of_allA h ha
  exact h₁

/-! ## The chains -/

theorem ml_nodup : ∀ e : CertCell, e.ml.Nodup := by decide +kernel

theorem wl_nodup : ∀ e : CertCell, e.wl.Nodup := by decide +kernel

theorem ml_ok : ∀ e : CertCell, (e.ml.all fun a => e.bits.testBit a.code) = true := by
  decide +kernel

theorem wl_ok : ∀ e : CertCell, (e.wl.all fun a => e.bits.testBit a.code) = true := by
  decide +kernel

theorem ml_mem (e : CertCell) (a : Arr) (h : a ∈ e.ml) : a ∈ e.arrs := by
  have h' := List.all_eq_true.1 (ml_ok e) a h
  exact mem_of_bits' h'

theorem wl_mem (e : CertCell) (a : Arr) (h : a ∈ e.wl) : a ∈ e.arrs := by
  have h' := List.all_eq_true.1 (wl_ok e) a h
  exact mem_of_bits' h'

theorem ml_dim : ∀ e : CertCell, e.deg ≤ 3 → ∀ a ∈ e.ml, a.dim = e.deg := by decide +kernel

theorem wl_dim : ∀ e : CertCell, 3 ≤ e.deg → ∀ a ∈ e.wl, a.dim + 3 = e.deg := by decide +kernel

theorem ml_zero : ∀ e : CertCell, e.deg = 0 → (e.ml.map fun _ => (1 : ZMod 2)).sum = 1 := by
  decide +kernel

theorem ml_xor : ∀ e : CertCell, 1 ≤ e.deg → e.deg ≤ 3 →
    Arr.bdC e.ml = xorAll (e.bdl.map fun f => Arr.chainC f.ml) := by decide +kernel

theorem wl_xor : ∀ e : CertCell, 4 ≤ e.deg → e.deg ≤ 6 →
    Arr.bdC e.wl = xorAll (e.bdl.map fun f => Arr.chainC f.wl) := by decide +kernel

/-- From sums without carry to sums modulo 2. -/
theorem chain_bd (l : List Arr) (c : CertCell → List Arr) (r : List CertCell)
    (h : Arr.bdC l = xorAll (r.map fun f => Arr.chainC (c f))) (v : BarCell) :
    (l.map fun a => (a.face true).mu v + (a.face false).mu v).sum =
      (r.map fun f => ((c f).map fun a => a.mu v).sum).sum := by
  rw [← Arr.digit_bdC l v, h, digit_xorAll]
  exact congrArg List.sum (List.map_congr_left fun f _ => Arr.digit_chainC (c f) v)

theorem ml_bd (e : CertCell) (h : 1 ≤ e.deg) (h' : e.deg ≤ 3) (v : BarCell) :
    (e.ml.map fun a => (a.face true).mu v + (a.face false).mu v).sum =
      (e.bdl.map fun f => (f.ml.map fun a => a.mu v).sum).sum :=
  chain_bd e.ml ml e.bdl (ml_xor e h h') v

theorem wl_bd (e : CertCell) (h : 4 ≤ e.deg) (h' : e.deg ≤ 6) (v : BarCell) :
    (e.wl.map fun a => (a.face true).mu v + (a.face false).mu v).sum =
      (e.bdl.map fun f => (f.wl.map fun a => a.mu v).sum).sum :=
  chain_bd e.wl wl e.bdl (wl_xor e h h') v

end CertCell

end HenryConjecture641.Lib
