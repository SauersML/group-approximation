/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.SymBlock

/-!
# The defect block of a normal block of a cut
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s : ℤ} {r rm N₀ ρ₀ H L M n : ℕ} {β c : ℝ} {Q₀ : Finset (Site 2)}
  {σ σ' : ℤ → ℤ} {a a' : Cell 2 → Col} {D : Finset (Finset (Cell 2))}

theorem footLinked_add {R : Finset (Cell 2)} (h : FootLinked R) (v : Cell 2) :
    FootLinked (R.image fun x ↦ x + v) := by
  refine LinkedSets.linked_image (f := fun x : Cell 2 ↦ x + v) (fun a b hb ↦ ?_) h
  rw [Groups.mem_cube] at hb ⊢
  refine Groups.gap_le_iff.2 fun i ↦ ?_
  have := Groups.gap_le_iff.1 hb i
  simp only [Pi.add_apply]
  omega

/-- Clear times between the ends only depend on the field between the ends. -/
theorem clear_inner (room : 7 ≤ r) (h : NearPath s σ a) (h' : NearPath s σ' a')
    (st : ∀ t : ℤ, t < 0 ∨ (n : ℤ) ≤ t → texc s a t = 0)
    (st' : ∀ t : ℤ, t < 0 ∨ (n : ℤ) ≤ t → texc s a' t = 0)
    (c1 : Clear r N₀ s a ∅ 0) (c2 : Clear r N₀ s a ∅ n)
    (agree : ∀ x, 0 ≤ tm s x → tm s x ≤ n → a x = a' x) {j : ℤ} (j0 : 0 ≤ j) (jn : j ≤ n)
    (cl : Clear r N₀ s a' D j) : Clear r N₀ s a D j := by
  refine ⟨fun t lo hi ↦ ?_, fun u w big near g ↦ ?_, cl.apart⟩
  · by_cases q : 0 ≤ t ∧ t < n
    · rw [texc_congr (b := a') fun x l u ↦ agree x (by omega) (by omega)]
      exact cl.straight t lo hi
    · exact st t (by omega)
  have self : (Groups.gap u u : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u) := by
    rw [show Groups.gap u u = 0 from Nat.le_zero.1 (Groups.gap_le_iff.2 fun i ↦ by simp),
      Nat.cast_zero]
    positivity
  have w' := abs_le.1 near
  have lo : (r : ℤ) < tm s u := by
    rcases lt_or_ge (tm s u) 0 with q | q
    · have := c1.disc_left big q g
      omega
    · have := c1.disc_right big q self
      omega
  have hi : tm s u < n - r := by
    rcases lt_or_ge (tm s u) n with q | q
    · have := c2.disc_left big q self
      omega
    · have := c2.disc_right big q g
      omega
  have e : Groups.plaqs a u = Groups.plaqs a' u :=
    plaqs_agree h h' fun x x1 x2 ↦ agree x (by omega) (by omega)
  exact cl.quiet u w (e ▸ big) near (e ▸ g)

/-- A normal block, moved to the position `0` and with symmetric tails. -/
theorem exists_symNormal (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
    (hs : s % 2 = 0) {B : Block r N₀ s} (h : B.Normal) (long : 2 ≤ B.n) :
    ∃ d : ℤ, ∃ B' : Block r N₀ s, B'.SymNormal ∧ B'.u = 0 ∧ B'.n = B.n ∧
      B'.v = B.v - B.u ∧ B'.σ = B'.canon ∧ B.u + (d + d) = 0 ∧
      ∀ x, 0 ≤ tm s x → tm s x ≤ B.n → (B.shift d).b x = B'.b x := by
  have even : B.u % 2 = 0 := by
    have := B.at_start.1
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = -(B.u / 2) := ⟨_, rfl⟩
  have u0 : (B.shift d).u = 0 := by
    change B.u + (d + d) = 0
    omega
  have v0 : (B.shift d).v = B.v - B.u := by
    change B.v + (d + d) = _
    omega
  have nS : (B.shift d).n = B.n := rfl
  have normal := Block.shift_normal h d
  obtain ⟨S, hS⟩ : ∃ S, S = B.shift d := ⟨_, rfl⟩
  rw [← hS] at u0 v0 nS normal
  have main : ∃ B' : Block r N₀ s, B'.SymNormal ∧ B'.u = 0 ∧ B'.n = B.n ∧ B'.v = B.v - B.u ∧
      ∀ x, 0 ≤ tm s x → tm s x ≤ B.n → S.b x = B'.b x := by
    rcases S.e_cases with e | e
    · exact ⟨S, Or.inl ⟨e, normal⟩, u0, nS, v0, fun _ _ _ ↦ rfl⟩
    obtain ⟨C, Cn, n', u', v', same⟩ := exists_normal room load big S.mirror
    have back : C.mirror.mirror = C := C.mirror_mirror
    have nm : S.mirror.n = B.n := nS
    have agree : ∀ x, 0 ≤ tm s x → tm s x ≤ B.n → S.b x = C.mirror.b x := by
      intro x l u
      have m : tm s (mirrorCell x) = tm s x := tm_mirrorCell x
      have q := same (mirrorCell x) (by omega) (by omega)
      change S.b x = mir.map C.b x
      rw [mir_apply, q, ← mir_apply]
      change S.b x = mir.map (mir.map S.b) x
      rw [mir_mir]
    have uC : C.mirror.u = 0 := by
      change -C.u = 0
      rw [u']
      change - -S.u = 0
      rw [neg_neg, u0]
    have vC : C.mirror.v = B.v - B.u := by
      change -C.v = _
      rw [v']
      change - -S.v = _
      rw [neg_neg, v0]
    have nC : C.mirror.n = B.n := n'.trans nm
    have at1 : ∀ y : ℤ, AtTime s C.mirror.b 1 y ↔ AtTime s S.b 1 y := by
      intro y
      refine and_congr_right fun _ ↦ forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
      rw [agree x (by omega) (by omega)]
    have eC : C.mirror.e = -1 := by
      rw [← e]
      unfold Block.e
      rw [uC, u0]
      exact if_congr (at1 _) rfl rfl
    refine ⟨C.mirror, Or.inr ⟨eC, ?_⟩, uC, nC, vC, agree⟩
    rw [back]
    exact Cn
  obtain ⟨B', sym, u, len, v, agree⟩ := main
  refine ⟨d, { B' with σ := B'.canon, good := B'.good_canon sym },
    sym.imp (fun ⟨q, n⟩ ↦ ⟨q, ⟨n.left, n.right⟩⟩) (fun ⟨q, n⟩ ↦ ⟨q, ⟨n.left, n.right⟩⟩),
    u, len, v, rfl,
    by omega, ?_⟩
  rw [← hS]
  exact agree

/-- **The defect block of a normal block of a cut.** -/
theorem exists_defect_block (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
    (wide : 2 * rm + 8 ≤ r) (hs : s % 2 = 0) {B : Block r N₀ s} (h : B.Normal)
    (long : 2 ≤ B.n)
    (nc : ∀ j : ℤ, 0 < j → j < B.n → ¬Clear r N₀ s B.b D j)
    (dec : ∀ R ∈ D, FootLinked R ∧ R.Nonempty ∧ R.card ≤ N₀ ∧ R.card ≤ ρ₀ ∧
      1 ≤ nR rm N₀ B.b R ∧ (∀ w ∈ R, (r : ℤ) < tm s w ∧ tm s w < B.n - r) ∧
      0 < B.qR Q₀ H L M rm β c R)
    (eb : ∀ R ∈ D, Envs Q₀ H L M B.b R)
    (envs : ∀ X : Block r N₀ s, X.SymNormal → X.n = B.n → X.exc = B.exc → ∀ d : ℤ, ∀ R ∈ D,
      Envs Q₀ H L M X.b (R.image fun x ↦ x + ![d, d])) :
    ∃ d : ℤ, ∃ B' : Block r N₀ s,
      B'.IsDefect (D.image (image fun x ↦ x + ![d, d])) Q₀ H L M rm ρ₀ β c ∧
      B'.n = B.n ∧ B'.v = B.v - B.u ∧ B'.exc = B.exc ∧ B.u + (d + d) = 0 ∧
      B'.wt (D.image (image fun x ↦ x + ![d, d])) Q₀ H L M rm ρ₀ β c =
        B.wt D Q₀ H L M rm ρ₀ β c ∧
      ∀ x, 0 ≤ tm s x → tm s x ≤ B.n → (B.shift d).b x = B'.b x := by
  obtain ⟨d, B', sym, u0, len, v, path, half, agree⟩ := exists_symNormal room load big hs h long
  have lenS : B'.n = (B.shift d).n := len
  have e2 : Clear r N₀ s B'.b ∅ B.n := by
    rw [← len]
    exact B'.clear_end
  have exc : B'.exc = B.exc := by
    rw [← B.shift_exc d]
    unfold Block.exc
    rw [lenS]
    refine sum_congr rfl fun i hi ↦ texc_congr fun x l u ↦ ?_
    rw [mem_range] at hi
    change i < B.n at hi
    exact (agree x (by omega) (by omega)).symm
  have tmw : ∀ x : Cell 2, tm s (x + ![d, d]) = tm s x := fun x ↦ tm_diag_add x d
  have inside' : ∀ R ∈ D, ∀ w ∈ R.image (fun x ↦ x + ![d, d]),
      (r : ℤ) < tm s w ∧ tm s w < B.n - r := by
    intro R hR w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    rw [tmw]
    exact (dec R hR).2.2.2.2.2.1 y hy
  have card : ∀ R : Finset (Cell 2), (R.image fun x ↦ x + ![d, d]).card = R.card := fun R ↦
    card_image_of_injective _ (add_left_injective _)
  have count : ∀ R ∈ D, nR rm N₀ B'.b (R.image fun x ↦ x + ![d, d]) = nR rm N₀ B.b R := by
    intro R hR
    have one := nR_inner (rm := rm) (R := R.image fun x ↦ x + ![d, d]) (B.shift d).good.near
      B'.good.near (B.shift d).clear_start (B.shift d).clear_end B'.clear_start e2 agree wide
      (inside' R hR)
    exact one.symm.trans (nR_map (tr ![d, d]) rm N₀ B.b R)
  have qr : ∀ R ∈ D, B'.qR Q₀ H L M rm β c (R.image fun x ↦ x + ![d, d]) =
      B.qR Q₀ H L M rm β c R := by
    intro R hR
    have th := thMean_inner (β := β) (R := R.image fun x ↦ x + ![d, d]) (B.shift d).good
      B'.good (B.shift d).clear_start (B.shift d).clear_end B'.clear_start e2 agree
      (envs_shift (dec R hR).2.1 d (eb R hR)) (envs B' sym len exc d R hR) big (by omega)
      (inside' R hR) ((card R).le.trans (dec R hR).2.2.1)
    have th' : thMean Q₀ H L M β B'.b (R.image fun x ↦ x + ![d, d]) =
        thMean Q₀ H L M β B.b R := th.symm.trans (thMean_shift (dec R hR).2.1 d)
    change Real.exp (thMean Q₀ H L M β B'.b (R.image fun x ↦ x + ![d, d]) +
        Real.exp (-(c / 2) * (R.image fun x ↦ x + ![d, d]).card) *
          nR rm N₀ B'.b (R.image fun x ↦ x + ![d, d])) - 1 =
      Real.exp (thMean Q₀ H L M β B.b R + Real.exp (-(c / 2) * R.card) * nR rm N₀ B.b R) - 1
    rw [th', count R hR, card]
  have wt : B'.wt (D.image (image fun x ↦ x + ![d, d])) Q₀ H L M rm ρ₀ β c =
      B.wt D Q₀ H L M rm ρ₀ β c := by
    rw [← B.shift_wt room load d (fun R hR ↦ (dec R hR).2.1)]
    refine ((B.shift d).wt_inner lenS agree room load big wide
      (fun R hR ↦ ?_) (fun R hR ↦ ?_) fun R hR ↦ ?_).symm
    · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.1 hR
      exact ⟨(card R₀).le.trans (dec R₀ hR₀).2.2.1, inside' R₀ hR₀⟩
    · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.1 hR
      exact envs_shift (dec R₀ hR₀).2.1 d (eb R₀ hR₀)
    · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.1 hR
      exact envs B' sym len exc d R₀ hR₀
  refine ⟨d, B', ⟨sym, u0, path, by omega, fun R hR ↦ ?_, fun j j0 jn cl ↦ ?_⟩, len, v, exc,
    half, wt, agree⟩
  · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.1 hR
    obtain ⟨linked, -, -, small, rel, -, pos⟩ := dec R₀ hR₀
    refine ⟨footLinked_add linked _, (card R₀).le.trans small, (count R₀ hR₀).symm ▸ rel,
      fun w hw ↦ ?_, (qr R₀ hR₀).symm ▸ pos⟩
    rw [len]
    exact inside' R₀ hR₀ w hw
  · rw [len] at jn
    have cS : Clear r N₀ s (B.shift d).b (D.image (image fun x ↦ x + ![d, d])) j :=
      clear_inner room (B.shift d).good.near B'.good.near (B.shift d).straight
        (fun t ht ↦ B'.straight t (by rwa [len])) (B.shift d).clear_start
        (B.shift d).clear_end agree j0.le jn.le cl
    have c0 : Clear r N₀ s (B.shift d).b ∅ j :=
      ⟨cS.straight, cS.quiet, fun R hR ↦ absurd hR (notMem_empty R)⟩
    have moved := clear_tr (w := -![d, d]) c0
    have e : (tr (-![d, d])).map (B.shift d).b = B.b := by
      funext x
      change (tr (-![d, d])).map ((tr ![d, d]).map B.b) x = B.b x
      rw [tr_apply, tr_apply, sub_neg_eq_add, add_sub_cancel_right]
    have z : j + ((-![d, d] : Cell 2) 0 - (-![d, d] : Cell 2) 1) = j := by
      simp
    rw [e, z] at moved
    refine nc j j0 jn ⟨moved.straight, moved.quiet, fun R hR w hw ↦ ?_⟩
    have := cS.apart _ (mem_image_of_mem _ hR) (w + ![d, d]) (mem_image_of_mem _ hw)
    rwa [tmw] at this

end ColdIsing.Stepped
