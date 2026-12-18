/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Strip

/-!
# Fresh places along the border between two families of paths

Two families of paths compete for the cheapest way.  `first z` and `second z` are the least prices
of their paths to the place `z` (a handicap of the second family is part of `second`).  A place has
the first type if `first z < second z`, and the second type otherwise.  Best paths of the first
family stay to the left, so the places of the first type are those up to a *border* (`border_spec`).

*The new picture.*  At each time `m` fresh places with clocks of their own lie to the right of the
border, and what was to the right of them is moved by `m`.  The place `z` of the old picture is the
place `z` of the new one if it has the first type, and `z + m` if it has the second.  `new` are the
least prices in the new picture, where both families go to the same places.  `Picture` contains the
old and the new prices, and `fresh a b lo hi m` says how the rings move them.

* **The law** (`semi_new`).  In the new picture every place has one clock at each moment, an old one
  or a fresh one, and which one it is depends on the past only.  So the new prices have the law of
  prices with clocks at all places from `lo` to `hi + m`.  The old prices have the law that they had
  without fresh clocks (`semi_old`).
* **Nobody loses** (`Good.run_new_le`).  Every best path of the old picture is there in the new one,
  at the same price, since no best path crosses the border.
* **A gain is kept** (`Good.run_saves_first`, `Good.run_saves_second`).  If at some time the place
  `z` has become cheaper by `G`, then so has the end of every best path that goes over `z`.
* **The strip** (`Good.strip`).  As long as no fresh clock rings, the fresh places are a strip of
  silent places in the sense of `KExclusion/Noisy/Strip`.

*Credits.*  The plan, two families with a handicap and fresh randomness between them, is
S. Armstrong's (*Fluctuations and curvature in planar first-passage percolation*,
hexagon:2612.02098, 2026).  Fresh randomness along the border between two pasts, with a handicap, is
also in a text by H.-G. Kwak and Y. Zong (2026), for directed paths.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Noisy

open Growth Growth.Rings

variable {a b G : ℝ} {lo hi β : ℤ} {m : ℕ} {A B C : ℤ → ℝ}

/-! ### The border -/

/-- The last place with `A z < B z`, if these are the places up to somewhere between `lo - 1` and
`hi`.  It is counted, so that it lies there in any case. -/
noncomputable def border (lo hi : ℤ) (A B : ℤ → ℝ) : ℤ :=
  lo - 1 + (((Finset.Icc lo hi).filter fun z ↦ A z < B z).card : ℤ)

theorem border_mem (h : lo ≤ hi + 1) (A B : ℤ → ℝ) :
    lo ≤ border lo hi A B + 1 ∧ border lo hi A B ≤ hi := by
  have h1 : ((Finset.Icc lo hi).filter fun z ↦ A z < B z).card ≤ (Finset.Icc lo hi).card :=
    Finset.card_filter_le _ _
  rw [Int.card_Icc] at h1
  unfold border
  constructor <;> omega

theorem border_spec (h : Monotone fun z ↦ A z - B z) (hl : ∀ z, z < lo → A z < B z)
    (hr : ∀ z, hi < z → B z ≤ A z) (z : ℤ) : A z < B z ↔ z ≤ border lo hi A B := by
  obtain ⟨γ, h1, h2⟩ : ∃ γ, A γ < B γ ∧ ∀ z, A z < B z → z ≤ γ :=
    Int.exists_greatest_of_bdd (P := fun z ↦ A z < B z)
      ⟨hi, fun z hz ↦ not_lt.1 fun h3 ↦ absurd hz (not_lt.2 (hr z h3))⟩
      ⟨lo - 1, hl _ (by omega)⟩
  have h3 : ∀ z, A z < B z ↔ z ≤ γ := fun z ↦ ⟨h2 z, fun h4 ↦ by
    have h5 : A z - B z ≤ A γ - B γ := h h4
    linarith⟩
  have h4 : γ ≤ hi := not_lt.1 fun h5 ↦ absurd h1 (not_lt.2 (hr γ h5))
  have h5 : lo - 1 ≤ γ := h2 _ (hl _ (by omega))
  have h6 : ((Finset.Icc lo hi).filter fun z ↦ A z < B z) = Finset.Icc lo γ := by
    ext y
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, h3]
    omega
  have h7 : border lo hi A B = γ := by
    unfold border
    rw [h6, Int.card_Icc]
    omega
  rw [h7]
  exact h3 z

/-! ### The places of the clocks in the new picture -/

/-- Where the clocks are in the new picture, if the border is at `β`: the old ones up to `β` stay,
the others are moved by `m`, and the fresh ones lie between them. -/
def place (β : ℤ) (m : ℕ) {s : Finset ℤ} : ↥s ⊕ Fin m → ℤ :=
  Sum.elim (fun i ↦ if (i : ℤ) ≤ β then (i : ℤ) else (i : ℤ) + m) fun j ↦ β + 1 + ((j : ℕ) : ℤ)

theorem place_inl (β : ℤ) (m : ℕ) {s : Finset ℤ} (i : ↥s) :
    place β m (Sum.inl i) = if (i : ℤ) ≤ β then (i : ℤ) else (i : ℤ) + m :=
  rfl

theorem place_inr (β : ℤ) (m : ℕ) (s : Finset ℤ) (j : Fin m) :
    place β m (Sum.inr j : ↥s ⊕ Fin m) = β + 1 + ((j : ℕ) : ℤ) :=
  rfl

theorem place_mem (h1 : lo ≤ β + 1) (h2 : β ≤ hi) (k : ↥(Finset.Icc lo hi) ⊕ Fin m) :
    place β m k ∈ Finset.Icc lo (hi + m) := by
  rcases k with i | j
  · have h3 := Finset.mem_Icc.1 i.2
    rw [place_inl, Finset.mem_Icc]
    split_ifs <;> omega
  · have h3 := j.2
    rw [place_inr, Finset.mem_Icc]
    omega

theorem place_injective (β : ℤ) (m : ℕ) (s : Finset ℤ) :
    Function.Injective (place β m : ↥s ⊕ Fin m → ℤ) := by
  intro k k' h
  rcases k with i | j <;> rcases k' with i' | j'
  · rw [place_inl, place_inl] at h
    have h1 : (i : ℤ) = i' := by split_ifs at h <;> omega
    exact congrArg Sum.inl (Subtype.ext h1)
  · rw [place_inl, place_inr] at h
    have h1 := j'.2
    exact absurd h (by split_ifs <;> omega)
  · rw [place_inl, place_inr] at h
    have h1 := j.2
    exact absurd h (by split_ifs <;> omega)
  · rw [place_inr, place_inr] at h
    have h1 : (j : ℕ) = j' := by omega
    exact congrArg Sum.inr (Fin.ext h1)

/-- **The old and the fresh clocks together are the clocks of the new picture.** -/
noncomputable def number (m : ℕ) (h1 : lo ≤ β + 1) (h2 : β ≤ hi) :
    ↥(Finset.Icc lo hi) ⊕ Fin m ≃ ↥(Finset.Icc lo (hi + m)) :=
  Equiv.ofBijective (fun k ↦ ⟨place β m k, place_mem h1 h2 k⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun k k' h ↦ place_injective β m _ (congrArg Subtype.val h), ?_⟩
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, Int.card_Icc,
      Int.card_Icc]
    omega)

/-! ### The two pictures -/

/-- The least prices of the two families in the old picture, and the least prices in the new one. -/
structure Picture where
  /-- the prices of the first family -/
  first : ℤ → ℝ
  /-- the prices of the second family, its handicap included -/
  second : ℤ → ℝ
  /-- the prices in the new picture, for both families together -/
  new : ℤ → ℝ

/-- What a ring does to the old prices: the fresh clocks do nothing. -/
noncomputable def oldMove (a b : ℝ) {s : Finset ℤ} (k : ↥s ⊕ Fin m) (A : ℤ → ℝ) : ℤ → ℝ :=
  Sum.elim (fun i : ↥s ↦ pay a b i A) (fun _ ↦ A) k

/-- The border of a picture. -/
noncomputable def Picture.border (lo hi : ℤ) (x : Picture) : ℤ :=
  Noisy.border lo hi x.first x.second

/-- The rings of the old clocks and of `m` fresh ones, all at rate one. -/
noncomputable def fresh (a b : ℝ) (lo hi : ℤ) (m : ℕ) :
    Rings Picture (↥(Finset.Icc lo hi) ⊕ Fin m) where
  rate _ := 1
  move k x := ⟨oldMove a b k x.first, oldMove a b k x.second,
    pay a b (place (x.border lo hi) m k) x.new⟩

/-- **The law of the new picture.**  The new prices have the law of prices with clocks at all places
from `lo` to `hi + m`. -/
theorem semi_new (a b : ℝ) (h : lo ≤ hi + 1) (m : ℕ) {f : (ℤ → ℝ) → ℝ}
    (hf : (prices a b (Finset.Icc lo (hi + m))).Tame f) (t : ℝ) (x : Picture) :
    (fresh a b lo hi m).semi t (fun y ↦ f y.new) x =
      (prices a b (Finset.Icc lo (hi + m))).semi t f x.new :=
  semi_renumber (R := fresh a b lo hi m) (R' := prices a b (Finset.Icc lo (hi + m)))
    (σ := Picture.new)
    (e := fun x ↦ number m (border_mem h x.first x.second).1 (border_mem h x.first x.second).2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hf t x

/-- **The law of the old picture.**  The fresh clocks do not matter for it. -/
theorem semi_old (a b : ℝ) (lo hi : ℤ) (m : ℕ) {f : (ℤ → ℝ) → ℝ}
    (hf : (prices a b (Finset.Icc lo hi)).Tame f) (t : ℝ) (x : Picture) :
    (fresh a b lo hi m).semi t (fun y ↦ f (y.first ⊓ y.second)) x =
      (prices a b (Finset.Icc lo hi)).semi t f (x.first ⊓ x.second) :=
  semi_of_sum (R := fresh a b lo hi m) (R' := prices a b (Finset.Icc lo hi))
    (σ := fun y ↦ y.first ⊓ y.second) (fun _ ↦ rfl)
    (fun x i ↦ (pay_min a b i x.first x.second).symm) (fun _ _ ↦ rfl) hf t x

/-! ### What the rings keep -/

/-- What is true of a picture at all times: prices are fair, and the places of the first type are
those up to a border between `lo - 1` and `hi`. -/
structure Good (a b : ℝ) (lo hi : ℤ) (x : Picture) : Prop where
  fair₁ : Fair a b x.first
  fair₂ : Fair a b x.second
  fair : Fair a b x.new
  mono : Monotone fun z ↦ x.first z - x.second z
  left : ∀ z, z < lo → x.first z < x.second z
  right : ∀ z, hi < z → x.second z ≤ x.first z

variable {x : Picture}

theorem Good.type (hx : Good a b lo hi x) (z : ℤ) :
    x.first z < x.second z ↔ z ≤ x.border lo hi :=
  border_spec hx.mono hx.left hx.right z

theorem Good.move (hx : Good a b lo hi x) (k : ↥(Finset.Icc lo hi) ⊕ Fin m) :
    Good a b lo hi ((fresh a b lo hi m).move k x) := by
  have h3 : Fair a b ((fresh a b lo hi m).move k x).new := hx.fair.pay _
  rcases k with i | j
  · have hi' := Finset.mem_Icc.1 i.2
    refine ⟨hx.fair₁.pay i, hx.fair₂.pay i, h3, pay_sub_mono hx.mono a b i, ?_, ?_⟩
    · intro z hz
      have h5 : z ≠ i := by omega
      have h4 : pay a b i x.first z < pay a b i x.second z := by
        rw [pay_of_ne a b h5, pay_of_ne a b h5]
        exact hx.left z hz
      exact h4
    · intro z hz
      have h5 : z ≠ i := by omega
      have h4 : pay a b i x.second z ≤ pay a b i x.first z := by
        rw [pay_of_ne a b h5, pay_of_ne a b h5]
        exact hx.right z hz
      exact h4
  · exact ⟨hx.fair₁, hx.fair₂, h3, hx.mono, hx.left, hx.right⟩

/-! ### Savings are kept -/

/-- If a place has the first type after a ring there, then so had the place from where the cheapest
way comes. -/
theorem type_of_lt {i : ℤ} (h : pay a b i A i < pay a b i B i) :
    (paid a b i A = A i + 1 → A i < B i) ∧
      (paid a b i A = A (i - 1) + a → A (i - 1) < B (i - 1)) ∧
        (paid a b i A = A (i + 1) + b → A (i + 1) < B (i + 1)) := by
  rw [pay_same, pay_same] at h
  exact ⟨fun e ↦ by linarith [paid_le_wait a b i B], fun e ↦ by linarith [paid_le_right a b i B],
    fun e ↦ by linarith [paid_le_left a b i B]⟩

theorem type_of_le {i : ℤ} (h : pay a b i B i ≤ pay a b i A i) :
    (paid a b i B = B i + 1 → B i ≤ A i) ∧
      (paid a b i B = B (i - 1) + a → B (i - 1) ≤ A (i - 1)) ∧
        (paid a b i B = B (i + 1) + b → B (i + 1) ≤ A (i + 1)) := by
  rw [pay_same, pay_same] at h
  exact ⟨fun e ↦ by linarith [paid_le_wait a b i A], fun e ↦ by linarith [paid_le_right a b i A],
    fun e ↦ by linarith [paid_le_left a b i A]⟩

/-- One ring at `i`, which is a ring at `j` in the new picture.  `A` are the old prices, and `C`
the prices of those paths that go over a certain point; so `C z ≤ A z` says that a best path to `z`
goes over it.  `T` says which places are looked at before the ring, `T'` after it. -/
theorem saves_pay {N : ℤ → ℝ} {T T' : ℤ → Prop} {i j k : ℤ} (hN : Fair a b N) (hAC : A ≤ C)
    (h : ∀ z, T z → C z ≤ A z → N (z + k) ≤ A z - G)
    (h1 : ∀ z, z ≠ i → T' z → T z ∧ z + k ≠ j)
    (h2 : T' i → (paid a b i A = A i + 1 → T i) ∧ (paid a b i A = A (i - 1) + a → T (i - 1)) ∧
      (paid a b i A = A (i + 1) + b → T (i + 1))) :
    ∀ z, T' z → pay a b i C z ≤ pay a b i A z → pay a b j N (z + k) ≤ pay a b i A z - G := by
  intro z hz hC
  rcases eq_or_ne z i with rfl | hzi
  · rw [pay_same, pay_same] at hC
    rw [pay_same]
    obtain ⟨t0, t1, t2⟩ := h2 hz
    rcases paid_cases a b z C with e | e | e
    · have e1 : paid a b z A = A z + 1 :=
        le_antisymm (paid_le_wait a b z A) (by linarith [hAC z])
      have e2 := h z (t0 e1) (by linarith)
      have e3 := pay_le_wait a b j N (z + k)
      linarith
    · have e1 : paid a b z A = A (z - 1) + a :=
        le_antisymm (paid_le_right a b z A) (by linarith [hAC (z - 1)])
      have e2 := h (z - 1) (t1 e1) (by linarith)
      have e3 := hN.pay_le_right j (z + k)
      have e4 : z + k - 1 = z - 1 + k := by omega
      rw [e4] at e3
      linarith
    · have e1 : paid a b z A = A (z + 1) + b :=
        le_antisymm (paid_le_left a b z A) (by linarith [hAC (z + 1)])
      have e2 := h (z + 1) (t2 e1) (by linarith)
      have e3 := hN.pay_le_left j (z + k)
      have e4 : z + k + 1 = z + 1 + k := by omega
      rw [e4] at e3
      linarith
  · obtain ⟨t1, t2⟩ := h1 z hzi hz
    rw [pay_of_ne a b hzi, pay_of_ne a b hzi] at hC
    rw [pay_of_ne a b t2, pay_of_ne a b hzi]
    exact h z t1 hC

/-- `C` are the prices of those paths of the first family that go over a certain point.  The new
prices save `G` at the end of every best path of the first family that goes over it. -/
def SavesFirst (G : ℝ) (C : ℤ → ℝ) (x : Picture) : Prop :=
  x.first ≤ C ∧ ∀ z, x.first z < x.second z → C z ≤ x.first z → x.new z ≤ x.first z - G

/-- The same for the second family, whose places are moved by `m`. -/
def SavesSecond (m : ℕ) (G : ℝ) (C : ℤ → ℝ) (x : Picture) : Prop :=
  x.second ≤ C ∧ ∀ z, x.second z ≤ x.first z → C z ≤ x.second z → x.new (z + m) ≤ x.second z - G

theorem Good.saves_first (hx : Good a b lo hi x) (h : SavesFirst G C x)
    (k : ↥(Finset.Icc lo hi) ⊕ Fin m) :
    SavesFirst G (oldMove a b k C) ((fresh a b lo hi m).move k x) := by
  rcases k with i | j
  · refine ⟨pay_mono h.1 a b i, ?_⟩
    have h1 := saves_pay (G := G) (i := (i : ℤ))
      (j := place (x.border lo hi) m (Sum.inl i)) (k := (0 : ℤ))
      (T := fun z ↦ x.first z < x.second z)
      (T' := fun z ↦ pay a b i x.first z < pay a b i x.second z) hx.fair h.1
      (fun z h1 h2 ↦ by rw [add_zero]; exact h.2 z h1 h2)
      (fun z hz h0 ↦ by
        have h1 : pay a b i x.first z < pay a b i x.second z := h0
        rw [pay_of_ne a b hz, pay_of_ne a b hz] at h1
        refine ⟨h1, ?_⟩
        have h2 := (hx.type z).1 h1
        rw [place_inl]
        split_ifs <;> omega) type_of_lt
    intro z h2 h3
    have h4 := h1 z h2 h3
    rw [add_zero] at h4
    exact h4
  · refine ⟨h.1, fun z h1 h2 ↦ ?_⟩
    have h3 := (hx.type z).1 h1
    have h4 : pay a b (place (x.border lo hi) m (Sum.inr j : ↥(Finset.Icc lo hi) ⊕ Fin m)) x.new z =
        x.new z := pay_of_ne a b (by rw [place_inr]; omega) _
    exact h4.trans_le (h.2 z h1 h2)

theorem Good.saves_second (hx : Good a b lo hi x) (h : SavesSecond m G C x)
    (k : ↥(Finset.Icc lo hi) ⊕ Fin m) :
    SavesSecond m G (oldMove a b k C) ((fresh a b lo hi m).move k x) := by
  have ht : ∀ z, x.second z ≤ x.first z → x.border lo hi < z := fun z h1 ↦
    not_le.1 fun h2 ↦ absurd ((hx.type z).2 h2) (not_lt.2 h1)
  rcases k with i | j
  · refine ⟨pay_mono h.1 a b i, ?_⟩
    exact saves_pay (G := G) (i := (i : ℤ))
      (j := place (x.border lo hi) m (Sum.inl i)) (k := (m : ℤ))
      (T := fun z ↦ x.second z ≤ x.first z)
      (T' := fun z ↦ pay a b i x.second z ≤ pay a b i x.first z) hx.fair h.1 h.2
      (fun z hz h0 ↦ by
        have h1 : pay a b i x.second z ≤ pay a b i x.first z := h0
        rw [pay_of_ne a b hz, pay_of_ne a b hz] at h1
        refine ⟨h1, ?_⟩
        have h2 := ht z h1
        rw [place_inl]
        split_ifs <;> omega) type_of_le
  · refine ⟨h.1, fun z h1 h2 ↦ ?_⟩
    have h3 := ht z h1
    have h5 := j.2
    have h4 : pay a b (place (x.border lo hi) m (Sum.inr j : ↥(Finset.Icc lo hi) ⊕ Fin m)) x.new
        (z + m) = x.new (z + m) := pay_of_ne a b (by rw [place_inr]; omega) _
    exact h4.trans_le (h.2 z h1 h2)

/-! ### A list of rings -/

/-- What a list of rings does to old prices. -/
noncomputable def oldRun (a b : ℝ) {s : Finset ℤ} (l : List (↥s ⊕ Fin m)) (A : ℤ → ℝ) : ℤ → ℝ :=
  l.foldl (fun A k ↦ oldMove a b k A) A

theorem first_run (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    ∀ x, ((fresh a b lo hi m).run x l).first = oldRun a b l x.first := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons k l ih => exact fun x ↦ ih ((fresh a b lo hi m).move k x)

theorem second_run (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    ∀ x, ((fresh a b lo hi m).run x l).second = oldRun a b l x.second := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons k l ih => exact fun x ↦ ih ((fresh a b lo hi m).move k x)

theorem Good.run (hx : Good a b lo hi x) (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    Good a b lo hi ((fresh a b lo hi m).run x l) := by
  induction l generalizing x with
  | nil => exact hx
  | cons k l ih => exact ih (hx.move k)

theorem Good.run_saves_first (hx : Good a b lo hi x) (l : List (↥(Finset.Icc lo hi) ⊕ Fin m))
    (h : SavesFirst G C x) :
    SavesFirst G (oldRun a b l C) ((fresh a b lo hi m).run x l) := by
  induction l generalizing x C with
  | nil => exact h
  | cons k l ih => exact ih (hx.move k) (hx.saves_first h k)

theorem Good.run_saves_second (hx : Good a b lo hi x) (l : List (↥(Finset.Icc lo hi) ⊕ Fin m))
    (h : SavesSecond m G C x) :
    SavesSecond m G (oldRun a b l C) ((fresh a b lo hi m).run x l) := by
  induction l generalizing x C with
  | nil => exact h
  | cons k l ih => exact ih (hx.move k) (hx.saves_second h k)

/-- Nobody is worse off in the new picture. -/
def NoLoss (m : ℕ) (x : Picture) : Prop :=
  SavesFirst 0 x.first x ∧ SavesSecond m 0 x.second x

theorem NoLoss.first (h : NoLoss m x) {z : ℤ} (hz : x.first z < x.second z) :
    x.new z ≤ x.first z := by
  have h1 := h.1.2 z hz le_rfl
  rwa [sub_zero] at h1

theorem NoLoss.second (h : NoLoss m x) {z : ℤ} (hz : x.second z ≤ x.first z) :
    x.new (z + m) ≤ x.second z := by
  have h1 := h.2.2 z hz le_rfl
  rwa [sub_zero] at h1

/-- **Nobody loses.**  This stays true for all times. -/
theorem Good.run_new_le (hx : Good a b lo hi x) (h : NoLoss m x)
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) : NoLoss m ((fresh a b lo hi m).run x l) := by
  have h1 := hx.run_saves_first l h.1
  have h2 := hx.run_saves_second l h.2
  rw [← first_run] at h1
  rw [← second_run] at h2
  exact ⟨h1, h2⟩

theorem Good.move_new_le (hx : Good a b lo hi x) (h : NoLoss m x)
    (k : ↥(Finset.Icc lo hi) ⊕ Fin m) : NoLoss m ((fresh a b lo hi m).move k x) :=
  hx.run_new_le h [k]

/-! ### The price of the way along the border -/

/-- If the places in question were all at least as dear as `c`, and `c` is fair, this stays so. -/
theorem above_pay {c : ℤ → ℝ} {T T' : ℤ → Prop} {i : ℤ} (hc : Fair a b c)
    (h : ∀ z, T z → c z ≤ A z) (h1 : ∀ z, z ≠ i → T' z → T z)
    (h2 : T' i → (paid a b i A = A i + 1 → T i) ∧ (paid a b i A = A (i - 1) + a → T (i - 1)) ∧
      (paid a b i A = A (i + 1) + b → T (i + 1))) :
    ∀ z, T' z → c z ≤ pay a b i A z := by
  intro z hz
  rcases eq_or_ne z i with rfl | hzi
  · rw [pay_same]
    obtain ⟨t0, t1, t2⟩ := h2 hz
    rcases paid_cases a b z A with e | e | e
    · linarith [h z (t0 e)]
    · linarith [h _ (t1 e), hc.right z]
    · linarith [h _ (t2 e), hc.left z]
  · rw [pay_of_ne a b hzi]
    exact h z (h1 z hzi hz)

theorem fair_right (hab : 0 ≤ a + b) (p : ℝ) (y : ℤ) :
    Fair a b fun z ↦ p + a * ((z : ℝ) - y) := by
  constructor
  · intro z
    have h1 : p + a * ((z : ℝ) - y) ≤ p + a * (((z - 1 : ℤ) : ℝ) - y) + a := by
      push_cast
      linarith
    exact h1
  · intro z
    have h1 : p + a * ((z : ℝ) - y) ≤ p + a * (((z + 1 : ℤ) : ℝ) - y) + b := by
      push_cast
      linarith
    exact h1

theorem fair_left (hab : 0 ≤ a + b) (p : ℝ) (y : ℤ) :
    Fair a b fun z ↦ p + b * ((y : ℝ) - z) := by
  constructor
  · intro z
    have h1 : p + b * ((y : ℝ) - z) ≤ p + b * ((y : ℝ) - ((z - 1 : ℤ) : ℝ)) + a := by
      push_cast
      linarith
    exact h1
  · intro z
    have h1 : p + b * ((y : ℝ) - z) ≤ p + b * ((y : ℝ) - ((z + 1 : ℤ) : ℝ)) + b := by
      push_cast
      linarith
    exact h1

/-! ### The strip -/

/-- The pictures `x 0, ..., x n` follow each other by rings of old clocks. -/
def Silent (a b : ℝ) (lo hi : ℤ) (m n : ℕ) (x : ℕ → Picture) : Prop :=
  ∀ k < n, ∃ i : ↥(Finset.Icc lo hi), x (k + 1) = (fresh a b lo hi m).move (Sum.inl i) (x k)

variable {n : ℕ} {y : ℕ → Picture}

theorem Silent.good (hs : Silent a b lo hi m n y) (h0 : Good a b lo hi (y 0)) :
    ∀ k ≤ n, Good a b lo hi (y k) := by
  intro k
  induction k with
  | zero => exact fun _ ↦ h0
  | succ k ih =>
    intro hk
    obtain ⟨i, hi'⟩ := hs k (by omega)
    rw [hi']
    exact (ih (by omega)).move (Sum.inl i)

theorem Silent.noLoss (hs : Silent a b lo hi m n y) (h0 : Good a b lo hi (y 0))
    (h1 : NoLoss m (y 0)) : ∀ k ≤ n, NoLoss m (y k) := by
  intro k
  induction k with
  | zero => exact fun _ ↦ h1
  | succ k ih =>
    intro hk
    have h2 := hs.good h0 k (by omega)
    obtain ⟨i, hi'⟩ := hs k (by omega)
    rw [hi']
    exact h2.move_new_le (ih (by omega)) (Sum.inl i)

/-- A type changes only at the place that rings. -/
theorem Silent.type_eq (hs : Silent a b lo hi m n y) (h0 : Good a b lo hi (y 0)) {k : ℕ}
    (hk : k < n) : ∃ i : ℤ, ∀ z, z ≠ i →
      (z ≤ (y (k + 1)).border lo hi ↔ z ≤ (y k).border lo hi) := by
  obtain ⟨i, hi'⟩ := hs k hk
  refine ⟨i, fun z hz ↦ ?_⟩
  rw [← (hs.good h0 (k + 1) hk).type z, ← (hs.good h0 k hk.le).type z, hi']
  have h1 : pay a b i (y k).first z < pay a b i (y k).second z ↔
      (y k).first z < (y k).second z := by
    rw [pay_of_ne a b hz, pay_of_ne a b hz]
  exact h1

theorem Silent.above_first (hs : Silent a b lo hi m n y) {c : ℤ → ℝ} (hc : Fair a b c) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ n)
    (h : ∀ z, (y j).first z < (y j).second z → c z ≤ (y j).first z) :
    ∀ z, (y k).first z < (y k).second z → c z ≤ (y k).first z := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k hjk ih =>
    obtain ⟨i, hi'⟩ := hs k (by omega)
    rw [hi']
    exact above_pay (T := fun z ↦ (y k).first z < (y k).second z)
      (T' := fun z ↦ pay a b i (y k).first z < pay a b i (y k).second z) hc (ih (by omega))
      (fun z hz h0 ↦ by
        have h1 : pay a b i (y k).first z < pay a b i (y k).second z := h0
        rw [pay_of_ne a b hz, pay_of_ne a b hz] at h1
        exact h1) type_of_lt

theorem Silent.above_second (hs : Silent a b lo hi m n y) {c : ℤ → ℝ} (hc : Fair a b c) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ n)
    (h : ∀ z, (y j).second z ≤ (y j).first z → c z ≤ (y j).second z) :
    ∀ z, (y k).second z ≤ (y k).first z → c z ≤ (y k).second z := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k hjk ih =>
    obtain ⟨i, hi'⟩ := hs k (by omega)
    rw [hi']
    exact above_pay (T := fun z ↦ (y k).second z ≤ (y k).first z)
      (T' := fun z ↦ pay a b i (y k).second z ≤ pay a b i (y k).first z) hc (ih (by omega))
      (fun z hz h0 ↦ by
        have h1 : pay a b i (y k).second z ≤ pay a b i (y k).first z := h0
        rw [pay_of_ne a b hz, pay_of_ne a b hz] at h1
        exact h1) type_of_le

/-- **As long as no fresh clock rings, the fresh places are a strip of silent places.** -/
theorem Silent.strip (hs : Silent a b lo hi m n y) (hab : 0 ≤ a + b) (h0 : Good a b lo hi (y 0))
    (h1 : NoLoss m (y 0)) :
    Strip a b m n (fun k ↦ (y k).new) (fun k ↦ (y k).border lo hi)
      (fun k ↦ (y k).first ((y k).border lo hi))
      (fun k ↦ (y k).second ((y k).border lo hi + 1)) := by
  have hg := hs.good h0
  have hn := hs.noLoss h0 h1
  -- the two places next to the border have different types
  have t1 : ∀ k ≤ n, (y k).first ((y k).border lo hi) < (y k).second ((y k).border lo hi) :=
    fun k hk ↦ ((hg k hk).type _).2 le_rfl
  have t2 : ∀ k ≤ n,
      (y k).second ((y k).border lo hi + 1) ≤ (y k).first ((y k).border lo hi + 1) :=
    fun k hk ↦ not_lt.1 fun h2 ↦ by
      have h3 := ((hg k hk).type _).1 h2
      omega
  constructor
  · exact fun k hk ↦ (hg k hk).fair
  · intro k hk z h2 h3
    obtain ⟨i, hi'⟩ := hs k hk
    have h4 : pay a b (place ((y k).border lo hi) m (Sum.inl i : ↥(Finset.Icc lo hi) ⊕ Fin m))
        (y k).new z = (y k).new z := by
      refine pay_of_ne a b ?_ _
      rw [place_inl]
      split_ifs <;> omega
    rw [hi']
    exact h4
  · intro k hk
    obtain ⟨i, hi'⟩ := hs.type_eq h0 hk
    by_contra h2
    have h3 : ¬ (y (k + 1)).border lo hi ≤ (y k).border lo hi + 1 := h2
    have h4 := hi' ((y k).border lo hi + 1)
    have h5 := hi' ((y k).border lo hi + 2)
    omega
  · intro k hk
    obtain ⟨i, hi'⟩ := hs.type_eq h0 hk
    by_contra h2
    have h3 : ¬ (y k).border lo hi ≤ (y (k + 1)).border lo hi + 1 := h2
    have h4 := hi' ((y k).border lo hi)
    have h5 := hi' ((y k).border lo hi - 1)
    omega
  · exact fun k hk ↦ (hn k hk).first (t1 k hk)
  · exact fun k hk ↦ (hn k hk).second (t2 k hk)
  · intro j k hjk hk
    refine hs.above_first
      (fair_right hab ((y j).first ((y j).border lo hi)) ((y j).border lo hi)) hjk hk ?_ _ (t1 k hk)
    intro z hz
    have h2 := (hg j (hjk.trans hk)).fair₁.le_right (((hg j (hjk.trans hk)).type z).1 hz)
    have h3 : (y j).first ((y j).border lo hi) + a * ((z : ℝ) - ((y j).border lo hi : ℤ)) ≤
        (y j).first z := by linarith
    exact h3
  · intro j k hjk hk
    have h2 := hs.above_second
      (fair_left hab ((y j).second ((y j).border lo hi + 1)) ((y j).border lo hi + 1)) hjk hk
      (fun z hz ↦ by
        have h3 : (y j).border lo hi + 1 ≤ z := by
          by_contra h4
          exact absurd (((hg j (hjk.trans hk)).type z).2 (by omega)) (not_lt.2 hz)
        have h5 := (hg j (hjk.trans hk)).fair₂.le_left h3
        have h6 : (y j).second ((y j).border lo hi + 1) +
            b * ((((y j).border lo hi + 1 : ℤ) : ℝ) - z) ≤ (y j).second z := by linarith
        exact h6) _ (t2 k hk)
    have h3 : (y j).second ((y j).border lo hi + 1) +
        b * ((((y j).border lo hi + 1 : ℤ) : ℝ) - (((y k).border lo hi + 1 : ℤ) : ℝ)) ≤
          (y k).second ((y k).border lo hi + 1) := h2
    have h4 : (((y j).border lo hi + 1 : ℤ) : ℝ) - (((y k).border lo hi + 1 : ℤ) : ℝ) =
        ((y j).border lo hi : ℝ) - (y k).border lo hi := by
      push_cast
      ring
    rw [h4] at h3
    exact h3
  · intro k hk
    have h2 := (hg k hk).fair₁.succ ((y k).border lo hi)
    exact (t2 k hk).trans h2
  · intro k hk
    have h2 := (hg k hk).fair₂.left ((y k).border lo hi)
    exact (t1 k hk).le.trans h2

end KExclusionFlux.KExclusion.Noisy
