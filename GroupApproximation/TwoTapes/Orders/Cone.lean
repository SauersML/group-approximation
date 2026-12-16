import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order

/-!
# Left orders and relatively convex subgroups

A group is left-orderable if it has a total order that is preserved by multiplication from the left.  More generally, let `H` be a
subgroup of `L`.  A total order on the set `L ⧸ H` that `L` preserves is the same as a *cone*: the set `C` of all `a` with
`H < a H`.  `IsCone H C` lists the properties of this set, and `RelConvex H` says that there is one (then `H` is called
left relatively convex).  For `H = ⊥` this is left-orderability (`leftOrderable_iff`).

* `RelConvex.comap`: preimages; so the kernel of a homomorphism to a left-orderable group is relatively convex;
* `RelConvex.map`: towers of subgroups;
* `LeftOrderable.of_injective`, `LeftOrderable.of_ker`, `LeftOrderable.pi`: subgroups, extensions and products.
-/

namespace GroupApproximation.TwoTapes.Orders

/-- The group has a total order that is preserved by multiplication from the left. -/
def LeftOrderable (L : Type*) [Group L] : Prop :=
  ∃ _ : LinearOrder L, ∀ a b c : L, b ≤ c → a * b ≤ a * c

variable {L M : Type*} [Group L] [Group M]

/-- The positive elements of an order on the cosets of `H`. -/
structure IsCone (H : Subgroup L) (C : Set L) : Prop where
  mul : ∀ {a b : L}, a ∈ C → b ∈ C → a * b ∈ C
  left : ∀ {h a : L}, h ∈ H → a ∈ C → h * a ∈ C
  right : ∀ {a h : L}, a ∈ C → h ∈ H → a * h ∈ C
  not_mem : ∀ {a : L}, a ∈ C → a ∉ H
  total : ∀ a : L, a ∉ H → a ∈ C ∨ a⁻¹ ∈ C

theorem IsCone.inv_not_mem {H : Subgroup L} {C : Set L} (h : IsCone H C) {a : L} (ha : a ∈ C) : a⁻¹ ∉ C := fun h1 =>
  h.not_mem (h.mul ha h1) (by rw [mul_inv_cancel]; exact H.one_mem)

/-- `H` is left relatively convex: there is a total order on the cosets of `H` that `L` preserves. -/
def RelConvex (H : Subgroup L) : Prop := ∃ C : Set L, IsCone H C

theorem leftOrderable_iff : LeftOrderable L ↔ RelConvex (⊥ : Subgroup L) := by
  classical
  constructor
  · rintro ⟨_, h⟩
    have hmul : ∀ {a b : L}, 1 < a → 1 < b → 1 < a * b := fun {a b} ha hb =>
      lt_of_lt_of_le ha (by have := h a 1 b hb.le; rwa [mul_one] at this)
    refine ⟨{a | 1 < a}, ⟨hmul, ?_, ?_, ?_, ?_⟩⟩
    · intro x a hx ha
      rw [Subgroup.mem_bot.1 hx, one_mul]; exact ha
    · intro a x ha hx
      rw [Subgroup.mem_bot.1 hx, mul_one]; exact ha
    · intro a ha hb
      exact absurd (Subgroup.mem_bot.1 hb) (ne_of_gt ha)
    · intro a ha
      have ha1 : a ≠ 1 := fun e => ha (Subgroup.mem_bot.2 e)
      rcases lt_or_gt_of_ne ha1 with h1 | h1
      · right
        have h2 := h a⁻¹ a 1 h1.le
        rw [inv_mul_cancel, mul_one] at h2
        exact lt_of_le_of_ne h2 fun e => ha1 (inv_eq_one.1 e.symm)
      · exact Or.inl h1
  · rintro ⟨C, h⟩
    have hbot : ∀ {a : L}, a ∉ (⊥ : Subgroup L) ↔ a ≠ 1 := fun {a} => not_congr Subgroup.mem_bot
    refine ⟨{
      le := fun a b => a = b ∨ a⁻¹ * b ∈ C
      le_refl := fun a => Or.inl rfl
      le_trans := ?_
      le_antisymm := ?_
      le_total := ?_
      toDecidableLE := Classical.decRel _ }, ?_⟩
    · rintro a b c (rfl | h1) (rfl | h2)
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · right
        have h3 := h.mul h1 h2
        rwa [mul_assoc, mul_inv_cancel_left] at h3
    · rintro a b (h1 | h1) (h2 | h2)
      · exact h1
      · exact h1
      · exact h2.symm
      · refine absurd h2 ?_
        have h3 := h.inv_not_mem h1
        rwa [mul_inv_rev, inv_inv] at h3
    · intro a b
      by_cases e : a = b
      · exact Or.inl (Or.inl e)
      · rcases h.total (a⁻¹ * b) (hbot.2 fun h1 => e (inv_mul_eq_one.1 h1)) with h1 | h1
        · exact Or.inl (Or.inr h1)
        · right; right
          rwa [mul_inv_rev, inv_inv] at h1
    · rintro a b c (rfl | h1)
      · exact Or.inl rfl
      · right
        rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-! ### Preimages and towers -/

theorem RelConvex.comap {H : Subgroup L} (h : RelConvex H) (f : M →* L) : RelConvex (H.comap f) := by
  obtain ⟨C, h⟩ := h
  refine ⟨f ⁻¹' C, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb
    show f (a * b) ∈ C
    rw [map_mul]; exact h.mul ha hb
  · intro x a hx ha
    show f (x * a) ∈ C
    rw [map_mul]; exact h.left hx ha
  · intro a x ha hx
    show f (a * x) ∈ C
    rw [map_mul]; exact h.right ha hx
  · intro a ha hb
    exact h.not_mem ha hb
  · intro a ha
    rcases h.total (f a) ha with h1 | h1
    · exact Or.inl h1
    · right
      show f a⁻¹ ∈ C
      rw [map_inv]; exact h1

/-- Towers: `M` is a subgroup of `L`, by an injective homomorphism, and `H` is a subgroup of `M`. -/
theorem RelConvex.map {H : Subgroup M} (h : RelConvex H) {f : M →* L} (hf : Function.Injective f)
    (hr : RelConvex f.range) : RelConvex (H.map f) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, k⟩ := hr
  have hHr : ∀ {x : L}, x ∈ H.map f → x ∈ f.range := fun {x} hx => by
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨y, rfl⟩
  have hCr : ∀ {x : L}, x ∈ f '' C → x ∈ f.range := fun {x} hx => by
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨y, rfl⟩
  refine ⟨D ∪ f '' C, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (k.mul ha hb)
    · exact Or.inl (k.right ha (hCr hb))
    · exact Or.inl (k.left (hCr ha) hb)
    · obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact Or.inr ⟨x * y, h.mul hx hy, map_mul f x y⟩
  · rintro x a hx (ha | ha)
    · exact Or.inl (k.left (hHr hx) ha)
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, rfl⟩ := ha
      exact Or.inr ⟨y * z, h.left hy hz, map_mul f y z⟩
  · rintro a x (ha | ha) hx
    · exact Or.inl (k.right ha (hHr hx))
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, rfl⟩ := ha
      exact Or.inr ⟨z * y, h.right hz hy, map_mul f z y⟩
  · rintro a (ha | ha) hx
    · exact k.not_mem ha (hHr hx)
    · obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨z, hz, e⟩ := hx
      rw [hf e] at hz
      exact h.not_mem hy hz
  · intro a ha
    by_cases h1 : a ∈ f.range
    · obtain ⟨y, rfl⟩ := h1
      rcases h.total y fun hy => ha ⟨y, hy, rfl⟩ with h2 | h2
      · exact Or.inl (Or.inr ⟨y, h2, rfl⟩)
      · exact Or.inr (Or.inr ⟨y⁻¹, h2, map_inv f y⟩)
    · rcases k.total a h1 with h2 | h2
      · exact Or.inl (Or.inl h2)
      · exact Or.inr (Or.inl h2)

/-- The whole group is relatively convex. -/
theorem relConvex_top : RelConvex (⊤ : Subgroup L) :=
  ⟨∅, ⟨fun h => h.elim, fun _ h => h.elim, fun h => h.elim, fun h => h.elim,
    fun a ha => (ha (Subgroup.mem_top a)).elim⟩⟩

theorem relConvex_ker (h : LeftOrderable L) (f : M →* L) : RelConvex f.ker := by
  have h1 := (leftOrderable_iff.1 h).comap f
  rwa [MonoidHom.comap_bot] at h1

/-- Subgroups of left-orderable groups are left-orderable. -/
theorem LeftOrderable.of_injective (h : LeftOrderable L) {f : M →* L} (hf : Function.Injective f) : LeftOrderable M := by
  rw [leftOrderable_iff]
  have h1 := relConvex_ker h f
  rwa [(MonoidHom.ker_eq_bot_iff f).2 hf] at h1

/-- If `M` is a relatively convex subgroup of `L` and left-orderable, then `L` is left-orderable. -/
theorem LeftOrderable.of_range (h : LeftOrderable M) {f : M →* L} (hf : Function.Injective f)
    (hr : RelConvex f.range) : LeftOrderable L := by
  rw [leftOrderable_iff]
  have h1 := (leftOrderable_iff.1 h).map hf hr
  rwa [Subgroup.map_bot] at h1

/-- Extensions of left-orderable groups by left-orderable groups are left-orderable. -/
theorem LeftOrderable.of_ker {f : M →* L} (h : LeftOrderable L) (hk : LeftOrderable f.ker) : LeftOrderable M := by
  refine hk.of_range (f := f.ker.subtype) Subtype.val_injective ?_
  rw [Subgroup.range_subtype]
  exact relConvex_ker h f

/-- Products of left-orderable groups are left-orderable: look at the first coordinate that is not `1`, in a well-order. -/
theorem LeftOrderable.pi {I : Type*} (h : LeftOrderable L) : LeftOrderable (I → L) := by
  rw [leftOrderable_iff] at h ⊢
  obtain ⟨C, h⟩ := h
  have h1C : (1 : L) ∉ C := fun h1 => h.not_mem h1 (Subgroup.one_mem _)
  obtain ⟨r, hr⟩ := exists_wellFoundedLT I
  refine ⟨{a | ∃ i, a i ∈ C ∧ ∀ j < i, a j = 1}, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro a b ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
    rcases lt_trichotomy i j with h1 | rfl | h1
    · refine ⟨i, ?_, fun l hl => ?_⟩
      · rw [Pi.mul_apply, hj' i h1, mul_one]; exact hi
      · rw [Pi.mul_apply, hi' l hl, hj' l (hl.trans h1), mul_one]
    · refine ⟨i, h.mul hi hj, fun l hl => ?_⟩
      rw [Pi.mul_apply, hi' l hl, hj' l hl, mul_one]
    · refine ⟨j, ?_, fun l hl => ?_⟩
      · rw [Pi.mul_apply, hi' j h1, one_mul]; exact hj
      · rw [Pi.mul_apply, hj' l hl, hi' l (hl.trans h1), mul_one]
  · intro x a hx ha
    rw [Subgroup.mem_bot.1 hx, one_mul]; exact ha
  · intro a x ha hx
    rw [Subgroup.mem_bot.1 hx, mul_one]; exact ha
  · rintro a ⟨i, hi, _⟩ ha
    rw [Subgroup.mem_bot.1 ha] at hi
    exact h1C hi
  · intro a ha
    have h1 : ∃ i, a i ≠ 1 := by
      by_contra hno
      exact ha (Subgroup.mem_bot.2 (funext fun i => not_not.1 fun hi => hno ⟨i, hi⟩))
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I)) {i | a i ≠ 1} h1
    have h2 : ∀ j < i, a j = 1 := fun j hj => not_not.1 fun hj' => hmin j hj' hj
    rcases h.total (a i) fun hb => hi (Subgroup.mem_bot.1 hb) with h3 | h3
    · exact Or.inl ⟨i, h3, h2⟩
    · exact Or.inr ⟨i, h3, fun j hj => by rw [Pi.inv_apply, h2 j hj, inv_one]⟩

end GroupApproximation.TwoTapes.Orders
