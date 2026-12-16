/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Switches.lean` and `GroupApproximation/TwoTapes/HalfWords.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Copy
public import Brin2vKazhdan.Generate

/-!
# The finite set of switches, and cheap copying inside a half

* `Switch` is a finite type, `switchGen : Switch → brinTwoV` its evaluation, and every value is an involution;
* `exists_wordLE_switchGen`: every element of `2V` is a word in the switches;
* `exists_half_deep_wordLE`: with one constant `C` for all switches `s`, both halves `e` and all depths `m`, the
  element running `s` behind all addresses of length `m` inside the half `e` is a product of at most `C * (m + 1)`
  switches of that same half.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

/-- The labels of the switches: the short exchanges along rows and columns. -/
abbrev Switch := {g : brinTwoV // g ∈ stepSwitches}

instance : Finite Switch := stepSwitches_finite.to_subtype

noncomputable instance : Fintype Switch := Fintype.ofFinite Switch

theorem nonempty_switch : Nonempty Switch :=
  ⟨⟨switchA, [false, false], [], [false, true], [], by decide, by decide, by decide, by decide,
    Or.inl rfl, rfl⟩⟩

instance : Nonempty Switch := nonempty_switch

/-- The element of `2V` with a given label. -/
def switchGen (s : Switch) : brinTwoV := s.1

theorem switchGen_mul_self (s : Switch) : switchGen s * switchGen s = 1 := stepSwitches_mul_self s.2

theorem closure_range_switchGen : Subgroup.closure (Set.range switchGen) = ⊤ := by
  have h : Set.range switchGen = stepSwitches := Subtype.range_val
  rw [h]
  exact closure_stepSwitches

/-- **Every element of `2V` is a word in the switches.** -/
theorem exists_wordLE_switchGen (g : brinTwoV) : ∃ n, WordLE switchGen n g :=
  exists_wordLE_of_involutions switchGen_mul_self closure_range_switchGen g

/-- A homomorphism carries words to words of the same length. -/
theorem WordLE.map {ι G H : Type*} [Monoid G] [Monoid H] {gen : ι → G} {n : ℕ} {g : G}
    (h : WordLE gen n g) (φ : G →* H) : WordLE (fun i ↦ φ (gen i)) n (φ g) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw, by
    have h := map_list_prod φ (w.map gen)
    rw [List.map_map] at h
    exact h.symm⟩

/-- **Lemma "cheap" inside a half.**  With one constant `C`, for every switch `s`, each half `e` and every `m`, the
simultaneous copy of `s` behind all addresses of length `m` inside the half `e` is a product of at most
`C * (m + 1)` switches of the half `e`. -/
theorem exists_half_deep_wordLE : ∃ C, ∀ (s : Switch) (e : Bool) (m : ℕ),
    WordLE (fun s' ↦ half e (switchGen s')) (C * (m + 1)) (half e (deep m (switchGen s))) := by
  obtain ⟨C, hC⟩ := exists_deep_wordLE_uniform exists_wordLE_switchGen switchGen
  exact ⟨C, fun s e m ↦ (hC s m).map (half e)⟩

end Brin2vKazhdan
