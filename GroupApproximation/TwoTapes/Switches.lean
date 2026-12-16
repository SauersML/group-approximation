import GroupApproximation.TwoTapes.Normal
import GroupApproximation.TwoTapes.Words

/-!
# The finite set of switches used in the main proof

* `Switch` is a finite type, `switchGen : Switch → brinTwoV` its evaluation, and every value is an involution;
* `exists_wordLE_switchGen`: every element of `2V` is a word in the switches;
* `exists_conj_word`: when `k` normally generates a group, every element is a product of conjugates of `k` and
  `k⁻¹`; `exists_conj_word_half_switches` is the case of the commutator of the two switches inside a half.
-/

namespace GroupApproximation
namespace TwoTapes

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

/-- When `k` normally generates a group, every element is a product of conjugates of `k` and `k⁻¹`. -/
theorem exists_conj_word {G : Type*} [Group G] {k : G} (hk : Subgroup.normalClosure {k} = ⊤) (g : G) :
    ∃ l : List (G × Bool), (l.map fun c ↦ c.1 * (if c.2 then k else k⁻¹) * c.1⁻¹).prod = g := by
  have hg : g ∈ Subgroup.closure (Group.conjugatesOfSet {k}) := by
    show g ∈ Subgroup.normalClosure {k}
    rw [hk]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain rfl : a = k := ha
    obtain ⟨c, rfl⟩ := isConj_iff.1 hax
    exact ⟨[(c, true)], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', by rw [List.map_append, List.prod_append]⟩
  | inv x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    refine ⟨(l.map fun c ↦ (c.1, !c.2)).reverse, ?_⟩
    rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun c _ ↦ ?_
    rcases c with ⟨c, _ | _⟩ <;> simp [mul_assoc]

/-- Every element of `2V` is a product of conjugates of the commutator of the two switches inside a half,
and of its inverse. -/
theorem exists_conj_word_half_switches (e : Bool) (g : brinTwoV) :
    ∃ l : List (brinTwoV × Bool), (l.map fun c ↦ c.1 *
      (if c.2 then groupComm (half e switchA) (half e switchB)
        else (groupComm (half e switchA) (half e switchB))⁻¹) *
        c.1⁻¹).prod = g :=
  exists_conj_word (normalClosure_half_switches e) g

end TwoTapes
end GroupApproximation
