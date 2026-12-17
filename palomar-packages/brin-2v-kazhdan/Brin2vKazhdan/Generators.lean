/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Spread
public import Brin2vKazhdan.Switches

/-!
# Generators of `2V` that live in one half, and one more

The generators are the copies `halfGen s` of all switches inside the half `[false]` of the square, and one extra switch
`extraSwitch`, which exchanges the other half `[true]` with the quarter `[false, false]`.

* `exists_cheapCopies_halfGen`: the elements `halfGen s` have cheap simultaneous copies;
* `closure_generators`: together with the extra switch they generate `2V`.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

/-- The copy of a switch inside the half `[false]`. -/
noncomputable def halfGen (s : Switch) : brinTwoV := half false (switchGen s)

/-- The exchange of the half `[true]` with the quarter `[false, false]`. -/
noncomputable def extraSwitch : brinTwoV := exch [true] [] [false, false] []

theorem halfGen_mul_self (s : Switch) : halfGen s * halfGen s = 1 := by
  have h := map_mul (half false) (switchGen s) (switchGen s)
  rw [switchGen_mul_self, map_one] at h
  exact h.symm

/-- Every element of the half `[false]` is a word in the elements `halfGen s`. -/
theorem exists_wordLE_halfGen (h : brinTwoV) : ∃ n, WordLE halfGen n (half false h) := by
  obtain ⟨n, hn⟩ := exists_wordLE_switchGen h
  exact ⟨n, hn.map (half false)⟩

/-- **The switches of a half have cheap simultaneous copies.** -/
theorem exists_cheapCopies_halfGen : ∃ C, CheapCopies halfGen C := by
  obtain ⟨C, hC⟩ := exists_half_deep_wordLE
  refine ⟨C, fun m ↦ ⟨fun i s ↦ half false (behind (List.ofFn i) (switchGen s)),
    fun i ↦ mag false (List.ofFn i).length * half false (toConst false (List.ofFn i)),
    fun i s ↦ ?_, fun i j hij s t ↦ ?_, fun i s ↦ ?_, fun i s ↦ ?_, fun s ↦ ?_⟩⟩
  · have h1 := map_mul (behind (List.ofFn i)) (switchGen s) (switchGen s)
    rw [switchGen_mul_self, map_one] at h1
    have h2 := map_mul (half false) (behind (List.ofFn i) (switchGen s))
      (behind (List.ofFn i) (switchGen s))
    rw [← h1, map_one] at h2
    exact h2.symm
  · have hlen : (List.ofFn i).length = (List.ofFn j).length := by
      rw [List.length_ofFn, List.length_ofFn]
    exact (behind_commute hlen (fun h ↦ hij (List.ofFn_injective h)) (switchGen s)
      (switchGen t)).map (half false)
  · exact mag_toConst_intertwine false (List.ofFn i) (switchGen s)
  · exact exists_wordLE_halfGen _
  · have h1 := prod_behind_ofFn (Finset.univ : Finset (Fin m → Bool)).toList
      (Finset.nodup_toList _) (fun f ↦ Finset.mem_toList.2 (Finset.mem_univ f)) (switchGen s)
    have h2 := map_list_prod (half false)
      ((Finset.univ : Finset (Fin m → Bool)).toList.map fun f ↦ behind (List.ofFn f) (switchGen s))
    rw [h1, List.map_map] at h2
    have h3 := hC s false m
    rw [h2] at h3
    exact h3

/-! ### Generation -/

/-- A subgroup which contains the letters contains the words. -/
theorem WordLE.mem {ι G : Type*} [Group G] {gen : ι → G} {K : Subgroup G} (hK : ∀ i, gen i ∈ K)
    {n : ℕ} {g : G} (h : WordLE gen n g) : g ∈ K := by
  obtain ⟨w, _, rfl⟩ := h
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact hK i

section Generation

variable {K : Subgroup brinTwoV}

theorem exch_mem_half_half (hK : ∀ h, half false h ∈ K) (p q a b : List Bool) :
    exch (false :: p) q (false :: a) b ∈ K := by
  have e : half false (exch p q a b) = exch (false :: p) q (false :: a) b :=
    inside_exch [false] [] p q a b
  rw [← e]
  exact hK _

theorem exch_mem_other_other (hK : ∀ h, half false h ∈ K) (hg : extraSwitch ∈ K)
    (p q a b : List Bool) : exch (true :: p) q (true :: a) b ∈ K := by
  have h : ReplacesPrefixes extraSwitch.1 [true] [] [false, false] [] :=
    exch_left (disjoint_of_decide [] [] (by decide))
  exact mem_of_conj hg (h.append p q) (h.append a b)
    (exch_mem_half_half hK (false :: p) q (false :: a) b)

theorem exch_mem_mixed_aux (hK : ∀ h, half false h ∈ K) (hg : extraSwitch ∈ K)
    (p q a b : List Bool) : exch (false :: true :: p) q (true :: a) b ∈ K := by
  have h : ReplacesPrefixes extraSwitch.1 [true] [] [false, false] [] :=
    exch_left (disjoint_of_decide [] [] (by decide))
  have h1 : ReplacesPrefixes extraSwitch.1 (false :: true :: p) q (false :: true :: p) q :=
    mapsRect_exch_of_disjoint
      (disj_fst (apart_of_head (by decide : false ≠ true) (true :: p) []) q [])
      (disj_fst (apart_cons (apart_of_head (by decide : true ≠ false) p [])) q [])
  exact mem_of_conj hg h1 (h.append a b) (exch_mem_half_half hK (true :: p) q (false :: a) b)

theorem exch_mem_mixed (hK : ∀ h, half false h ∈ K) (hg : extraSwitch ∈ K)
    (p q a b : List Bool) : exch (false :: p) q (true :: a) b ∈ K := by
  -- first when `p` is not empty
  have key : ∀ (c : Bool) (p a : List Bool), exch (false :: c :: p) q (true :: a) b ∈ K := by
    intro c p a
    cases c with
    | true => exact exch_mem_mixed_aux hK hg p q a b
    | false =>
      have hd : Disjoint (rect [false, false] []) (rect [false, true] []) :=
        disjoint_of_decide [] [] (by decide)
      have h1 : ReplacesPrefixes (exch [false, false] [] [false, true] []).1
          (true :: a) b (true :: a) b :=
        mapsRect_exch_of_disjoint
          (disj_fst (apart_of_head (by decide : true ≠ false) a [false]) b [])
          (disj_fst (apart_of_head (by decide : true ≠ false) a [true]) b [])
      exact mem_of_conj (exch_mem_half_half hK [false] [] [true] []) ((exch_left hd).append p q) h1
        (exch_mem_mixed_aux hK hg p q a b)
  cases p with
  | cons c p => exact key c p a
  | nil =>
    have hd : Disjoint (rect [false] q) (rect (true :: a) b) :=
      disj_fst (apart_of_head (by decide : false ≠ true) [] a) q b
    rw [exch_split_fst hd]
    exact K.mul_mem (key false [] (a ++ [false])) (key true [] (a ++ [true]))

/-- The half `[false]` and the extra switch give all exchanges. -/
theorem exch_mem_of_half (hK : ∀ h, half false h ∈ K) (hg : extraSwitch ∈ K)
    (p q a b : List Bool) : exch p q a b ∈ K := by
  have key : ∀ (x y : Bool) (p a : List Bool), exch (x :: p) q (y :: a) b ∈ K := by
    intro x y p a
    cases x with
    | false =>
      cases y with
      | false => exact exch_mem_half_half hK p q a b
      | true => exact exch_mem_mixed hK hg p q a b
    | true =>
      cases y with
      | false =>
        rw [exch_comm]
        exact exch_mem_mixed hK hg a b p q
      | true => exact exch_mem_other_other hK hg p q a b
  have key' : ∀ c : Bool, exch (p ++ [c]) q (a ++ [c]) b ∈ K := by
    intro c
    obtain ⟨x, p', hp⟩ := List.exists_cons_of_ne_nil
      (List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil c []))
    obtain ⟨y, a', ha⟩ := List.exists_cons_of_ne_nil
      (List.append_ne_nil_of_right_ne_nil a (List.cons_ne_nil c []))
    rw [hp, ha]
    exact key x y p' a'
  by_cases hd : Disjoint (rect p q) (rect a b)
  · rw [exch_split_fst hd]
    exact K.mul_mem (key' false) (key' true)
  · rw [exch_of_not_disjoint hd]
    exact K.one_mem

end Generation

/-- **The switches of one half and the extra switch generate `2V`.** -/
theorem closure_generators : Subgroup.closure (insert extraSwitch (Set.range halfGen)) = ⊤ := by
  refine eq_top_of_exch (exch_mem_of_half (fun h ↦ ?_) (Subgroup.subset_closure (Set.mem_insert _ _)))
  obtain ⟨n, hn⟩ := exists_wordLE_halfGen h
  exact hn.mem fun s ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self s))

theorem withExtra_mul_self (o : Option Switch) :
    withExtra extraSwitch halfGen o * withExtra extraSwitch halfGen o = 1 := by
  cases o with
  | none =>
    show extraSwitch * extraSwitch = 1
    exact exch_mul_self [true] [] [false, false] []
  | some s =>
    show halfGen s * halfGen s = 1
    exact halfGen_mul_self s

/-- Every element of `2V` is a word in the switches of one half and the extra switch. -/
theorem exists_wordLE_withExtra (h : brinTwoV) :
    ∃ n, WordLE (withExtra extraSwitch halfGen) n h :=
  exists_wordLE_of_involutions withExtra_mul_self
    ((congrArg Subgroup.closure (range_withExtra extraSwitch halfGen)).trans closure_generators) h

end Brin2vKazhdan
