/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BrinNvKazhdan.Generate
public import BrinNvKazhdan.Spread

/-!
# Generators of `nV` adapted to one half of the cube

The generators used for property (T) are the copies `halfGen s` of all short exchanges inside the half `first
[false]`, and one further exchange `extraSwitch` of the other half `first [true]` with the quarter `first [false] ++
first [false]`.

* `insertWord i` replaces the prefix `false` of tape `0` by `false i`; it is a product of `|i|` fixed elements;
* `exists_cheapCopies_halfGen`: the elements `halfGen s` have cheap simultaneous copies;
* `closure_generators`: together with the extra exchange they generate `nV`.
-/

@[expose] public section

set_option autoImplicit false

namespace BrinNvKazhdan

noncomputable section

variable {n : ℕ}

/-! ### More about words -/

/-- A homomorphism carries words to words of the same length. -/
theorem WordLE.map {ι G H : Type*} [Monoid G] [Monoid H] {gen : ι → G} {k : ℕ} {g : G}
    (h : WordLE gen k g) (φ : G →* H) : WordLE (fun i ↦ φ (gen i)) k (φ g) := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨w, hw, ?_⟩
  have h := map_list_prod φ (w.map gen)
  rw [List.map_map] at h
  exact h.symm

/-- A subgroup which contains the letters contains the words. -/
theorem WordLE.mem {ι G : Type*} [Group G] {gen : ι → G} {K : Subgroup G} (hK : ∀ i, gen i ∈ K)
    {k : ℕ} {g : G} (h : WordLE gen k g) : g ∈ K := by
  obtain ⟨w, _, rfl⟩ := h
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact hK i

/-! ### The generators -/

/-- The copy of a short exchange inside the half `first [false]`. -/
def halfGen (s : Switch n) : brinV (n + 2) := inside (first [false]) (switchGen s)

/-- The exchange of the half `first [true]` with the quarter `first [false] ++ first [false]`. -/
def extraSwitch : brinV (n + 2) := exch (first [true]) (first [false] ++ first [false])

theorem inside_mul_self (p : Address n) {g : brinV n} (h : g * g = 1) :
    inside p g * inside p g = 1 := by
  rw [← map_mul, h, map_one]

theorem halfGen_mul_self (s : Switch n) : halfGen s * halfGen s = 1 :=
  inside_mul_self _ (switchGen_mul_self s)

/-- Every element acting inside the half `first [false]` is a word in the elements `halfGen s`. -/
theorem exists_wordLE_halfGen (h : brinV (n + 2)) :
    ∃ k, WordLE halfGen k (inside (first [false]) h) := by
  obtain ⟨k, hk⟩ := exists_wordLE_switchGen h
  exact ⟨k, hk.map (inside (first [false]))⟩

/-- The half `first [true]` is disjoint from every brick inside the half `first [false]`. -/
theorem disjoint_true_false (a : Address (n + 2)) :
    Disjoint (brick (first [true])) (brick (first [false] ++ a)) :=
  disjoint_append_right disjoint_false_true.symm a

/-! ### Inserting a word -/

/-- Insert the letter `b` behind the first letter `false` of tape `0`. -/
def insertLetter (b : Bool) : brinV (n + 2) :=
  exch (first [true]) (first [false, b]) * exch (first [false]) (first [true])

theorem insertLetter_spec (b : Bool) :
    ReplacesPrefixes (insertLetter b : brinV (n + 2)).1 (first [false]) (first [false, b]) := by
  have h : ∀ b : Bool, Apart [true] [false, b] := by decide
  exact (exch_left disjoint_false_true).mul (exch_left (disjoint_first (h b)))

/-- Insert the word `i` behind the first letter `false` of tape `0`. -/
def insertWord (i : List Bool) : brinV (n + 2) := (i.map insertLetter).prod

theorem insertWord_cons (b : Bool) (i : List Bool) :
    (insertWord (b :: i) : brinV (n + 2)) = insertLetter b * insertWord i := by
  rw [insertWord, List.map_cons, List.prod_cons, insertWord]

theorem insertWord_spec (i : List Bool) :
    ReplacesPrefixes (insertWord i : brinV (n + 2)).1 (first [false]) (first (false :: i)) := by
  induction i with
  | nil =>
    rw [insertWord, List.map_nil, List.prod_nil]
    exact replacesPrefixes_one _
  | cons b i ih =>
    have h := (insertLetter_spec (n := n) b).append (first i)
    rw [first_append, first_append] at h
    rw [insertWord_cons]
    exact ih.mul h

/-! ### Cheap copies -/

/-- Different words of one length are apart. -/
theorem apart_of_length_eq {v w : List Bool} (h : v.length = w.length) (hne : v ≠ w) : Apart v w :=
  ⟨fun h1 ↦ hne (h1.eq_of_length h), fun h1 ↦ hne (h1.eq_of_length h.symm).symm⟩

/-- **The generators of a half have cheap simultaneous copies.** -/
theorem exists_cheapCopies_halfGen : ∃ C, CheapCopies (halfGen (n := n)) C := by
  have hC : ∃ C, ∀ (s : Switch n) (m : ℕ),
      WordLE (switchGen (n := n)) (C * (m + 1)) (deep m (switchGen s)) := by
    choose c hc using fun s : Switch n ↦ exists_deep_wordLE exists_wordLE_switchGen (switchGen s)
    obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
    exact ⟨B, fun s m ↦ (hc s m).mono (Nat.mul_le_mul_right _ (hB (Set.mem_range_self s)))⟩
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, fun m ↦ ⟨fun i s ↦ inside (first [false]) (inside (first (List.ofFn i)) (switchGen s)),
    fun i ↦ (insertWord (List.ofFn i))⁻¹, fun i s ↦ ?_, fun i j hij s t ↦ ?_, fun i s ↦ ?_,
    fun i s ↦ ?_, fun s ↦ ?_⟩⟩
  · exact inside_mul_self _ (inside_mul_self _ (switchGen_mul_self s))
  · have hlen : (List.ofFn i).length = (List.ofFn j).length := by
      rw [List.length_ofFn, List.length_ofFn]
    have hd := apart_of_length_eq hlen fun h ↦ hij (List.ofFn_injective h)
    exact (inside_commute (disjoint_first hd) (switchGen s) (switchGen t)).map (inside (first [false]))
  · have h : insertWord (List.ofFn i) * inside (first [false]) (switchGen s) *
        (insertWord (List.ofFn i))⁻¹ = inside (first ([false] ++ List.ofFn i)) (switchGen s) :=
      conj_inside (insertWord_spec (List.ofFn i)) (switchGen s)
    show inside (first [false]) (switchGen s) * (insertWord (List.ofFn i))⁻¹ =
      (insertWord (List.ofFn i))⁻¹ * inside (first [false]) (inside (first (List.ofFn i)) (switchGen s))
    rw [inside_inside, first_append, ← h, mul_assoc, inv_mul_cancel_left]
  · exact exists_wordLE_halfGen _
  · have h1 := prod_behind (Finset.univ : Finset (Fin m → Bool)).toList
      (Finset.nodup_toList _) (fun f ↦ Finset.mem_toList.2 (Finset.mem_univ f)) (switchGen s)
    have h2 := map_list_prod (inside (first [false]))
      ((Finset.univ : Finset (Fin m → Bool)).toList.map fun f ↦
        inside (first (List.ofFn f)) (switchGen s))
    rw [h1, List.map_map] at h2
    have h3 := (hC s m).map (inside (first [false]))
    rw [h2] at h3
    exact h3

/-! ### Generation -/

section Generation

variable {K : Subgroup (brinV (n + 2))}

/-- Some element of `K` moves the quarter `first [false] ++ first [d]` and the half `first [true]` into the half
`first [false]`, both at once. -/
theorem exists_into_half_mixed (hK : ∀ h, inside (first [false]) h ∈ K) (hg : extraSwitch ∈ K)
    (d : Bool) : ∃ g ∈ K, ∃ q : Address (n + 2),
      ReplacesPrefixes g.1 (first [false] ++ first [d]) (first [false] ++ q) ∧
        ReplacesPrefixes g.1 (first [true]) (first [false] ++ first [false]) := by
  have hft : Disjoint (brick (first [false] ++ first [true] : Address (n + 2)))
      (brick (first [false] ++ first [false])) :=
    (disjoint_append_iff _).2 disjoint_false_true.symm
  have h1 : ReplacesPrefixes (extraSwitch : brinV (n + 2)).1 (first [true])
      (first [false] ++ first [false]) := exch_left (disjoint_true_false _)
  have h2 : ReplacesPrefixes (extraSwitch : brinV (n + 2)).1 (first [false] ++ first [true])
      (first [false] ++ first [true]) := exch_fixes (disjoint_true_false _).symm hft
  cases d with
  | true => exact ⟨extraSwitch, hg, first [true], h2, h1⟩
  | false =>
    have h3 : ReplacesPrefixes (inside (first [false]) (exch (first [false]) (first [true])) :
        brinV (n + 2)).1 (first [false] ++ first [false]) (first [false] ++ first [true]) :=
      (exch_left disjoint_false_true).inside _
    have h4 : ReplacesPrefixes (inside (first [false]) (exch (first [false]) (first [true])) :
        brinV (n + 2)).1 (first [true]) (first [true]) := inside_fixes disjoint_false_true.symm _
    exact ⟨_, K.mul_mem hg (hK _), first [true], h3.mul h2, h4.mul h1⟩

theorem exch_mem_of_into_half (hK : ∀ h, inside (first [false]) h ∈ K) {g : brinV (n + 2)}
    (hg : g ∈ K) {p a q r : Address (n + 2)} (h1 : ReplacesPrefixes g.1 p (first [false] ++ q))
    (h2 : ReplacesPrefixes g.1 a (first [false] ++ r)) : exch p a ∈ K := by
  refine exch_mem_of_conj hg h1 h2 ?_
  rw [← inside_exch]
  exact hK _

/-- The half `first [false]` and the extra exchange give all exchanges. -/
theorem exch_mem_of_half (hK : ∀ h, inside (first [false]) h ∈ K) (hg : extraSwitch ∈ K)
    (p a : Address (n + 2)) : exch p a ∈ K := by
  have hx : ReplacesPrefixes (extraSwitch : brinV (n + 2)).1 (first [true])
      (first [false] ++ first [false]) := exch_left (disjoint_true_false _)
  have mixed : ∀ (d : Bool) (q r : Address (n + 2)),
      exch (first [false] ++ (first [d] ++ q)) (first [true] ++ r) ∈ K := by
    intro d q r
    obtain ⟨g, hgK, t, h1, h2⟩ := exists_into_half_mixed hK hg d
    have k1 := h1.append q
    have k2 := h2.append r
    rw [address_append_assoc, address_append_assoc] at k1
    rw [address_append_assoc] at k2
    exact exch_mem_of_into_half hK hgK k1 k2
  have key : ∀ (c d c' d' : Bool) (q r : Address (n + 2)),
      exch (first [c] ++ (first [d] ++ q)) (first [c'] ++ (first [d'] ++ r)) ∈ K := by
    intro c d c' d' q r
    cases c with
    | false =>
      cases c' with
      | false => exact exch_mem_of_into_half hK K.one_mem (replacesPrefixes_one _) (replacesPrefixes_one _)
      | true => exact mixed d q _
    | true =>
      cases c' with
      | false =>
        rw [exch_comm]
        exact mixed d' r _
      | true =>
        have k1 := hx.append (first [d] ++ q)
        have k2 := hx.append (first [d'] ++ r)
        rw [address_append_assoc] at k1 k2
        exact exch_mem_of_into_half hK hg k1 k2
  -- cut both bricks until their words on tape `0` have two letters
  have hcut : ∀ q : Address (n + 2), 2 ≤ (q 0).length →
      ∃ (c d : Bool) (r : Address (n + 2)), q = first [c] ++ (first [d] ++ r) := by
    intro q hq
    obtain ⟨c, d, hcd⟩ := List.length_eq_two.1 (List.length_take_of_le hq)
    refine ⟨c, d, cut 0 q, ?_⟩
    have e : (first [c] ++ first [d] : Address (n + 2)) = one 0 ((q 0).take 2) := by
      rw [hcd]
      exact first_append [c] [d]
    rw [← address_append_assoc, e, one_append_cut 0 q]
  refine exch_mem_of_refine 2 fun u hu ↦ ?_
  have hl : ∀ q : Address (n + 2), 2 ≤ ((q ++ u : Address (n + 2)) 0).length := by
    intro q
    rw [append_apply, List.length_append]
    exact (hu 0).trans (Nat.le_add_left _ _)
  obtain ⟨c, d, q, hq⟩ := hcut (p ++ u) (hl p)
  obtain ⟨c', d', r, hr⟩ := hcut (a ++ u) (hl a)
  rw [hq, hr]
  exact key c d c' d' q r

end Generation

theorem withExtra_mul_self (o : Option (Switch n)) :
    withExtra extraSwitch halfGen o * withExtra extraSwitch halfGen o = 1 := by
  cases o with
  | none => exact exch_mul_self _ _
  | some s => exact halfGen_mul_self s

/-- **The generators of one half and the extra exchange generate `nV`.** -/
theorem closure_generators :
    Subgroup.closure (insert extraSwitch (Set.range (halfGen (n := n)))) = ⊤ := by
  have hk : ∀ s : Switch n, halfGen s ∈
      Subgroup.closure (insert extraSwitch (Set.range (halfGen (n := n)))) :=
    fun s ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self s))
  have hg : extraSwitch ∈ Subgroup.closure (insert extraSwitch (Set.range (halfGen (n := n)))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hhalf : ∀ g : brinV (n + 2), inside (first [false]) g ∈
      Subgroup.closure (insert extraSwitch (Set.range (halfGen (n := n)))) := by
    intro g
    obtain ⟨k, hw⟩ := exists_wordLE_halfGen g
    exact WordLE.mem hk hw
  exact eq_top_of_exch (exch_mem_of_half hhalf hg)

/-- Every element of `nV` is a word in the generators of one half and the extra exchange. -/
theorem exists_wordLE_withExtra (h : brinV (n + 2)) :
    ∃ k, WordLE (withExtra extraSwitch (halfGen (n := n))) k h :=
  exists_wordLE_of_involutions withExtra_mul_self (by rw [range_withExtra]; exact closure_generators) h

end

end BrinNvKazhdan
