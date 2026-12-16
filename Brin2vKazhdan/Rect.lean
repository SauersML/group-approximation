/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Rect.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Depth
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order

/-!
# Rectangles, supports, and a local test for membership in `2V`

* `rect p q` is the set of points beginning with `p` on tape one and `q` on tape two;
* `disjoint_rect_iff`: two rectangles are disjoint exactly when their prefixes are incomparable on one tape;
* `mem_brinTwoV_of_local`: a permutation which is a prefix replacement near every point is in `2V`
  (compactness of the square), and `exists_mapsRect` is the converse with prefixes as long as desired;
* `SupportedIn f U` says that `f` fixes every point outside `U`;
* `exists_of_table`: a table whose inputs and outputs both tile the square is an element of `2V`.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

/-! ### Rectangles -/

/-- The points beginning with `p` on tape one and with `q` on tape two. -/
def rect (p q : List Bool) : Set Square := {x | IsStreamPrefix p x.1 ∧ IsStreamPrefix q x.2}

theorem prepend_mem_rect (p q : List Bool) (u v : Tape) :
    ((prepend p u, prepend q v) : Square) ∈ rect p q :=
  ⟨isStreamPrefix_prepend p u, isStreamPrefix_prepend q v⟩

theorem mem_rect_iff {p q : List Bool} {x : Square} :
    x ∈ rect p q ↔ ∃ u v, x = (prepend p u, prepend q v) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨dropN p.length x.1, dropN q.length x.2,
      Prod.ext (prepend_dropN_of_isStreamPrefix p x.1 h1).symm
        (prepend_dropN_of_isStreamPrefix q x.2 h2).symm⟩
  · rintro ⟨u, v, rfl⟩
    exact prepend_mem_rect p q u v

theorem mem_rect_nil (x : Square) : x ∈ rect [] [] :=
  mem_rect_iff.2 ⟨x.1, x.2, by rw [prepend_nil, prepend_nil]⟩

/-- Every point is `(p u, q v)` with `p`, `q` of prescribed lengths. -/
theorem exists_split (M N : ℕ) (x : Square) : ∃ (p q : List Bool) (u v : Tape),
    p.length = M ∧ q.length = N ∧ x = (prepend p u, prepend q v) := by
  obtain ⟨p, u, hp, hu⟩ := exists_prepend M x.1
  obtain ⟨q, v, hq, hv⟩ := exists_prepend N x.2
  exact ⟨p, q, u, v, hp, hq, Prod.ext hu hv⟩

theorem rect_subset_of_prefix {p q c d : List Bool} (hp : p <+: c) (hq : q <+: d) :
    rect c d ⊆ rect p q :=
  fun _ hx ↦ ⟨IsStreamPrefix.of_prefix hp hx.1, IsStreamPrefix.of_prefix hq hx.2⟩

/-- A rectangle with prefixes no longer than those of a rectangle which it meets contains it. -/
theorem prefix_of_mem_rect {p q c d : List Bool} {x : Square} (hx : x ∈ rect p q)
    (hx' : x ∈ rect c d) (hp : p.length ≤ c.length) (hq : q.length ≤ d.length) :
    p <+: c ∧ q <+: d :=
  ⟨prefix_of_isStreamPrefix_of_length_le hx.1 hx'.1 hp,
    prefix_of_isStreamPrefix_of_length_le hx.2 hx'.2 hq⟩

/-- Points of one fine rectangle lie in the same coarse rectangles. -/
theorem mem_rect_of_mem {p q c d : List Bool} {x y : Square} (hx : x ∈ rect c d)
    (hy : y ∈ rect c d) (hp : p.length ≤ c.length) (hq : q.length ≤ d.length)
    (h : x ∈ rect p q) : y ∈ rect p q := by
  obtain ⟨h1, h2⟩ := prefix_of_mem_rect h hx hp hq
  exact rect_subset_of_prefix h1 h2 hy

theorem exists_common_stream {p a : List Bool} (h : p <+: a ∨ a <+: p) :
    ∃ u : Tape, IsStreamPrefix p u ∧ IsStreamPrefix a u := by
  rcases h with h | h
  · exact ⟨prepend a fun _ ↦ false, IsStreamPrefix.of_prefix h (isStreamPrefix_prepend a _),
      isStreamPrefix_prepend a _⟩
  · exact ⟨prepend p fun _ ↦ false, isStreamPrefix_prepend p _,
      IsStreamPrefix.of_prefix h (isStreamPrefix_prepend p _)⟩

theorem disjoint_rect_iff {p q a b : List Bool} : Disjoint (rect p q) (rect a b) ↔
    (¬ p <+: a ∧ ¬ a <+: p) ∨ (¬ q <+: b ∧ ¬ b <+: q) := by
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_and_or, not_and_or, not_not, not_not, not_not, not_not] at hc
    obtain ⟨u, hu1, hu2⟩ := exists_common_stream hc.1
    obtain ⟨v, hv1, hv2⟩ := exists_common_stream hc.2
    exact Set.disjoint_left.1 h (show ((u, v) : Square) ∈ rect p q from ⟨hu1, hv1⟩) ⟨hu2, hv2⟩
  · intro h
    rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rcases prefix_or_prefix_of_isStreamPrefix h1 h3 with h7 | h7
      · exact h5 h7
      · exact h6 h7
    · rcases prefix_or_prefix_of_isStreamPrefix h2 h4 with h7 | h7
      · exact h5 h7
      · exact h6 h7

theorem disjoint_rect_fst {p a : List Bool} (q b : List Bool) (h1 : ¬ p <+: a) (h2 : ¬ a <+: p) :
    Disjoint (rect p q) (rect a b) :=
  disjoint_rect_iff.2 (Or.inl ⟨h1, h2⟩)

theorem disjoint_rect_snd (p a : List Bool) {q b : List Bool} (h1 : ¬ q <+: b) (h2 : ¬ b <+: q) :
    Disjoint (rect p q) (rect a b) :=
  disjoint_rect_iff.2 (Or.inr ⟨h1, h2⟩)

/-- Distinct words of one length on tape one give disjoint rectangles. -/
theorem disjoint_rect_of_ne {p a : List Bool} (q b : List Bool) (hlen : p.length = a.length)
    (hne : p ≠ a) : Disjoint (rect p q) (rect a b) :=
  disjoint_rect_fst q b (fun h ↦ hne (h.eq_of_length hlen))
    (fun h ↦ hne (h.eq_of_length hlen.symm).symm)

theorem ReplacesPrefixes.apply_mem {f : Equiv.Perm Square} {p q a b : List Bool} (h : ReplacesPrefixes f p q a b)
    {x : Square} (hx : x ∈ rect p q) : f x ∈ rect a b := by
  obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 hx
  rw [h u v]
  exact prepend_mem_rect a b u v

theorem ReplacesPrefixes.image_rect {f : Equiv.Perm Square} {p q a b : List Bool}
    (h : ReplacesPrefixes f p q a b) : f '' rect p q = rect a b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h.apply_mem hx
  · intro hy
    exact ⟨f⁻¹ y, h.inv.apply_mem hy, f.apply_symm_apply y⟩

/-! ### The local test -/

theorem isOpen_streamPrefix (w : List Bool) : IsOpen {y : Tape | IsStreamPrefix w y} := by
  have h : {y : Tape | IsStreamPrefix w y} =
      ⋂ k : Fin w.length, (fun y : Tape ↦ y (k : ℕ)) ⁻¹' {w[(k : ℕ)]} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h k ↦ h k k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply (k : ℕ))

theorem isOpen_rect (p q : List Bool) : IsOpen (rect p q) :=
  ((isOpen_streamPrefix p).preimage continuous_fst).inter
    ((isOpen_streamPrefix q).preimage continuous_snd)

/-- A permutation which is one prefix replacement near every point belongs to `2V`. -/
theorem mem_brinTwoV_of_local {f : Equiv.Perm Square}
    (h : ∀ x : Square, ∃ p q a b, x ∈ rect p q ∧ ReplacesPrefixes f p q a b) : f ∈ brinTwoV := by
  show IsLocalReplacement f
  intro x
  obtain ⟨p, q, a, b, hx, hf⟩ := h x
  obtain ⟨u, v, huv⟩ := mem_rect_iff.1 hx
  exact ⟨p, q, a, b, u, v, huv, hf⟩

/-- **Compactness.** An element of `2V` moves every cell of some grid by one prefix replacement. -/
theorem exists_hasDepth {f : Equiv.Perm Square} (hf : f ∈ brinTwoV) : ∃ N, HasDepth f N := by
  have h : ∀ x : Square, ∃ p q a b, x ∈ rect p q ∧ ReplacesPrefixes f p q a b := by
    intro x
    obtain ⟨p, q, a, b, u, v, huv, h⟩ := (show IsLocalReplacement f from hf) x
    exact ⟨p, q, a, b, mem_rect_iff.2 ⟨u, v, huv⟩, h⟩
  choose p q a b hx hf using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Square ↦ rect (p x) (q x))
    (fun x ↦ isOpen_rect _ _) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩)
  refine ⟨t.sup fun x ↦ max (p x).length (q x).length, fun c d hc hd ↦ ?_⟩
  have h1 := ht (Set.mem_univ ((prepend c fun _ ↦ false, prepend d fun _ ↦ false) : Square))
  obtain ⟨x, hxt, hxm⟩ := Set.mem_iUnion₂.1 h1
  have hl : max (p x).length (q x).length ≤ t.sup fun x ↦ max (p x).length (q x).length :=
    Finset.le_sup (f := fun x ↦ max (p x).length (q x).length) hxt
  obtain ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ := prefix_of_mem_rect hxm (prepend_mem_rect c d _ _)
    (((le_max_left _ _).trans hl).trans_eq hc.symm) (((le_max_right _ _).trans hl).trans_eq hd.symm)
  have h2 := (hf x).append c' d'
  rw [hc', hd'] at h2
  exact ⟨_, _, h2⟩

/-- **The two descriptions of `2V` agree**: local prefix replacements, and tables on a dyadic grid. -/
theorem mem_brinTwoV_iff_exists_hasDepth {f : Equiv.Perm Square} :
    f ∈ brinTwoV ↔ ∃ N, HasDepth f N := by
  refine ⟨exists_hasDepth, ?_⟩
  rintro ⟨N, hN⟩
  refine mem_brinTwoV_of_local fun x ↦ ?_
  obtain ⟨p, q, u, v, hp, hq, rfl⟩ := exists_split N N x
  obtain ⟨a, b, hab⟩ := hN p q hp hq
  exact ⟨p, q, a, b, prepend_mem_rect p q u v, hab⟩

/-- An element of `2V` is one prefix replacement near every point, with all four prefixes as long as
desired. -/
theorem exists_mapsRect {f : Equiv.Perm Square} (hf : f ∈ brinTwoV) (x : Square) (n : ℕ) :
    ∃ p q a b, n ≤ p.length ∧ n ≤ q.length ∧ n ≤ a.length ∧ n ≤ b.length ∧ x ∈ rect p q ∧
      ReplacesPrefixes f p q a b := by
  obtain ⟨N, hN⟩ := exists_hasDepth hf
  obtain ⟨p, q, u, v, hp, hq, rfl⟩ := exists_split N N x
  obtain ⟨c, u', hc, rfl⟩ := exists_prepend n u
  obtain ⟨d, v', hd, rfl⟩ := exists_prepend n v
  obtain ⟨a, b, hab⟩ := hN p q hp hq
  refine ⟨p ++ c, q ++ d, a ++ c, b ++ d, ?_, ?_, ?_, ?_, ?_, hab.append c d⟩
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · rw [← prepend_append, ← prepend_append]
    exact prepend_mem_rect _ _ _ _

/-! ### Supports -/

/-- `f` fixes every point outside `U`. -/
def SupportedIn (f : Equiv.Perm Square) (U : Set Square) : Prop := ∀ x, x ∉ U → f x = x

theorem SupportedIn.mono {f : Equiv.Perm Square} {U V : Set Square} (h : SupportedIn f U)
    (hUV : U ⊆ V) : SupportedIn f V :=
  fun x hx ↦ h x fun hxU ↦ hx (hUV hxU)

theorem supportedIn_one (U : Set Square) : SupportedIn (1 : Equiv.Perm Square) U := fun _ _ ↦ rfl

theorem SupportedIn.inv {f : Equiv.Perm Square} {U : Set Square} (h : SupportedIn f U) :
    SupportedIn f⁻¹ U := by
  intro x hx
  have h1 : f⁻¹ (f x) = x := f.symm_apply_apply x
  rwa [h x hx] at h1

theorem SupportedIn.mul {f g : Equiv.Perm Square} {U : Set Square} (hf : SupportedIn f U)
    (hg : SupportedIn g U) : SupportedIn (f * g) U := by
  intro x hx
  rw [Equiv.Perm.mul_apply, hg x hx, hf x hx]

theorem SupportedIn.apply_mem {f : Equiv.Perm Square} {U : Set Square} (h : SupportedIn f U)
    {x : Square} (hx : x ∈ U) : f x ∈ U := by
  by_contra hc
  have h1 : f x = x := f.injective (h (f x) hc)
  exact hc (h1.symm ▸ hx)

theorem SupportedIn.conj {f : Equiv.Perm Square} {U : Set Square} (h : SupportedIn f U)
    (k : Equiv.Perm Square) : SupportedIn (k * f * k⁻¹) (k '' U) := by
  intro x hx
  have h1 : k (k⁻¹ x) = x := k.apply_symm_apply x
  have h2 : k⁻¹ x ∉ U := fun h3 ↦ hx ⟨k⁻¹ x, h3, h1⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h _ h2, h1]

/-- Permutations with disjoint supports commute. -/
theorem SupportedIn.commute {f g : Equiv.Perm Square} {U V : Set Square} (hf : SupportedIn f U)
    (hg : SupportedIn g V) (hUV : Disjoint U V) : Commute f g := by
  show f * g = g * f
  refine Equiv.ext fun x ↦ ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hxU : x ∈ U
  · rw [hg x (Set.disjoint_left.1 hUV hxU), hg (f x) (Set.disjoint_left.1 hUV (hf.apply_mem hxU))]
  · rw [hf x hxU]
    by_cases hxV : x ∈ V
    · exact hf (g x) (Set.disjoint_right.1 hUV (hg.apply_mem hxV))
    · rw [hg x hxV, hf x hxU]

/-! ### Complete tables -/

/-- The map given by a table whose input rectangles tile the square. -/
theorem exists_tableFun {ι : Type*} (p q a b : ι → List Bool)
    (hin : ∀ x : Square, ∃! i, x ∈ rect (p i) (q i)) :
    ∃ φ : Square → Square, ∀ i u v,
      φ (prepend (p i) u, prepend (q i) v) = (prepend (a i) u, prepend (b i) v) := by
  have h : ∀ x : Square, ∃ i, x ∈ rect (p i) (q i) ∧ ∀ k, x ∈ rect (p k) (q k) → k = i :=
    fun x ↦ hin x
  choose i _ hi using h
  refine ⟨fun x ↦ (prepend (a (i x)) (dropN (p (i x)).length x.1),
    prepend (b (i x)) (dropN (q (i x)).length x.2)), fun k u v ↦ ?_⟩
  have hk : i (prepend (p k) u, prepend (q k) v) = k :=
    (hi _ k (prepend_mem_rect (p k) (q k) u v)).symm
  simp only [hk, dropN_prepend]

/-- **Complete tables.**  A table whose input rectangles tile the square and whose output rectangles
tile the square is an element of `2V`.  The index type need not be assumed finite. -/
theorem exists_of_table {ι : Type*} (p q a b : ι → List Bool)
    (hin : ∀ x : Square, ∃! i, x ∈ rect (p i) (q i))
    (hout : ∀ y : Square, ∃! i, y ∈ rect (a i) (b i)) :
    ∃ f : brinTwoV, ∀ i, ReplacesPrefixes f.1 (p i) (q i) (a i) (b i) := by
  obtain ⟨φ, hφ⟩ := exists_tableFun p q a b hin
  obtain ⟨ψ, hψ⟩ := exists_tableFun a b p q hout
  have h1 : ∀ x, ψ (φ x) = x := by
    intro x
    obtain ⟨i, hi, -⟩ := hin x
    obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 hi
    rw [hφ, hψ]
  have h2 : ∀ y, φ (ψ y) = y := by
    intro y
    obtain ⟨i, hi, -⟩ := hout y
    obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 hi
    rw [hψ, hφ]
  refine ⟨⟨⟨φ, ψ, h1, h2⟩, mem_brinTwoV_of_local fun x ↦ ?_⟩, fun i u v ↦ hφ i u v⟩
  obtain ⟨i, hi, -⟩ := hin x
  exact ⟨p i, q i, a i, b i, hi, fun u v ↦ hφ i u v⟩

end Brin2vKazhdan
