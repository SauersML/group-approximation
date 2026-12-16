/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Copy.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Half
public import Brin2vKazhdan.Words

/-!
# Simultaneous copying costs linearly many letters

* `shift` is the paper's `F`: it transfers one bit, `(c u, v) ↦ (u, c v)`;
* `deep m s` is the paper's `B_s`: it runs `s` behind all addresses of length `m` on tape one at once;
* `prod_behind`: it is the product of the copies `behind i s`, in any order;
* `exists_copy`: **Lemma "cheap"** in the form `deep m s = aᵐ * bᵐ * s * cᵐ * dᵐ` for all `m`, with four
  elements depending on `s` alone;
* `exists_deep_wordLE`: the resulting word length bound `C * (m + 1)` for any generating family.

The refinement of the table of `s` used here: on the `N`,`N` grid with target prefixes `a p q`, `b p q`,
the row of `(p, q)` is split on tape one by the words `c` of length `L - |a p q|`, where `L` bounds all
`|a p q|`.  The refined rows `(p c, q) ↦ (a c, b)` have `|q| = N` and `|a c| = L`.  In place of the paper's
`H`, which acts on output rectangles, we use `P = s⁻¹ H s`, which acts on input rectangles."The paper" is `research/artifacts/two-tapes-illustrated/ideal.tex`.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

noncomputable section

/-! ### Transferring bits -/

theorem isStreamPrefix_singleton {c : Bool} {y : Tape} : IsStreamPrefix [c] y ↔ y 0 = c := by
  constructor
  · intro h
    exact h 0 Nat.zero_lt_one
  · intro h k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    exact h

theorem isStreamPrefix_nil (y : Tape) : IsStreamPrefix [] y :=
  fun k hk ↦ absurd hk (Nat.not_lt_zero k)

theorem exists_shift : ∃ f : brinTwoV, ∀ c : Bool, ReplacesPrefixes f.1 [c] [] [] [c] :=
  exists_of_table (fun c : Bool ↦ [c]) (fun _ ↦ []) (fun _ ↦ []) (fun c ↦ [c])
    (fun x ↦ ⟨x.1 0, ⟨isStreamPrefix_singleton.2 rfl, isStreamPrefix_nil _⟩,
      fun _ h ↦ (isStreamPrefix_singleton.1 h.1).symm⟩)
    (fun x ↦ ⟨x.2 0, ⟨isStreamPrefix_nil _, isStreamPrefix_singleton.2 rfl⟩,
      fun _ h ↦ (isStreamPrefix_singleton.1 h.2).symm⟩)

/-- The paper's `F`: transfer the first bit of tape one to the front of tape two. -/
def shift : brinTwoV := exists_shift.choose

theorem shift_spec (c : Bool) : ReplacesPrefixes shift.1 [c] [] [] [c] := exists_shift.choose_spec c

theorem shift_apply (c : Bool) (u v : Tape) : shift.1 (prepend [c] u, v) = (u, prepend [c] v) := by
  have h := shift_spec c u v
  rwa [prepend_nil, prepend_nil] at h

/-- Transferring a whole word reverses it. -/
theorem shift_pow_apply (i : List Bool) (u v : Tape) :
    (shift ^ i.length).1 (prepend i u, v) = (u, prepend i.reverse v) := by
  induction i generalizing v with
  | nil =>
    rw [List.reverse_nil, prepend_nil, prepend_nil, List.length_nil, pow_zero]
    rfl
  | cons c i ih =>
    have h1 : prepend (c :: i) u = prepend [c] (prepend i u) := prepend_append [c] i u
    rw [List.length_cons, pow_succ, List.reverse_cons, prepend_append, mul_apply, h1, shift_apply, ih]

/-! ### Copying behind all addresses -/

theorem behind_apply (i : List Bool) (g : brinTwoV) (u v : Tape) :
    (behind i g).1 (prepend i u, v) = (prepend i (g.1 (u, v)).1, (g.1 (u, v)).2) := by
  have h := inside_apply i [] g u v
  rwa [prepend_nil, prepend_nil] at h

theorem behind_apply_of_ne {i j : List Bool} (hlen : j.length = i.length) (hne : j ≠ i)
    (g : brinTwoV) (u v : Tape) : (behind i g).1 (prepend j u, v) = (prepend j u, v) := by
  have hd := disjoint_rect_of_ne [] [] hlen hne
  refine inside_of_not (Set.disjoint_left.1 hd ?_) g
  have h := prepend_mem_rect j [] u v
  rwa [prepend_nil] at h

/-- The paper's `B_s`: run `s` behind every address of length `m` on tape one. -/
def deep (m : ℕ) : brinTwoV →* brinTwoV where
  toFun s := cellwise m 0 fun _ _ ↦ s
  map_one' := map_one (cellwise m 0)
  map_mul' s s' := map_mul (cellwise m 0) (fun _ _ ↦ s) fun _ _ ↦ s'

theorem deep_apply {m : ℕ} {i : List Bool} (hi : i.length = m) (g : brinTwoV) (u v : Tape) :
    (deep m g).1 (prepend i u, v) = (prepend i (g.1 (u, v)).1, (g.1 (u, v)).2) := by
  have h := cellwise_apply (fun _ _ ↦ g) hi (rfl : ([] : List Bool).length = 0) u v
  rwa [prepend_nil, prepend_nil] at h

/-- Elements which agree behind every address of length `m` are equal. -/
theorem twoV_ext_deep (m : ℕ) {g h : brinTwoV}
    (H : ∀ i : List Bool, i.length = m → ∀ u v, g.1 (prepend i u, v) = h.1 (prepend i u, v)) :
    g = h := by
  refine twoV_ext fun u v ↦ ?_
  obtain ⟨i, u, hi, rfl⟩ := exists_prepend m u
  exact H i hi u v

/-- A product of copies behind different addresses acts behind each address of the list, and only there. -/
theorem prod_behind_apply {m : ℕ} (s : brinTwoV) (l : List (List Bool))
    (hl : ∀ i ∈ l, i.length = m) (hnd : l.Nodup) {j : List Bool} (hj : j.length = m) (u v : Tape) :
    ((l.map fun i ↦ behind i s).prod).1 (prepend j u, v) =
      if j ∈ l then (prepend j (s.1 (u, v)).1, (s.1 (u, v)).2) else (prepend j u, v) := by
  induction l with
  | nil =>
    rw [ite_eq_right List.not_mem_nil]
    rfl
  | cons i l ih =>
    obtain ⟨hil, hnd'⟩ := List.nodup_cons.1 hnd
    have ih' := ih (fun k hk ↦ hl k (List.mem_cons_of_mem i hk)) hnd'
    have hi : i.length = m := hl i List.mem_cons_self
    rw [List.map_cons, List.prod_cons, mul_apply, ih']
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_right hil, ite_eq_left List.mem_cons_self, behind_apply]
    · have h1 : (j ∈ i :: l) ↔ j ∈ l := by
        rw [List.mem_cons]
        exact or_iff_right hji
      by_cases hjl : j ∈ l
      · rw [ite_eq_left hjl, ite_eq_left (h1.2 hjl), behind_apply_of_ne (hj.trans hi.symm) hji]
      · rw [ite_eq_right hjl, ite_eq_right fun h ↦ hjl (h1.1 h), behind_apply_of_ne (hj.trans hi.symm) hji]

/-- **`B_s` is the product of all copies `a_i(s)`**, for any indexing `addr` of the addresses of length `m`
and any order `l` of the index set. -/
theorem prod_behind {κ : Type*} {m : ℕ} (addr : κ → List Bool) (hlen : ∀ k, (addr k).length = m)
    (hinj : Function.Injective addr) (l : List κ) (hnd : l.Nodup)
    (hall : ∀ i : List Bool, i.length = m → ∃ k ∈ l, addr k = i) (s : brinTwoV) :
    (l.map fun k ↦ behind (addr k) s).prod = deep m s := by
  refine twoV_ext_deep m fun i hi u v ↦ ?_
  have h1 : (l.map fun k ↦ behind (addr k) s) = (l.map addr).map fun i ↦ behind i s := by
    rw [List.map_map]
    rfl
  have h2 : ∀ j ∈ l.map addr, j.length = m := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hj
    exact hlen k
  have h3 : i ∈ l.map addr := by
    obtain ⟨k, hk, rfl⟩ := hall i hi
    exact List.mem_map_of_mem hk
  rw [h1, prod_behind_apply s _ h2 (hnd.map hinj) hi, ite_eq_left h3, deep_apply hi]

/-- The product formula with addresses indexed by functions `Fin m → Bool`. -/
theorem prod_behind_ofFn {m : ℕ} (l : List (Fin m → Bool)) (hnd : l.Nodup) (hall : ∀ f, f ∈ l)
    (s : brinTwoV) : (l.map fun f ↦ behind (List.ofFn f) s).prod = deep m s := by
  refine prod_behind List.ofFn (fun f ↦ List.length_ofFn) List.ofFn_injective l hnd ?_ s
  rintro i rfl
  exact ⟨i.get, hall _, List.ofFn_get i⟩

/-! ### The copying identity -/

/-- Transferring a word from behind the prefix `c`. -/
theorem deep_shift_pow_apply {k : ℕ} {c : List Bool} (hc : c.length = k) (i : List Bool)
    (u v : Tape) : (deep k shift ^ i.length).1 (prepend c (prepend i u), v) =
      (prepend c u, prepend i.reverse v) := by
  rw [← map_pow, deep_apply hc, shift_pow_apply]

theorem inv_apply_of_eq {f : brinTwoV} {x y : Square} (h : f.1 x = y) : (f⁻¹).1 y = x := by
  rw [← h]
  exact f.1.symm_apply_apply x

/-- **Lemma "cheap", as a table identity.**  For each `s` there are four elements of `2V` such that the
simultaneous copy of `s` behind all addresses of length `m` is `aᵐ bᵐ s cᵐ dᵐ`, for every `m`. -/
theorem exists_copy (s : brinTwoV) :
    ∃ a b c d : brinTwoV, ∀ m, deep m s = a ^ m * b ^ m * s * c ^ m * d ^ m := by
  obtain ⟨N, hN⟩ := exists_hasDepth s.2
  obtain ⟨a, b, L, hab⟩ := hN.exists_targets
  let Y : brinTwoV := cellwise 0 N fun _ _ ↦ shift
  let P : brinTwoV := cellwise N N fun p q ↦ deep (L - (a p q).length) shift
  refine ⟨shift⁻¹, deep L shift, P⁻¹, Y, fun m ↦ twoV_ext_deep m ?_⟩
  rintro i rfl u v
  obtain ⟨p, u, hp, rfl⟩ := exists_prepend N u
  obtain ⟨q, v, hq, rfl⟩ := exists_prepend N v
  obtain ⟨hm, hla, _⟩ := hab p q hp hq
  obtain ⟨c, w, hc, rfl⟩ := exists_prepend (L - (a p q).length) u
  -- the five steps
  have h1 : (Y ^ i.length).1 (prepend i (prepend p (prepend c w)), prepend q v) =
      (prepend p (prepend c w), prepend q (prepend i.reverse v)) := by
    have h := cellwise_pow_apply (fun _ _ ↦ shift) i.length
      (rfl : ([] : List Bool).length = 0) hq (prepend i (prepend p (prepend c w))) v
    rw [prepend_nil, prepend_nil, shift_pow_apply] at h
    exact h
  have h2 : (P ^ i.length).1 (prepend p (prepend c (prepend i w)), prepend q v) =
      (prepend p (prepend c w), prepend q (prepend i.reverse v)) := by
    have h := cellwise_pow_apply (fun p q ↦ deep (L - (a p q).length) shift) i.length hp hq
      (prepend c (prepend i w)) v
    rw [deep_shift_pow_apply hc] at h
    exact h
  have h3 : s.1 (prepend p (prepend c (prepend i w)), prepend q v) =
      (prepend (a p q) (prepend c (prepend i w)), prepend (b p q) v) := hm _ _
  have h4 : (deep L shift ^ i.length).1
      (prepend (a p q) (prepend c (prepend i w)), prepend (b p q) v) =
        (prepend (a p q) (prepend c w), prepend i.reverse (prepend (b p q) v)) := by
    have hlen : (a p q ++ c).length = L := by rw [List.length_append]; omega
    rw [← prepend_append (a p q) c (prepend i w), ← prepend_append (a p q) c w]
    exact deep_shift_pow_apply hlen i w _
  have h5 : (shift⁻¹ ^ i.length).1
      (prepend (a p q) (prepend c w), prepend i.reverse (prepend (b p q) v)) =
        (prepend i (prepend (a p q) (prepend c w)), prepend (b p q) v) := by
    rw [inv_pow]
    exact inv_apply_of_eq (shift_pow_apply i _ _)
  have h6 : (P⁻¹ ^ i.length).1 (prepend p (prepend c w), prepend q (prepend i.reverse v)) =
      (prepend p (prepend c (prepend i w)), prepend q v) := by
    rw [inv_pow]
    exact inv_apply_of_eq h2
  have h7 : s.1 (prepend p (prepend c w), prepend q v) =
      (prepend (a p q) (prepend c w), prepend (b p q) v) := hm _ _
  rw [deep_apply rfl, h7, mul_apply, mul_apply, mul_apply, mul_apply, h1, h6, h3, h4, h5]

/-- **Lemma "cheap".**  For any family of generators and any fixed `s`, running `s` behind all `2^m`
addresses of length `m` costs at most `C * (m + 1)` letters, with `C` independent of `m`. -/
theorem exists_deep_wordLE {ι : Type*} {gen : ι → brinTwoV} (hgen : ∀ g, ∃ n, WordLE gen n g)
    (s : brinTwoV) : ∃ C, ∀ m, WordLE gen (C * (m + 1)) (deep m s) := by
  obtain ⟨a, b, c, d, h⟩ := exists_copy s
  obtain ⟨na, ha⟩ := hgen a
  obtain ⟨nb, hb⟩ := hgen b
  obtain ⟨ns, hs⟩ := hgen s
  obtain ⟨nc, hc⟩ := hgen c
  obtain ⟨nd, hd⟩ := hgen d
  refine ⟨na + nb + ns + nc + nd, fun m ↦ ?_⟩
  rw [h m]
  refine ((((ha.pow m).mul (hb.pow m)).mul hs).mul (hc.pow m)).mul (hd.pow m) |>.mono ?_
  have hC : (na + nb + ns + nc + nd) * (m + 1) =
      (na * m + nb * m + ns + nc * m + nd * m) + (na + nb + nc + nd + ns * m) := by ring
  rw [hC]
  exact Nat.le_add_right _ _

/-- One constant for finitely many elements. -/
theorem exists_deep_wordLE_uniform {ι κ : Type*} [Finite κ] {gen : ι → brinTwoV}
    (hgen : ∀ g, ∃ n, WordLE gen n g) (s : κ → brinTwoV) :
    ∃ C, ∀ k m, WordLE gen (C * (m + 1)) (deep m (s k)) := by
  choose C hC using fun k ↦ exists_deep_wordLE hgen (s k)
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  exact ⟨B, fun k m ↦ (hC k m).mono (Nat.mul_le_mul_right _ (hB (Set.mem_range_self k)))⟩

end

end Brin2vKazhdan
