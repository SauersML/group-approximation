/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Marks
public import BieriCentre.Thompson
public import Mathlib.Algebra.Group.Action.End

/-!
# The marked partitions of Thompson's group F have the properties `Marks`

* `MarkedPartition`: a marked partition together with its number of intervals.
* `splitAt m p`: the marked partition `p`, split at the midpoint `m`.
* `partitionMarks`: Thompson's group F, the set of all break points and the marked partitions
  form an example of `Marks`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

lemma Forest.eq_zero {m n : ℕ} {e : ℚ ≃o ℚ} (h : Forest m n e) (hm : m = 0) : n = 0 := by
  induction h with
  | refl => exact hm
  | split _ h1 h2 ih => omega

lemma Marked.pos {n : ℕ} {h : ℚ ≃o ℚ} (hh : Marked n h) : 1 ≤ n := by
  obtain ⟨N, e, he, hhe⟩ := hh
  by_contra hn
  have h1 := he.eq_zero (by omega)
  have h2 := hhe.le
  omega

lemma card_breaks (n : ℕ) (h : ℚ ≃o ℚ) : (breaks n h).card = n - 1 := by
  have hinj : Function.Injective fun k : ℕ => h (k : ℚ) := by
    intro a b hab
    have h1 : (a : ℚ) = b := h.injective hab
    exact_mod_cast h1
  rw [breaks, Finset.card_image_of_injective _ hinj, Nat.card_Ico]

lemma mem_image_iso (b : ℚ ≃o ℚ) (E : Finset ℚ) (x : ℚ) : b x ∈ E.image b ↔ x ∈ E := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
    rwa [← b.injective hxy]
  · exact Finset.mem_image_of_mem b

/-- A marked partition together with its number of intervals. -/
@[ext]
structure MarkedPartition where
  /-- the number of intervals -/
  size : ℕ
  /-- the map that carries `[k-1, k]` onto the interval with number `k` -/
  map : ℚ ≃o ℚ
  /-- it is a marked partition -/
  marked : Marked size map

instance : MulAction thompson MarkedPartition where
  smul b p := ⟨p.size, (b : ℚ ≃o ℚ) * p.map, Marked.mul (mem_thompson.mp b.2) p.marked⟩
  one_smul p := MarkedPartition.ext rfl (one_mul p.map)
  mul_smul a b p := MarkedPartition.ext rfl (mul_assoc (a : ℚ ≃o ℚ) (b : ℚ ≃o ℚ) p.map)

namespace MarkedPartition

/-- The marked partition `p` with the interval `i` split. -/
def split (p : MarkedPartition) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ p.size) : MarkedPartition :=
  ⟨p.size + 1, p.map * mu i, p.marked.split h1 h2⟩

end MarkedPartition

open Classical in
/-- The marked partition `p`, split at the midpoint `m`. (If `m` is no midpoint, nothing
happens.) -/
noncomputable def splitAt (m : ℚ) (p : MarkedPartition) : MarkedPartition :=
  if h : ∃ i : ℕ, 1 ≤ i ∧ i ≤ p.size ∧ p.map ((i : ℚ) - 1 / 2) = m then
    p.split h.choose_spec.1 h.choose_spec.2.1
  else p

lemma splitAt_half (p : MarkedPartition) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ p.size) :
    splitAt (p.map ((i : ℚ) - 1 / 2)) p = p.split h1 h2 := by
  have h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.size ∧ p.map ((k : ℚ) - 1 / 2) = p.map ((i : ℚ) - 1 / 2) :=
    ⟨i, h1, h2, rfl⟩
  have hk : h.choose = i := by
    have h3 := p.map.injective h.choose_spec.2.2
    have h4 : (h.choose : ℚ) = i := by linarith
    exact_mod_cast h4
  unfold splitAt
  rw [dite_eq_left h]
  refine MarkedPartition.ext rfl ?_
  change p.map * mu h.choose = p.map * mu i
  rw [hk]

/-- One step: the splitting at a midpoint. -/
def SplitStep (p q : MarkedPartition) : Prop := ∃ m ∈ mids p.size p.map, q = splitAt m p

lemma splitAt_smul (b : thompson) (p : MarkedPartition) {m : ℚ} (hm : m ∈ mids p.size p.map) :
    b • splitAt m p = splitAt ((b : ℚ ≃o ℚ) m) (b • p) := by
  obtain ⟨i, h1, h2, rfl⟩ := mem_mids.mp hm
  have h3 : splitAt ((b : ℚ ≃o ℚ) (p.map ((i : ℚ) - 1 / 2))) (b • p) = (b • p).split h1 h2 :=
    splitAt_half (b • p) h1 h2
  rw [splitAt_half p h1 h2, h3]
  exact MarkedPartition.ext rfl (mul_assoc (b : ℚ ≃o ℚ) p.map (mu i)).symm

lemma breaks_splitAt (p : MarkedPartition) {m : ℚ} (hm : m ∈ mids p.size p.map) :
    breaks (splitAt m p).size (splitAt m p).map = insert m (breaks p.size p.map) := by
  obtain ⟨i, h1, h2, rfl⟩ := mem_mids.mp hm
  rw [splitAt_half p h1 h2]
  exact breaks_split p.map h1 h2

lemma mids_splitAt (p : MarkedPartition) {m k : ℚ} (hm : m ∈ mids p.size p.map)
    (hk : k ∈ mids p.size p.map) (hkm : k ≠ m) :
    k ∈ mids (splitAt m p).size (splitAt m p).map := by
  obtain ⟨i, h1, h2, rfl⟩ := mem_mids.mp hm
  rw [splitAt_half p h1 h2]
  exact mids_split hk hkm

lemma mids_notMem_breaks (p : MarkedPartition) {m : ℚ} (hm : m ∈ mids p.size p.map) :
    m ∉ breaks p.size p.map := by
  obtain ⟨i, _, _, rfl⟩ := mem_mids.mp hm
  intro hb
  obtain ⟨k, _, _, hk⟩ := mem_breaks.mp hb
  exact nat_ne_half k i (p.map.injective hk)

lemma splitAt_comm_of_lt (p : MarkedPartition) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hj2 : j ≤ p.size) :
    splitAt (p.map ((i : ℚ) - 1 / 2)) (splitAt (p.map ((j : ℚ) - 1 / 2)) p) =
      splitAt (p.map ((j : ℚ) - 1 / 2)) (splitAt (p.map ((i : ℚ) - 1 / 2)) p) := by
  have hj1 : 1 ≤ j := by omega
  have hi2 : i ≤ p.size := by omega
  have hj1' : 1 ≤ j + 1 := by omega
  have h3 : i ≤ (p.split hj1 hj2).size := hi2.trans (Nat.le_succ _)
  have h4 : j + 1 ≤ (p.split hi1 hi2).size := Nat.succ_le_succ hj2
  have e1 : (p.split hj1 hj2).map ((i : ℚ) - 1 / 2) = p.map ((i : ℚ) - 1 / 2) := by
    change (p.map * mu j) ((i : ℚ) - 1 / 2) = p.map ((i : ℚ) - 1 / 2)
    rw [RelIso.mul_apply, mu_half_lt hij]
  have e2 : (p.split hi1 hi2).map (((j + 1 : ℕ) : ℚ) - 1 / 2) = p.map ((j : ℚ) - 1 / 2) := by
    change (p.map * mu i) (((j + 1 : ℕ) : ℚ) - 1 / 2) = p.map ((j : ℚ) - 1 / 2)
    rw [RelIso.mul_apply, mu_half_succ hij]
  have s1 := splitAt_half (p.split hj1 hj2) hi1 h3
  have s2 := splitAt_half (p.split hi1 hi2) hj1' h4
  rw [e1] at s1
  rw [e2] at s2
  rw [splitAt_half p hj1 hj2, splitAt_half p hi1 hi2, s1, s2]
  refine MarkedPartition.ext rfl ?_
  change p.map * mu j * mu i = p.map * mu i * mu (j + 1)
  rw [mul_assoc, mul_assoc, mu_comm hij]

lemma splitAt_comm (p : MarkedPartition) {m k : ℚ} (hm : m ∈ mids p.size p.map)
    (hk : k ∈ mids p.size p.map) (hmk : m ≠ k) :
    splitAt m (splitAt k p) = splitAt k (splitAt m p) := by
  obtain ⟨i, hi1, hi2, rfl⟩ := mem_mids.mp hm
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_mids.mp hk
  rcases lt_trichotomy i j with h | h | h
  · exact splitAt_comm_of_lt p hi1 h hj2
  · subst h
    exact absurd rfl hmk
  · exact (splitAt_comm_of_lt p hj1 h hi2).symm

lemma exists_break_between (p : MarkedPartition) {m k : ℚ} (hm : m ∈ mids p.size p.map)
    (hk : k ∈ mids p.size p.map) (hmk : m < k) :
    ∃ x ∈ breaks p.size p.map, m < x ∧ x < k := by
  obtain ⟨i, hi1, hi2, rfl⟩ := mem_mids.mp hm
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_mids.mp hk
  have h1 : (i : ℚ) - 1 / 2 < (j : ℚ) - 1 / 2 := p.map.lt_iff_lt.mp hmk
  have h2 : (i : ℚ) < j := by linarith
  have h3 : i < j := by exact_mod_cast h2
  have h4 : (i : ℚ) + 1 ≤ j := by exact_mod_cast h3
  exact ⟨p.map (i : ℚ), mem_breaks.mpr ⟨i, hi1, by omega, rfl⟩,
    p.map.strictMono (by linarith), p.map.strictMono (by linarith)⟩

/-- (F4) Every break point can be removed. -/
lemma exists_merge (p : MarkedPartition) {k : ℚ} (hk : k ∈ breaks p.size p.map) :
    ∃ q : MarkedPartition, k ∈ mids q.size q.map ∧ splitAt k q = p := by
  obtain ⟨n, f, hp⟩ := p
  obtain ⟨i, hi1, hi2, rfl⟩ := mem_breaks.mp hk
  change i < n at hi2
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h2 : i ≤ n := by omega
  let q : MarkedPartition := ⟨n, f * (mu i)⁻¹, hp.merge hi1 h2⟩
  have hq : q.map ((i : ℚ) - 1 / 2) = f (i : ℚ) := by
    change (f * (mu i)⁻¹) ((i : ℚ) - 1 / 2) = f (i : ℚ)
    rw [RelIso.mul_apply, ← mu_nat_self, RelIso.inv_apply_self]
  refine ⟨q, mem_mids.mpr ⟨i, hi1, h2, hq⟩, ?_⟩
  have s1 : splitAt (f (i : ℚ)) q = q.split hi1 h2 := by
    rw [← hq]
    exact splitAt_half q hi1 h2
  exact s1.trans (MarkedPartition.ext rfl (inv_mul_cancel_right f (mu i)))

/-- (F4) A break point can be removed in one way only. -/
lemma splitAt_inj {k : ℚ} {p q : MarkedPartition} (hp : k ∈ mids p.size p.map)
    (hq : k ∈ mids q.size q.map) (h : splitAt k p = splitAt k q) : p = q := by
  obtain ⟨i, hi1, hi2, hik⟩ := mem_mids.mp hp
  obtain ⟨j, hj1, hj2, hjk⟩ := mem_mids.mp hq
  have s1 := splitAt_half p hi1 hi2
  have s2 := splitAt_half q hj1 hj2
  rw [hik] at s1
  rw [hjk] at s2
  rw [s1, s2] at h
  have hsize : p.size + 1 = q.size + 1 := congrArg MarkedPartition.size h
  have hmap : p.map * mu i = q.map * mu j := congrArg MarkedPartition.map h
  have h1 : (p.map * mu i) (i : ℚ) = k := by rw [RelIso.mul_apply, mu_nat_self, hik]
  have h2 : (p.map * mu i) (j : ℚ) = k := by rw [hmap, RelIso.mul_apply, mu_nat_self, hjk]
  have h3 : (i : ℚ) = j := (p.map * mu i).injective (h1.trans h2.symm)
  have hij : i = j := by exact_mod_cast h3
  subst hij
  exact MarkedPartition.ext (by omega) (mul_right_cancel hmap)

/-- Inside an interval of a partition there is no break point. -/
lemma no_break_inside (f : ℚ ≃o ℚ) {i a : ℕ} {y z : ℚ} (hy : (i : ℚ) - 1 < y) (hz : z < i)
    (h1 : f y < f (a : ℚ)) (h2 : f (a : ℚ) < f z) : False := by
  have h3 : (i : ℚ) - 1 < a := hy.trans (f.lt_iff_lt.mp h1)
  have h4 : (a : ℚ) < i := (f.lt_iff_lt.mp h2).trans hz
  have h5 : a < i := by exact_mod_cast h4
  have h6 : (a : ℚ) + 1 ≤ i := by exact_mod_cast h5
  linarith

lemma mids_of_splitAt (p : MarkedPartition) {k m : ℚ} (hk : k ∈ mids p.size p.map)
    (hm : m ∈ mids (splitAt k p).size (splitAt k p).map)
    (hx : ∃ x ∈ breaks p.size p.map, (m < x ∧ x < k) ∨ (k < x ∧ x < m)) :
    m ∈ mids p.size p.map := by
  obtain ⟨i, hi1, hi2, rfl⟩ := mem_mids.mp hk
  rw [splitAt_half p hi1 hi2] at hm
  obtain ⟨l, hl1, hl2, rfl⟩ := mem_mids.mp hm
  change l ≤ p.size + 1 at hl2
  change (p.map * mu i) ((l : ℚ) - 1 / 2) ∈ mids p.size p.map
  rcases lt_or_ge l i with hli | hli
  · rw [RelIso.mul_apply, mu_half_lt hli]
    exact mem_mids.mpr ⟨l, hl1, by omega, rfl⟩
  rcases lt_or_ge (i + 1) l with hli' | hli'
  · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [RelIso.mul_apply, mu_half_succ (by omega)]
    exact mem_mids.mpr ⟨l, by omega, by omega, rfl⟩
  · exfalso
    have c1 : (i : ℚ) ≤ l := by exact_mod_cast hli
    have c2 : (l : ℚ) ≤ (i : ℚ) + 1 := by exact_mod_cast hli'
    have hv : mu i ((l : ℚ) - 1 / 2) = ((l : ℚ) - 1 / 2 + i - 1) / 2 :=
      mu_mid (by linarith) (by linarith)
    obtain ⟨x, hx, hx'⟩ := hx
    obtain ⟨a, _, _, rfl⟩ := mem_breaks.mp hx
    change (p.map (mu i ((l : ℚ) - 1 / 2)) < p.map (a : ℚ) ∧
        p.map (a : ℚ) < p.map ((i : ℚ) - 1 / 2)) ∨
      (p.map ((i : ℚ) - 1 / 2) < p.map (a : ℚ) ∧
        p.map (a : ℚ) < p.map (mu i ((l : ℚ) - 1 / 2))) at hx'
    rw [hv] at hx'
    rcases hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact no_break_inside p.map (i := i) (by linarith) (by linarith) h1 h2
    · exact no_break_inside p.map (i := i) (by linarith) (by linarith) h1 h2

lemma Forest.steps {p : MarkedPartition} {N : ℕ} {e : ℚ ≃o ℚ} (he : Forest p.size N e) :
    ∀ hM : Marked N (p.map * e),
      Relation.ReflTransGen SplitStep p ⟨N, p.map * e, hM⟩ := by
  induction he with
  | refl =>
    intro hM
    have h1 : ∀ q : MarkedPartition, q = p → Relation.ReflTransGen SplitStep p q := by
      rintro q rfl
      exact Relation.ReflTransGen.refl
    exact h1 _ (MarkedPartition.ext rfl (mul_one p.map))
  | @split n e i h h1 h2 ih =>
    intro hM
    have hq : Marked n (p.map * e) := p.marked.refine h
    refine (ih hq).tail ⟨(p.map * e) ((i : ℚ) - 1 / 2), mem_mids.mpr ⟨i, h1, h2, rfl⟩, ?_⟩
    have s1 := splitAt_half ⟨n, p.map * e, hq⟩ h1 h2
    exact (MarkedPartition.ext rfl (mul_assoc p.map e (mu i)).symm).trans s1.symm

lemma exists_common (p q : MarkedPartition) : ∃ r, Relation.ReflTransGen SplitStep p r ∧
    Relation.ReflTransGen SplitStep q r := by
  obtain ⟨M, e, e', he, he', heq⟩ := p.marked.common q.marked
  have h1 : Marked M (p.map * e) := p.marked.refine he
  have h2 : Marked M (q.map * e') := q.marked.refine he'
  have h3 : (⟨M, p.map * e, h1⟩ : MarkedPartition) = ⟨M, q.map * e', h2⟩ :=
    MarkedPartition.ext rfl heq
  refine ⟨⟨M, p.map * e, h1⟩, he.steps h1, ?_⟩
  rw [h3]
  exact he'.steps h2

/-- Thompson's group F, the set of all break points and the marked partitions form an example of
`Marks`. -/
noncomputable def partitionMarks : Marks thompson omegaSet MarkedPartition where
  act := MulAction.toPermHom thompson MarkedPartition
  B p := breaks p.size p.map
  M p := mids p.size p.map
  s := splitAt
  free b p h := by
    have h1 : (b : ℚ ≃o ℚ) * p.map = p.map := congrArg MarkedPartition.map h
    exact Subtype.ext (mul_right_cancel (h1.trans (one_mul p.map).symm))
  orbit p q hc := by
    change (breaks p.size p.map).card = (breaks q.size q.map).card at hc
    rw [card_breaks, card_breaks] at hc
    have h1 := p.marked.pos
    have h2 := q.marked.pos
    have hs : p.size = q.size := by omega
    have h3 : Marked p.size q.map := by
      rw [hs]
      exact q.marked
    exact ⟨⟨q.map * p.map⁻¹, mem_thompson.mpr (p.marked.div h3)⟩,
      MarkedPartition.ext hs (inv_mul_cancel_right q.map p.map)⟩
  B_mem p _ hx := ⟨p.size, p.map, p.marked, hx⟩
  B_act b p x := by
    change (b : ℚ ≃o ℚ) x ∈ breaks p.size ((b : ℚ ≃o ℚ) * p.map) ↔ x ∈ breaks p.size p.map
    rw [breaks_mul]
    exact mem_image_iso _ _ _
  M_act b p x := by
    change (b : ℚ ≃o ℚ) x ∈ mids p.size ((b : ℚ ≃o ℚ) * p.map) ↔ x ∈ mids p.size p.map
    rw [mids_mul]
    exact mem_image_iso _ _ _
  s_act b p _ hm := splitAt_smul b p hm
  notMem p _ hm := mids_notMem_breaks p hm
  B_s p _ hm := breaks_splitAt p hm
  M_s p _ hm _ hk hkm := mids_splitAt p hm hk hkm
  comm p _ hm _ hk hmk := splitAt_comm p hm hk hmk
  between p _ hm _ hk hmk := exists_break_between p hm hk hmk
  merge p _ hk := exists_merge p hk
  merge_inj _ _ _ hp hq h := splitAt_inj hp hq h
  merge_M p _ hk _ hm hx := mids_of_splitAt p hk hm hx
  directed p q := exists_common p q
  cover E hE := by
    obtain ⟨n, h, hh, hsub⟩ := exists_breaks E hE
    exact ⟨⟨n, h, hh⟩, hsub⟩

end BieriCentre
