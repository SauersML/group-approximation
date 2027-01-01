/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Z3.RelayProbability
public import PercolationDecay.Scale.Bridge

/-!
# Arm events, their symmetries, independence and Harris
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
open OAI OAI.CriticalZ3

namespace PercolationDecay

/-- The sup distance. -/
def dist (x y : Vertex) : ℕ := univ.sup fun i => (x i - y i).natAbs

theorem dist_le_iff {x y : Vertex} {n : ℕ} :
    dist x y ≤ n ↔ ∀ i, (x i - y i).natAbs ≤ n := by
  simp [dist, Finset.sup_le_iff]

theorem le_dist (x y : Vertex) (i : Fin 3) : (x i - y i).natAbs ≤ dist x y :=
  le_sup (f := fun i => (x i - y i).natAbs) (mem_univ i)

theorem dist_self (x : Vertex) : dist x x = 0 :=
  Nat.le_zero.1 (dist_le_iff.2 fun i => by simp)

theorem dist_comm (x y : Vertex) : dist x y = dist y x := by
  unfold dist
  exact sup_congr rfl fun i _ => by omega

theorem dist_triangle (x y z : Vertex) : dist x z ≤ dist x y + dist y z := by
  refine dist_le_iff.2 fun i => ?_
  have := le_dist x y i
  have := le_dist y z i
  omega

theorem mem_cube_iff_dist {c x : Vertex} {n : ℕ} : x ∈ cube c n ↔ dist c x ≤ n := by
  rw [mem_cube, dist_le_iff]
  exact forall_congr' fun i => by omega

theorem mem_cubeBoundary_iff {c x : Vertex} {n : ℕ} :
    x ∈ cubeBoundary c n ↔ dist c x = n := by
  unfold cubeBoundary
  rw [Set.mem_ofPred_eq, mem_cube_iff_dist]
  constructor
  · rintro ⟨h1, i, hi⟩
    have := le_dist c x i
    omega
  · intro h
    refine ⟨h.le, ?_⟩
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty
      (fun i => (c i - x i).natAbs)
    refine ⟨i, ?_⟩
    have : (c i - x i).natAbs = n := by rw [← hi]; exact h
    omega

theorem dist_neighbor {x y : Vertex} (h : NearestNeighbor x y) : dist x y ≤ 1 := by
  refine dist_le_iff.2 fun j => ?_
  obtain ⟨i, h | h⟩ := h <;> have := congrFun h j <;> simp only [step] at this <;>
    split_ifs at this <;> omega

theorem bondOpen_neighbor {ω : BondConfig} {x y : Vertex} (h : BondOpen ω x y) :
    NearestNeighbor x y := by
  rcases h with ⟨i, h, _⟩ | ⟨i, h, _⟩
  · exact ⟨i, Or.inl h⟩
  · exact ⟨i, Or.inr h⟩

/-- `x` is joined to `F` inside the cube of radius `h` at `x`. -/
def reach (x : Vertex) (h : ℕ) (F : Set Vertex) : Set BondConfig :=
  bondSeedReaches x 0 h F

/-- `x` is joined to distance `n`. -/
def arm (x : Vertex) (n : ℕ) : Set BondConfig := reach x n (cubeBoundary x n)

theorem mem_reach {x : Vertex} {h : ℕ} {F : Set Vertex} {ω : BondConfig} :
    ω ∈ reach x h F ↔
      ∃ y ∈ F, Relation.ReflTransGen (Within (cube x h) (BondOpen ω)) x y := by
  have c0 : ∀ z, z ∈ cube x 0 ↔ z = x := by
    intro z
    rw [mem_cube]
    constructor
    · intro hz
      funext i
      have := hz i
      omega
    · rintro rfl i
      omega
  constructor
  · rintro ⟨z, hz, y, hy, c⟩
    rw [c0] at hz
    exact ⟨y, hy, hz ▸ c⟩
  · rintro ⟨y, hy, c⟩
    exact ⟨x, (c0 x).2 rfl, y, hy, c⟩

theorem connected_of_within {x y : Vertex} {D : Set Vertex} {ω : BondConfig}
    (h : Relation.ReflTransGen (Within D (BondOpen ω)) x y) : BondConnected ω x y :=
  Relation.ReflTransGen.mono (fun _ _ h => h.2.2) x y h

theorem arm_of_connected {ω : BondConfig} {x y : Vertex} {n : ℕ}
    (h : BondConnected ω x y) (hn : n ≤ dist x y) : ω ∈ arm x n := by
  have done : ∀ z, dist x z = n →
      Relation.ReflTransGen (Within (cube x n) (BondOpen ω)) x z → ω ∈ arm x n :=
    fun z hz c => mem_reach.2 ⟨z, mem_cubeBoundary_iff.2 hz, c⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact done x (by rw [dist_self, h0]) .refl
  have : ∀ z, BondConnected ω x z → ω ∈ arm x n ∨
      (Relation.ReflTransGen (Within (cube x n) (BondOpen ω)) x z ∧ dist x z < n) := by
    intro z hz
    induction hz with
    | refl => exact Or.inr ⟨.refl, by rw [dist_self]; exact h0⟩
    | @tail b c _ s ih =>
      rcases ih with ih | ⟨ih, hb⟩
      · exact Or.inl ih
      have hc : dist x c ≤ n := by
        have := dist_triangle x b c
        have := dist_neighbor (bondOpen_neighbor s)
        omega
      have s' : Relation.ReflTransGen (Within (cube x n) (BondOpen ω)) x c :=
        ih.tail ⟨mem_cube_iff_dist.2 hb.le, mem_cube_iff_dist.2 hc, s⟩
      rcases hc.eq_or_lt with hc | hc
      · exact Or.inl (done c hc s')
      · exact Or.inr ⟨s', hc⟩
  rcases this y h with h | ⟨_, h⟩
  · exact h
  · omega

theorem arm_antitone (x : Vertex) : Antitone (arm x) := by
  intro n m hnm ω h
  obtain ⟨y, hy, c⟩ := mem_reach.1 h
  rw [mem_cubeBoundary_iff] at hy
  exact arm_of_connected (connected_of_within c) (by omega)

/-- The probability of an event when all edges are open with probability `q`. -/
def Pr (q : Set.Icc (0 : ℝ) 1) (A : Set BondConfig) : ℝ :=
  (ProductCylinder.law (fun _ : Bond => q)).real A

/-- The finite set of edges that an event looks at. -/
def Det (J : Finset Bond) (A : Set BondConfig) : Prop :=
  ∀ ω ω', (∀ e ∈ J, ω' e = ω e) → (ω' ∈ A ↔ ω ∈ A)

def bonds (x : Vertex) (h : ℕ) : Finset Bond := internalBonds (cube x h) (cube_finite x h)

theorem det_reach (x : Vertex) (h : ℕ) (F : Set Vertex) : Det (bonds x h) (reach x h F) :=
  bondSeedReaches_determined x 0 h F

theorem Det.mono {J K : Finset Bond} {A : Set BondConfig} (h : Det J A) (hJK : J ⊆ K) :
    Det K A := fun ω ω' e => h ω ω' fun b hb => e b (hJK hb)

theorem Det.compl {J : Finset Bond} {A : Set BondConfig} (h : Det J A) : Det J Aᶜ :=
  fun ω ω' e => not_congr (h ω ω' e)

theorem Det.inter {J : Finset Bond} {A B : Set BondConfig} (h : Det J A) (h' : Det J B) :
    Det J (A ∩ B) := fun ω ω' e => and_congr (h ω ω' e) (h' ω ω' e)

theorem Det.union {J : Finset Bond} {A B : Set BondConfig} (h : Det J A) (h' : Det J B) :
    Det J (A ∪ B) := fun ω ω' e => or_congr (h ω ω' e) (h' ω ω' e)

theorem Det.iInter {ι : Type*} {J : Finset Bond} {A : ι → Set BondConfig}
    (h : ∀ i, Det J (A i)) : Det J (⋂ i, A i) := fun ω ω' e => by
  simp only [Set.mem_iInter]
  exact forall_congr' fun i => h i ω ω' e

theorem Det.measurable {J : Finset Bond} {A : Set BondConfig} (h : Det J A) :
    MeasurableSet A := ProductCylinder.measurableSet_determined J A h

theorem measurable_reach (x : Vertex) (h : ℕ) (F : Set Vertex) :
    MeasurableSet (reach x h F) := (det_reach x h F).measurable

theorem isUpper_reach (x : Vertex) (h : ℕ) (F : Set Vertex) : IsUpperSet (reach x h F) :=
  fun ω ω' le hω => by
    have := bondSeedReaches_mono x 0 h F le
    exact this hω

/-- Harris for finitely many decreasing events. -/
theorem harris_family {ι : Type} [Fintype ι] (q : Set.Icc (0 : ℝ) 1) (J : Finset Bond)
    (A : ι → Set BondConfig) (hA : ∀ i, Det J (A i)) (hm : ∀ i, IsLowerSet (A i)) :
    ∏ i, Pr q (A i) ≤ Pr q (⋂ i, A i) :=
  ProductCylinder.decreasing_forall J (fun _ => q) A hA
    fun i _ _ le h => hm i le h

theorem harris_two (q : Set.Icc (0 : ℝ) 1) (J : Finset Bond) {A B : Set BondConfig}
    (hA : Det J A) (hB : Det J B) (mA : IsLowerSet A) (mB : IsLowerSet B) :
    Pr q A * Pr q B ≤ Pr q (A ∩ B) := by
  have := harris_family q J (fun b : Bool => cond b A B)
    (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
  rw [Fintype.prod_bool] at this
  have e : (⋂ b : Bool, cond b A B) = A ∩ B := by
    rw [Set.inter_eq_iInter]
  rwa [e] at this

/-- A lattice automorphism. -/
structure Auto where
  v : Vertex ≃ Vertex
  b : Bond ≃ Bond
  open_map : ∀ (ω : BondConfig) (x y : Vertex),
    BondOpen (fun e => ω (b e)) x y ↔ BondOpen ω (v x) (v y)
  dist_map : ∀ x y, dist (v x) (v y) = dist x y

namespace Auto

def ofSigned (S : SignedSymmetry) : Auto where
  v := S.vertex
  b := S.bond
  open_map := S.bondOpen_map
  dist_map x y := by
    have key : ∀ i, (S.vertex x i - S.vertex y i).natAbs
        = (x (S.perm i) - y (S.perm i)).natAbs := by
      intro i
      have h := Box.abs_vertex_sub S x y i
      have := congrArg Int.natAbs h
      simpa [Int.natAbs_abs] using this
    refine le_antisymm (dist_le_iff.2 fun i => ?_) (dist_le_iff.2 fun i => ?_)
    · rw [key]; exact le_dist _ _ _
    · have := le_dist (S.vertex x) (S.vertex y) (S.perm.symm i)
      rwa [key, S.perm.apply_symm_apply] at this

def symm (α : Auto) : Auto where
  v := α.v.symm
  b := α.b.symm
  open_map ω x y := by
    have := α.open_map (fun e => ω (α.b.symm e)) (α.v.symm x) (α.v.symm y)
    simpa using this.symm
  dist_map x y := by
    have := α.dist_map (α.v.symm x) (α.v.symm y)
    simpa using this.symm

/-- First `α`, then `β`, on vertices. -/
def trans (α β : Auto) : Auto where
  v := α.v.trans β.v
  b := α.b.trans β.b
  open_map ω x y := by
    refine Iff.trans ?_ (β.open_map ω (α.v x) (α.v y))
    exact α.open_map (fun e => ω (β.b e)) x y
  dist_map x y := by
    simp only [Equiv.trans_apply, β.dist_map, α.dist_map]

/-- The configuration seen through `α`. -/
def pull (α : Auto) (ω : BondConfig) : BondConfig := fun e => ω (α.b e)

theorem cube_iff (α : Auto) (x a : Vertex) (h : ℕ) :
    a ∈ cube x h ↔ α.v a ∈ cube (α.v x) h := by
  rw [mem_cube_iff_dist, mem_cube_iff_dist, α.dist_map]

theorem pull_reach (α : Auto) (x : Vertex) (h : ℕ) (F : Set Vertex) :
    α.pull ⁻¹' reach x h F = reach (α.v x) h (α.v '' F) := by
  ext ω
  rw [Set.mem_preimage, mem_reach, mem_reach]
  constructor
  · rintro ⟨y, hy, c⟩
    refine ⟨α.v y, Set.mem_image_of_mem _ hy, c.lift α.v fun a b s => ?_⟩
    exact ⟨(α.cube_iff x a h).1 s.1, (α.cube_iff x b h).1 s.2.1,
      (α.open_map ω a b).1 s.2.2⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, c⟩
    refine ⟨y, hy, ?_⟩
    have := c.lift (p := Within (cube x h) (BondOpen (α.pull ω))) α.v.symm fun a b s => by
      refine ⟨?_, ?_, ?_⟩
      · rw [α.cube_iff x, α.v.apply_symm_apply]; exact s.1
      · rw [α.cube_iff x, α.v.apply_symm_apply]; exact s.2.1
      · change BondOpen (fun e => ω (α.b e)) _ _
        rw [α.open_map, α.v.apply_symm_apply, α.v.apply_symm_apply]
        exact s.2.2
    simpa [Function.onFun] using this

theorem pr_pull (α : Auto) (q : Set.Icc (0 : ℝ) 1) {A : Set BondConfig}
    (hA : MeasurableSet A) : Pr q (α.pull ⁻¹' A) = Pr q A := by
  unfold Pr
  rw [measureReal_def, measureReal_def]
  exact congrArg _ (ProductCylinder.reindex_probability α.b q A hA)

theorem det_pull (α : Auto) {J : Finset Bond} {A : Set BondConfig} (h : Det J A) :
    Det (J.image α.b) (α.pull ⁻¹' A) := fun _ _ e =>
  h _ _ fun _ hb => e _ (mem_image_of_mem _ hb)

theorem lower_pull (α : Auto) {A : Set BondConfig} (h : IsLowerSet A) :
    IsLowerSet (α.pull ⁻¹' A) := fun _ _ le hω => h (fun e => le (α.b e)) hω

theorem image_boundary (α : Auto) (x : Vertex) (n : ℕ) :
    α.v '' cubeBoundary x n = cubeBoundary (α.v x) n := by
  ext z
  rw [mem_cubeBoundary_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [α.dist_map]
    exact mem_cubeBoundary_iff.1 hy
  · intro h
    refine ⟨α.v.symm z, mem_cubeBoundary_iff.2 ?_, α.v.apply_symm_apply z⟩
    rw [← α.dist_map, α.v.apply_symm_apply]
    exact h

theorem pull_arm (α : Auto) (x : Vertex) (n : ℕ) :
    α.pull ⁻¹' arm x n = arm (α.v x) n := by
  rw [arm, pull_reach, image_boundary, arm]

end Auto

def translate (x : Vertex) : Auto := Auto.ofSigned ⟨1, fun _ => true, x⟩

theorem translate_zero (x : Vertex) : (translate x).v 0 = x := by
  funext i
  simp [translate, Auto.ofSigned, SignedSymmetry.vertex]

/-- The one-arm probability. -/
def arm_prob (q : Set.Icc (0 : ℝ) 1) (n : ℕ) : ℝ := Pr q (arm 0 n)

theorem pr_arm (q : Set.Icc (0 : ℝ) 1) (x : Vertex) (n : ℕ) :
    Pr q (arm x n) = arm_prob q n := by
  unfold arm_prob
  have := (translate x).pr_pull q (A := arm 0 n) (measurable_reach _ _ _)
  rwa [Auto.pull_arm, translate_zero] at this

theorem arm_prob_antitone (q : Set.Icc (0 : ℝ) 1) : Antitone (arm_prob q) :=
  fun _ _ h => measureReal_mono (arm_antitone 0 h)

theorem arm_prob_le_one (q : Set.Icc (0 : ℝ) 1) (n : ℕ) : arm_prob q n ≤ 1 :=
  measureReal_le_one

theorem pow_le_arm_prob (q : Set.Icc (0 : ℝ) 1) (n : ℕ) : (q : ℝ) ^ n ≤ arm_prob q n := by
  set J : Finset Bond := (range n).image fun i => (ray 0 i, 0) with hJ
  have card : J.card = n := by
    rw [hJ, card_image_of_injective, card_range]
    intro a b h
    exact ray_injective 0 (congrArg Prod.fst h)
  have sub : InfiniteConditioning.allValue J true ⊆ arm 0 n := by
    intro ω hω
    have conn : ∀ k ≤ n, BondConnected ω 0 (ray 0 k) := by
      intro k hk
      induction k with
      | zero => rw [ray_zero]; exact .refl
      | succ k ih =>
        refine (ih (by omega)).tail (Or.inl ⟨0, ray_succ 0 k, hω _ ?_⟩)
        exact mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩
    refine arm_of_connected (conn n le_rfl) ?_
    have := le_dist 0 (ray 0 n) 0
    simpa [ray] using this
  have := InfiniteConditioning.allValue_probability_constant (fun _ : Bond => q) J q
    (fun _ _ => rfl) true
  simp only [InfiniteConditioning.bitProbability, if_true, card] at this
  exact this.symm.le.trans (measureReal_mono sub)

theorem pr_arm_inter (q : Set.Icc (0 : ℝ) 1) {x y : Vertex} {n : ℕ} (h : 2 * n < dist x y) :
    Pr q (arm x n ∩ arm y n) = arm_prob q n ^ 2 := by
  have disj : Disjoint (bonds x n) (bonds y n) := by
    refine disjoint_left.2 fun e hx hy => ?_
    rw [bonds, mem_internalBonds] at hx hy
    have a := mem_cube_iff_dist.1 hx.1
    have b := mem_cube_iff_dist.1 hy.1
    have := dist_triangle x e.1 y
    rw [dist_comm e.1 y] at this
    omega
  have ind := InfiniteConditioning.indepSet_determined (fun _ : Bond => q) _ _ disj
    (arm x n) (arm y n)
    (fun ω ω' e => propext (det_reach x n _ ω ω' e))
    (fun ω ω' e => propext (det_reach y n _ ω ω' e))
  have := ind.measure_inter_eq_mul
  unfold Pr
  rw [measureReal_def, this, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    sq]
  exact congrArg₂ (· * ·) (pr_arm q x n) (pr_arm q y n)

end PercolationDecay
