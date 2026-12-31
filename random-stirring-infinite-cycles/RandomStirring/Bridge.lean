/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.PinTest
public import RandomStirring.Heisenberg.MeshPin

/-!
# From the layered discrete stirring to Poisson clocks

The ported pin bound (`OAI.Heisenberg.Bootstrap.mesh_pin_bound`, weight one) is about layers in
a cycle, each with one swap made with probability `δ / 2`. Here the coins of the layers are read
from the clocks, and the mesh goes to `0`.

The period is cut into `K` steps, each step into two halves. The two directions of an edge of the
cube read the two halves. When no two rings are within `1 / K`, the line of the layers only visits
points that the line of the stirring visits.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset Filter Topology
open Equiv (Perm)
open OAI.Heisenberg

namespace RandomStirring

/-! ### Marginals of independent coins -/

lemma sum_coinProb_comp {m n : ℕ} (w : Fin n → ℝ) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (Y : Finset (Fin m → Bool)) :
    ∑ η ∈ univ.filter (fun η : Fin n → Bool => η ∘ ι ∈ Y), coinProb w η
      = ∑ c ∈ Y, coinProb (w ∘ ι) c := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun η : Fin n → Bool => η ∘ ι) (t := Y)
    (fun η hη => (mem_filter.1 hη).2)]
  refine sum_congr rfl fun c hc => ?_
  set f : Fin n → Bool → ℝ := fun j b => if b then w j else 1 - w j with hf
  set A : Fin n → Finset Bool := fun j =>
    univ.filter fun b => ∀ i, ι i = j → b = c i with hA
  have fib : (univ.filter (fun η : Fin n → Bool => η ∘ ι ∈ Y)).filter (fun η => η ∘ ι = c)
      = Fintype.piFinset A := by
    ext η
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hA]
    constructor
    · rintro ⟨-, h⟩ j i rfl
      exact congrFun h i
    · intro h
      have e : η ∘ ι = c := funext fun i => h (ι i) i rfl
      exact ⟨e ▸ hc, e⟩
  rw [fib]
  have prodSum := Finset.prod_univ_sum A f
  have e1 : ∑ η ∈ Fintype.piFinset A, coinProb w η = ∏ j, ∑ b ∈ A j, f j b :=
    prodSum.symm
  have inside : ∀ i, ∑ b ∈ A (ι i), f (ι i) b = f (ι i) (c i) := by
    intro i
    have : A (ι i) = {c i} := by
      ext b
      simp only [hA, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h i rfl, fun h i' hi' => by rw [h, hι hi']⟩
    rw [this, sum_singleton]
  have outside : ∀ j, j ∉ univ.image ι → ∑ b ∈ A j, f j b = 1 := by
    intro j hj
    have : A j = univ := by
      refine filter_true_of_mem fun b _ i hi => ?_
      exact absurd (mem_image.2 ⟨i, mem_univ _, hi⟩) hj
    rw [this, Fintype.sum_bool]
    simp [hf]
  rw [e1, ← prod_subset (subset_univ (univ.image ι)) (fun j _ hj => outside j hj),
    prod_image fun a _ b _ h => hι h]
  exact prod_congr rfl fun i _ => inside i

/-! ### The grid of equal steps -/

noncomputable def evenGrid (M : ℕ) : Finset ℝ := (range M).image fun k : ℕ => (k : ℝ) / M

lemma evenGrid_strictMono {M : ℕ} (hM : 0 < M) :
    StrictMono fun k : Fin M => ((k.val : ℝ) / M) := by
  intro a b h
  have : (0 : ℝ) < M := by exact_mod_cast hM
  exact div_lt_div_of_pos_right (by exact_mod_cast h) this

lemma evenGrid_card {M : ℕ} (hM : 0 < M) : (evenGrid M).card = M := by
  unfold evenGrid
  rw [card_image_of_injective, card_range]
  intro a b h
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  exact_mod_cast (div_left_inj' this).1 h

lemma evenGrid_isGrid {M : ℕ} (hM : 0 < M) : IsGrid (evenGrid M) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨mem_image.2 ⟨0, mem_range.2 hM, by simp⟩, fun t ht => ?_⟩
  obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hMR]
  exact_mod_cast mem_range.1 hk

lemma pt_evenGrid {M : ℕ} (hM : 0 < M) {c : ℕ} (hc : c ≤ M) :
    pt (evenGrid M) c = (c : ℝ) / M := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have card := evenGrid_card hM
  rcases Nat.lt_or_eq_of_le hc with h | h
  swap
  · have e := pt_card (G := evenGrid M)
    rw [card] at e
    rw [h, e, div_self hMR]
  have mem : ∀ k : Fin M, ((k.val : ℝ) / M) ∈ evenGrid M := fun k =>
    mem_image.2 ⟨k.val, mem_range.2 k.isLt, rfl⟩
  have uniq := Finset.orderEmbOfFin_unique card mem (evenGrid_strictMono hM)
  unfold pt
  rw [dif_pos (by omega : c < (evenGrid M).card)]
  have := congrFun uniq ⟨c, h⟩
  refine Eq.trans ?_ this.symm
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl

/-! ### The bound in a cube -/

attribute [local irreducible] OAI.Heisenberg.LayeredExchange.coinWiring

set_option maxHeartbeats 2000000 in
/-- In every cube the line of the origin at time `0` misses the boundary with probability at most
`(5 / β) ^ (10 / 11)`, for all large `β`. -/
theorem cube_bound (d : ℕ) (hd : 3 ≤ d) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ β : ℝ, 5 * s₀ ≤ β →
    (5 / β) ^ ((10 : ℝ) / 11) < 1 / 4 ∧
    ∀ (N : ℕ) (h0 : (0 : Site d) ∈ box d N),
      (stirLaw d β).real {ω | Misses ω N (boundary d N) (⟨0, h0⟩, 0)}
        ≤ (5 / β) ^ ((10 : ℝ) / 11) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨s₀, hs₀, mesh⟩ := Bootstrap.mesh_pin_bound k (by omega) PUnit
    ((2 * (k + 1) : ℕ) : ℝ) le_rfl
  refine ⟨s₀, hs₀, fun β hβ => ?_⟩
  set s := β / 5 with hsdef
  have hss : s₀ ≤ s := by rw [hsdef]; linarith
  have hs : 0 < s := lt_of_lt_of_le hs₀ hss
  have hβ0 : 0 < β := by linarith
  obtain ⟨p, hp, pp, p4, bound⟩ := mesh s hss
  have pval : (5 / β) ^ ((10 : ℝ) / 11) = p := by
    rw [hp, hsdef, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [pval]
  refine ⟨p4, fun N h0 => ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have : {ω : Rings (k + 1) | Misses ω N (boundary (k + 1) N) (⟨0, h0⟩, 0)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      refine hω (⟨0, h0⟩, 0) ⟨⟨0, by simp [hN]⟩, by simp⟩ (Equiv.Perm.SameCycle.refl _ _)
    rw [this, measureReal_empty]
    exact pp.le
  set Λ := box (k + 1) N with hΛ
  set F := box (k + 1) (N - 1) with hF
  have memBox : ∀ (M : ℕ) (x : Site (k + 1)), x ∈ box (k + 1) M ↔ ∀ i, |x i| ≤ (M : ℤ) := by
    intro M x
    simp only [box, Fintype.mem_piFinset, mem_Icc, abs_le]
  have FΛ : F ⊆ Λ := by
    intro x hx
    rw [hF, memBox] at hx
    rw [hΛ, memBox]
    intro i
    have := hx i
    omega
  have near : ∀ z ∈ F, ∀ w, Geometry.Step z w → w ∈ Λ := by
    intro z hz w hw
    rw [hF, memBox] at hz
    rw [hΛ, memBox]
    intro i
    obtain ⟨j, hj, other⟩ := hw
    have zi := hz i
    rw [abs_le] at zi ⊢
    by_cases h : i = j
    · subst h
      rcases hj with hj | hj <;> omega
    · rw [other i h]
      omega
  -- the directed edges of the cube
  set D := SpatialFrame.Edges (B := PUnit) Geometry.Step Λ with hD
  set q := Fintype.card D with hq
  set edge : Fin q ≃ D := (Fintype.equivFin D).symm with hedge
  -- each directed edge reads one half of each step of the clock of one edge
  have orient : ∀ e : D, ∃ ko : BoxEdge (k + 1) N × Fin 2,
      (ko.2 = 0 ∧ e.val.1.1.val = ko.1.1.1.val ∧ e.val.2.1.val = edgeHead ko.1.edge) ∨
      (ko.2 = 1 ∧ e.val.2.1.val = ko.1.1.1.val ∧ e.val.1.1.val = edgeHead ko.1.edge) := by
    intro e
    obtain ⟨j, hj, other⟩ := e.property
    have up : ∀ x y : Site (k + 1), y j = x j + 1 → (∀ i, i ≠ j → y i = x i) →
        y = x + Pi.single j 1 := by
      intro x y h1 h2
      funext i
      by_cases h : i = j
      · subst h; simp [h1]
      · simp [h, h2 i h]
    rcases hj with hj | hj
    · have h := up _ _ hj other
      refine ⟨(⟨(e.val.1.1, j), ?_⟩, 0), Or.inl ⟨rfl, rfl, h⟩⟩
      show e.val.1.1.val + Pi.single j 1 ∈ box (k + 1) N
      rw [← h]; exact e.val.2.1.property
    · have h := up _ _ hj (fun i hi => (other i hi).symm)
      refine ⟨(⟨(e.val.2.1, j), ?_⟩, 1), Or.inr ⟨rfl, rfl, h⟩⟩
      show e.val.2.1.val + Pi.single j 1 ∈ box (k + 1) N
      rw [← h]; exact e.val.1.1.property
  choose φ hφ using orient
  have headne : ∀ b : BoxEdge (k + 1) N, edgeHead b.edge ≠ b.1.1.val := by
    intro b h
    have := congrFun h b.1.2
    simp [edgeHead, BoxEdge.edge] at this
  have φinj : Function.Injective φ := by
    intro e e' h
    have a := hφ e
    have b := hφ e'
    rw [h] at a
    have ext : e.val.1.1.val = e'.val.1.1.val → e.val.2.1.val = e'.val.2.1.val → e = e' := by
      intro h1 h2
      exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext h1) rfl)
        (Prod.ext (Subtype.ext h2) rfl))
    rcases a with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;> rcases b with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩
    · exact ext (a1.trans b1.symm) (a2.trans b2.symm)
    · exact absurd (a0.symm.trans b0) (by decide)
    · exact absurd (a0.symm.trans b0) (by decide)
    · exact ext (a2.trans b2.symm) (a1.trans b1.symm)
  have φsurj : ∀ (b : BoxEdge (k + 1) N) (o : Fin 2), ∃ e : D, φ e = (b, o) := by
    have card : Fintype.card D = Fintype.card (BoxEdge (k + 1) N × Fin 2) := by
      refine le_antisymm (Fintype.card_le_of_injective φ φinj) ?_
      have back : ∀ bo : BoxEdge (k + 1) N × Fin 2, ∃ e : D,
          (bo.2 = 0 ∧ e.val.1.1.val = bo.1.1.1.val ∧ e.val.2.1.val = edgeHead bo.1.edge) ∨
          (bo.2 = 1 ∧ e.val.2.1.val = bo.1.1.1.val ∧ e.val.1.1.val = edgeHead bo.1.edge) := by
        rintro ⟨b, o⟩
        set x : Λ := ⟨b.1.1.val, b.1.1.property⟩ with hx
        set y : Λ := ⟨edgeHead b.edge, b.2⟩ with hy
        have st : Geometry.Step x.val y.val := by
          refine ⟨b.1.2, Or.inl (by simp [hx, hy, edgeHead, BoxEdge.edge]), fun i hi => ?_⟩
          simp [hx, hy, edgeHead, BoxEdge.edge, hi]
        have st' : Geometry.Step y.val x.val := by
          obtain ⟨j, hj, o⟩ := st
          exact ⟨j, hj.symm, fun i hi => (o i hi).symm⟩
        fin_cases o
        · exact ⟨⟨((x, PUnit.unit), (y, PUnit.unit)), st⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨⟨((y, PUnit.unit), (x, PUnit.unit)), st'⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
      choose ψ hψ using back
      refine Fintype.card_le_of_injective ψ fun u v h => ?_
      have a := hψ u
      have b := hψ v
      rw [h] at a
      have key : u.1.1.1.val = v.1.1.1.val → edgeHead u.1.edge = edgeHead v.1.edge → u.1 = v.1 := by
        intro h1 h2
        have h3 : u.1.1.2 = v.1.1.2 := by
          by_contra hne
          have := congrFun h2 u.1.1.2
          simp [edgeHead, BoxEdge.edge, h1, hne] at this
        exact Subtype.ext (Prod.ext (Subtype.ext h1) h3)
      have no : u.1.1.1.val = edgeHead v.1.edge → edgeHead u.1.edge = v.1.1.1.val → False := by
        intro h1 h2
        have e := congrFun h1 v.1.1.2
        have e' := congrFun h2 v.1.1.2
        by_cases hc : v.1.1.2 = u.1.1.2
        · simp [edgeHead, BoxEdge.edge, ← hc] at e e'
          omega
        · simp [edgeHead, BoxEdge.edge, hc] at e e'
          omega
      rcases a with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;> rcases b with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩
      · exact Prod.ext (key (a1.symm.trans b1) (a2.symm.trans b2)) (a0.trans b0.symm)
      · exact (no (a1.symm.trans b2) (a2.symm.trans b1)).elim
      · exact (no (a1.symm.trans b2) (a2.symm.trans b1)).elim
      · exact Prod.ext (key (a1.symm.trans b1) (a2.symm.trans b2)) (a0.trans b0.symm)
    intro b o
    exact ((Fintype.bijective_iff_injective_and_card φ).2 ⟨φinj, card⟩).2 (b, o)
  have qpos : 0 < q := by
    have h1 : edgeHead ((0 : Site (k + 1)), (0 : Fin (k + 1))) ∈ box (k + 1) N := by
      rw [memBox]
      intro i
      simp only [edgeHead, zero_add, Pi.single_apply]
      split_ifs <;> simp <;> omega
    obtain ⟨e, -⟩ := φsurj ⟨(⟨0, h0⟩, 0), h1⟩ 0
    exact Fintype.card_pos_iff.2 ⟨e⟩
  have : NeZero q := ⟨qpos.ne'⟩
  have hmod : ∀ n, n % q < q := fun n => Nat.mod_lt _ qpos
  set a₀ : ℕ → SpatialFrame.Slots (B := PUnit) Λ := fun n => (edge ⟨n % q, hmod n⟩).val.1 with ha₀
  set b₀ : ℕ → SpatialFrame.Slots (B := PUnit) Λ := fun n => (edge ⟨n % q, hmod n⟩).val.2 with hb₀
  have ev := bound Λ F q edge a₀ b₀
    (fun j => by simp only [ha₀, Nat.mod_eq_of_lt j.isLt, Fin.eta])
    (fun j => by simp only [hb₀, Nat.mod_eq_of_lt j.isLt, Fin.eta])
  -- the mesh
  set x : ℕ → ℝ := fun K => β / (4 * K) with hx
  set r : ℕ → ℝ := fun K => 1 - Real.exp (-x K) with hr
  set δ : ℕ → ℝ := fun K => 2 * r K with hδ
  have x0 : Tendsto x atTop (𝓝 0) := by
    have : Tendsto (fun K : ℕ => (β / 4) / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine this.congr fun K => ?_
    rw [hx]; dsimp only; rw [div_div]
  have δ0 : Tendsto δ atTop (𝓝 0) := by
    have e := (Real.continuous_exp.tendsto _).comp x0.neg
    have := (e.const_sub 1).const_mul (2 : ℝ)
    simpa [hδ, hr, Function.comp_def] using this
  have main : ∀ᶠ K : ℕ in atTop,
      (stirLaw (k + 1) β).real {ω | Misses ω N (boundary (k + 1) N) (⟨0, h0⟩, 0)}
        ≤ p + (stirLaw (k + 1) β).real (Close (d := k + 1) N K) := by
    have big : ∀ᶠ K : ℕ in atTop, 18 ≤ K ∧ 5 * β ≤ (K : ℝ) := by
      refine (eventually_ge_atTop 18).and ?_
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
    filter_upwards [δ0.eventually ev, big] with K hK ⟨K18, Kβ⟩
    have Kpos : 0 < K := by omega
    have KR : (0 : ℝ) < K := by exact_mod_cast Kpos
    have xpos : 0 < x K := by rw [hx]; positivity
    have xsmall : x K ≤ 1 / 20 := by
      rw [hx]
      dsimp only
      rw [div_le_iff₀ (by positivity)]
      linarith
    have rpos : 0 < r K := by
      rw [hr]
      have := Real.exp_lt_one_iff.2 (neg_neg_of_pos xpos)
      dsimp only; linarith
    have r1 : r K ≤ 1 := by
      rw [hr]; dsimp only; linarith [Real.exp_pos (-x K)]
    have rlow : x K / (1 + x K) ≤ r K := by
      have h1 := Real.add_one_le_exp (x K)
      have h2 : Real.exp (-x K) ≤ 1 / (1 + x K) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have h3 : x K / (1 + x K) = 1 - 1 / (1 + x K) := by
        have : (1 + x K) ≠ 0 := by positivity
        field_simp
        ring
      rw [h3, hr]; dsimp only; linarith
    have δpos : 0 < δ K := by rw [hδ]; dsimp only; linarith
    have hNat : K * q - 1 + 1 = K * q := by
      have := Nat.mul_pos Kpos qpos
      omega
    have room : 2 * (⌊s / δ K⌋₊ + 1) * q ≤ K * q - 1 + 1 := by
      rw [hNat]
      refine Nat.mul_le_mul_right _ ?_
      have low : (9 / 4) * s ≤ (K : ℝ) * δ K := by
        have h1 : (K : ℝ) * (2 * (x K / (1 + x K))) ≤ (K : ℝ) * δ K := by
          refine mul_le_mul_of_nonneg_left ?_ KR.le
          rw [hδ]; dsimp only; linarith
        have h2 : (K : ℝ) * (2 * (x K / (1 + x K))) = (β / 2) / (1 + x K) := by
          have : (1 + x K) ≠ 0 := by positivity
          have e : (K : ℝ) * x K = β / 4 := by
            rw [hx]; dsimp only; field_simp
          field_simp
          linear_combination 4 * e
        refine le_trans ?_ (h2 ▸ h1)
        rw [le_div_iff₀ (by positivity), hsdef]
        nlinarith
      have fl : (⌊s / δ K⌋₊ : ℝ) ≤ s / δ K := Nat.floor_le (div_nonneg hs.le δpos.le)
      have sd : s / δ K ≤ (4 / 9) * K := by
        rw [div_le_iff₀ δpos]
        nlinarith
      have : (2 * (⌊s / δ K⌋₊ + 1) : ℝ) ≤ (K : ℝ) := by
        have : (18 : ℝ) ≤ K := by exact_mod_cast K18
        linarith
      exact_mod_cast this
    set n := K * q - 1 with hn
    set a : Fin (n + 1) → SpatialFrame.Slots (B := PUnit) Λ := fun j => a₀ (j.val % q) with ha
    set b : Fin (n + 1) → SpatialFrame.Slots (B := PUnit) Λ := fun j => b₀ (j.val % q) with hb
    set E : Set (Fin (n + 1) × SpatialFrame.Slots (B := PUnit) Λ) := {z | z.2.1.val ∉ F} with hE
    have originF : (0 : Site (k + 1)) ∈ F := by rw [hF, memBox]; simp
    set v0 : SpatialFrame.Slots (B := PUnit) Λ := (⟨0, FΛ originF⟩, PUnit.unit) with hv0
    set U : Finset (Fin (n + 1) × SpatialFrame.Slots (B := PUnit) Λ) := {(0, v0)} with hU
    have admissible : Exposure.cutAdmissible
        (fun v : SpatialFrame.Slots (B := PUnit) Λ => v.1.val) ((1 : ℝ) / 100)
        ((2 * (k + 1) : ℕ) : ℝ) U := by
      refine ⟨0, {v0}, by rw [hU]; ext x; simp, fun z h hh => ?_⟩
      have c1 : (({v0} : Finset (SpatialFrame.Slots (B := PUnit) Λ)).filter
          fun v => dist v.1.val z ≤ h).card ≤ 1 := (card_filter_le _ _).trans (card_singleton _).le
      refine (Nat.cast_le.2 c1).trans ?_
      rw [Nat.cast_one]
      refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_rpow (by linarith) (by norm_num))
      exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
    have disj : Disjoint E (U : Set (Fin (n + 1) × SpatialFrame.Slots (B := PUnit) Λ)) := by
      rw [hU, coe_singleton, Set.disjoint_singleton_right]
      exact fun h => h originF
    have disc := hK δpos n q qpos le_rfl (hNat ▸ Dvd.intro_left K rfl) a b
      (fun j _ => ⟨rfl, rfl⟩)
      (fun j hj => absurd hj (not_le.2 (hmod _)))
      (fun _ => r K) (fun _ => ⟨rpos.le, r1⟩)
      (fun _ _ => by rw [hδ]; dsimp only; ring)
      FΛ near room E (fun z hz => hz) U admissible disj
    -- the coins of the layers, read from the clocks
    set M := 2 * K with hM
    have Mpos : 0 < M := by omega
    set G := evenGrid M with hGdef
    have hG : IsGrid G := evenGrid_isGrid Mpos
    have Gcard : G.card = M := evenGrid_card Mpos
    have ptG : ∀ c ≤ M, pt G c = (c : ℝ) / M := fun c hc => pt_evenGrid Mpos hc
    have : NeZero G.card := ⟨by omega⟩
    have cellLt : ∀ (j : Fin (n + 1)) (o : Fin 2), 2 * (j.val / q) + o.val < G.card := by
      intro j o
      have hj : j.val < K * q := by have := j.isLt; omega
      have := (Nat.div_lt_iff_lt_mul qpos).2 hj
      have := o.isLt
      omega
    set slotOf : Fin (n + 1) → Slots (d := k + 1) N G := fun j =>
      (⟨2 * (j.val / q) + (φ (edge ⟨j.val % q, hmod _⟩)).2.val, cellLt j _⟩,
        (φ (edge ⟨j.val % q, hmod _⟩)).1) with hslot
    set ι : Fin (n + 1) → Fin (nSlots (d := k + 1) N G + 1) := fun j =>
      (Fintype.equivFin (Slots (d := k + 1) N G) (slotOf j)).castSucc with hι
    have ιinj : Function.Injective ι := by
      intro i j h
      have h' : slotOf i = slotOf j :=
        (Fintype.equivFin _).injective (Fin.castSucc_injective _ h)
      have h1 := congrArg (fun z => z.1.val) h'
      have h2 := congrArg Prod.snd h'
      simp only [hslot] at h1 h2
      have o1 := (φ (edge ⟨i.val % q, hmod _⟩)).2.isLt
      have o2 := (φ (edge ⟨j.val % q, hmod _⟩)).2.isLt
      have hdiv : i.val / q = j.val / q := by omega
      have ho : (φ (edge ⟨i.val % q, hmod _⟩)).2 = (φ (edge ⟨j.val % q, hmod _⟩)).2 :=
        Fin.ext (by omega)
      have he := edge.injective (φinj (Prod.ext h2 ho))
      have hm : i.val % q = j.val % q := congrArg Fin.val he
      apply Fin.ext
      rw [← Nat.div_add_mod i.val q, ← Nat.div_add_mod j.val q, hdiv, hm]
    set Y : Finset (Fin (n + 1) → Bool) := univ.filter (fun c => ∀ u ∈ U,
      ¬ Return.HasHit (LayeredExchange.coinWiring (finRotate (n + 1)) a b c) E u) with hY
    have weights : ∀ j, yw (d := k + 1) N G β (ι j) = r K := by
      intro j
      simp only [hι, yw, Fin.snoc_castSucc, slot, Equiv.symm_apply_apply, hr]
      have len : unif.real (cell G (slotOf j).1) = 1 / (M : ℝ) := by
        have lt : (slotOf j).1.val < M := by have := (slotOf j).1.isLt; omega
        unfold cell
        rw [ptG _ lt.le, ptG _ lt]
        have MR : (0 : ℝ) < M := by exact_mod_cast Mpos
        rw [unif_Ioc (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) MR.le)
          (by rw [div_le_one MR]; exact_mod_cast lt)]
        push_cast
        ring
      rw [len, Real.coe_toNNReal _ (by positivity), hx, hM]
      congr 2
      push_cast
      field_simp
      ring
    have dens : ∀ c, Pin.pinDensity (LayeredExchange.layerWeight (fun _ : Fin (n + 1) => r K))
        (LayeredExchange.coinWiring (finRotate (n + 1)) a b) E c
          = coinProb (fun _ => r K) c := by
      intro c
      have one : ∑ c, LayeredExchange.layerWeight (fun _ : Fin (n + 1) => r K) c = 1 := by
        have := LayeredExchange.layerWeight_sum (fun _ : Fin (n + 1) => r K)
        convert this using 2
      unfold Pin.pinDensity Pin.pinPartition
      simp only [one_pow, mul_one]
      rw [one, div_one]
      rfl
    have discrete : ∑ c ∈ Y, coinProb (fun _ => r K) c ≤ p := by
      have hcard : U.card = 1 := by rw [hU, card_singleton]
      rw [hcard, pow_one] at disc
      refine le_trans (le_of_eq ?_) disc
      rw [hY, sum_filter]
      refine Finset.sum_congr (by ext; simp) (fun c _ => ?_)
      have e := dens c
      split_ifs <;> first | rfl | (convert e.symm using 3) | contradiction
    -- a line that misses in the stirring misses in the layers
    have sub : {ω : Rings (k + 1) | Misses ω N (boundary (k + 1) N) (⟨0, h0⟩, 0)}
        ⊆ {ω | coins N G ω ∘ ι ∈ Y} ∪ Close (d := k + 1) N K := by
      intro ω miss
      by_cases apart : Apart ω N (1 / K)
      swap
      · exact Or.inr apart
      left
      set c := coins N G ω ∘ ι with hc
      show c ∈ Y
      rw [hY, mem_filter]
      refine ⟨mem_univ _, fun u hu => ?_⟩
      rw [hU, mem_singleton] at hu
      subst hu
      rintro ⟨m, hm⟩
      set π := LayeredExchange.coinWiring (finRotate (n + 1)) a b c with hπ
      have MR : (0 : ℝ) < M := by exact_mod_cast Mpos
      set t : ℕ → ℝ := fun i => (i : ℝ) / K with ht
      have δK : (0 : ℝ) ≤ 1 / K := by positivity
      have cval : ∀ j : Fin (n + 1), c j = true ↔
          ω (slotOf j).2.edge ∈ Occ (cell G (slotOf j).1) := by
        intro j
        simp only [hc, Function.comp_apply, hι, coins, Fin.snoc_castSucc, slot,
          Equiv.symm_apply_apply, decide_eq_true_eq]
      -- the cells of step `i`
      have inStep : ∀ (i : ℕ) (o : Fin 2) (u : ℝ), i < K → u ∈ cell G (2 * i + o.val) →
          t i < u ∧ u ≤ t (i + 1) := by
        intro i o u hi hu
        have lt : 2 * i + o.val < M := by have := o.isLt; omega
        unfold cell at hu
        rw [ptG _ lt.le, ptG _ lt] at hu
        obtain ⟨h1, h2⟩ := hu
        have o2 : (o.val : ℝ) ≤ 1 := by exact_mod_cast (by have := o.isLt; omega : o.val ≤ 1)
        have o0 : (0 : ℝ) ≤ o.val := Nat.cast_nonneg _
        have KM : (M : ℝ) = 2 * K := by rw [hM]; push_cast; ring
        constructor
        · refine lt_of_le_of_lt ?_ h1
          rw [ht]; dsimp only
          rw [div_le_div_iff₀ KR MR, KM]
          push_cast
          nlinarith
        · refine h2.trans ?_
          rw [ht]; dsimp only
          rw [div_le_div_iff₀ MR KR, KM]
          push_cast
          nlinarith
      have tstep : ∀ i, t (i + 1) - t i = 1 / K := by
        intro i; rw [ht]; dsimp only; push_cast; ring
      -- at most one ring in a step
      have only : ∀ (i : ℕ) (s s' : Σ _ : BoxEdge (k + 1) N, ℕ),
          s.2 < (ω s.1.edge).1 → s'.2 < (ω s'.1.edge).1 →
          t i < ringTime ω s → ringTime ω s ≤ t (i + 1) →
          t i < ringTime ω s' → ringTime ω s' ≤ t (i + 1) → s = s' := by
        intro i s s' hs hs' h1 h2 h3 h4
        have : |(ω s.1.edge).2 s.2 - (ω s'.1.edge).2 s'.2| ≤ 1 / K := by
          rw [abs_le]
          have := tstep i
          unfold ringTime at h1 h2 h3 h4
          constructor <;> linarith
        obtain ⟨e1, e2⟩ := apart.2 s.1 s.2 hs s'.1 s'.2 hs' this
        exact Sigma.ext e1 (heq_of_eq e2)
      -- the index of layer `j` of step `i`
      have idx : ∀ i j : ℕ, i < K → j < q → i * q + j < n + 1 := by
        intro i j hi hj
        have : (i + 1) * q ≤ K * q := Nat.mul_le_mul_right _ hi
        rw [add_mul, one_mul] at this
        omega
      have idiv : ∀ i j : ℕ, j < q → (i * q + j) / q = i ∧ (i * q + j) % q = j := by
        intro i j hj
        constructor
        · rw [add_comm, Nat.add_mul_div_right _ _ qpos, Nat.div_eq_of_lt hj, zero_add]
        · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      -- the positions of the layered line
      have visit : ∀ m : ℕ, ∃ (P : ℕ) (u : ℝ) (v : Box (k + 1) N), u ∈ Set.Icc (0 : ℝ) 1 ∧
          v = flow ω N u ((flow ω N 1 ^ P) ⟨0, h0⟩) ∧
          ((π ^ m) (0, v0)).2.1.val = v.val := by
        set st : ℕ → Fin (n + 1) × SpatialFrame.Slots (B := PUnit) Λ := fun m => (π ^ m) (0, v0) with hst
        have stsucc : ∀ m (h : m % (n + 1) < n + 1) (w : SpatialFrame.Slots (B := PUnit) Λ),
            st m = (⟨m % (n + 1), h⟩, w) →
            st (m + 1) = (finRotate (n + 1) ⟨m % (n + 1), h⟩,
              (if c ⟨m % (n + 1), h⟩ then
                Equiv.swap (a ⟨m % (n + 1), h⟩) (b ⟨m % (n + 1), h⟩) else 1) w) := by
          intro m h w e
          simp only [hst] at e ⊢
          rw [pow_succ', Perm.mul_apply, e]
          simp only [hπ, LayeredExchange.coinWiring]
          refine Prod.ext rfl ?_
          by_cases hc : c ⟨m % (n + 1), h⟩ = true <;>
            simp [hc, Equiv.swap_apply_def] <;> split_ifs <;> simp_all
        have rot : ∀ m (h : m % (n + 1) < n + 1),
            finRotate (n + 1) ⟨m % (n + 1), h⟩ = ⟨(m + 1) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ := by
          intro m h
          rw [finRotate_apply]
          apply Fin.ext
          simp [Fin.val_add, Nat.add_mod]
        have first : ∀ m, (st m).1.val = m % (n + 1) := by
          intro m
          induction m with
          | zero => simp [hst]
          | succ m ih =>
            have e : st m = (⟨m % (n + 1), Nat.mod_lt _ n.succ_pos⟩, (st m).2) :=
              Prod.ext (Fin.ext ih) rfl
            rw [stsucc m (Nat.mod_lt _ n.succ_pos) _ e, rot]
        set pos : ℕ → Box (k + 1) N := fun m => ⟨(st m).2.1.val, (st m).2.1.property⟩ with hpos
        -- one step of the clock
        have block : ∀ P i, i < K → ∀ z : Box (k + 1) N,
            z = (flow ω N 1 ^ P) ⟨0, h0⟩ →
            pos (P * (n + 1) + i * q) = flow ω N (t i) z →
            (∀ j ≤ q, ∃ u ∈ Set.Icc (0 : ℝ) 1, pos (P * (n + 1) + i * q + j) = flow ω N u z) ∧
            pos (P * (n + 1) + (i + 1) * q) = flow ω N (t (i + 1)) z := by
          intro P i hi z _ start
          have t01 : ∀ i ≤ K, t i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i hi
            rw [ht]
            exact ⟨by positivity, (div_le_one KR).2 (by exact_mod_cast hi)⟩
          have tle : t i ≤ t (i + 1) := by
            have := tstep i; linarith
          set base := P * (n + 1) + i * q with hbase
          have modb : ∀ j < q, (base + j) % (n + 1) = i * q + j := by
            intro j hj
            rw [hbase, add_assoc, add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (idx i j hi hj)]
          have inv : ∀ j ≤ q,
              ((∀ j' < j, ∀ h : i * q + j' < n + 1, c ⟨i * q + j', h⟩ = false) ∧
                  pos (base + j) = flow ω N (t i) z) ∨
              ((∃ j' < j, ∃ h : i * q + j' < n + 1, c ⟨i * q + j', h⟩ = true) ∧
                  pos (base + j) = flow ω N (t (i + 1)) z) := by
            intro j
            induction j with
            | zero => exact fun _ => Or.inl ⟨fun j' h => absurd h (by omega), start⟩
            | succ j ih =>
              intro hj
              have jq : j < q := by omega
              have J := idx i j hi jq
              have hmodlt : (base + j) % (n + 1) < n + 1 := Nat.mod_lt _ n.succ_pos
              have jfin : (⟨(base + j) % (n + 1), hmodlt⟩ : Fin (n + 1)) = ⟨i * q + j, J⟩ :=
                Fin.ext (modb j jq)
              have e : st (base + j)
                  = (⟨(base + j) % (n + 1), hmodlt⟩, (st (base + j)).2) :=
                Prod.ext (Fin.ext (first _)) rfl
              have next := stsucc (base + j) hmodlt _ e
              rw [jfin] at next
              cases hcj : c ⟨i * q + j, J⟩ with
              | false =>
                have same : pos (base + (j + 1)) = pos (base + j) := by
                  refine Subtype.ext ?_
                  simp only [hpos, ← add_assoc]
                  rw [next, hcj]
                  rfl
                rcases ih (by omega) with ⟨h1, h2⟩ | ⟨⟨j', hj', w⟩, h2⟩
                · refine Or.inl ⟨fun j' h h' => ?_, same.trans h2⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
                  · exact h1 j' h h'
                  · subst h; exact hcj
                · exact Or.inr ⟨⟨j', by omega, w⟩, same.trans h2⟩
              | true =>
                have occ := (cval _).1 hcj
                obtain ⟨ri, hri, hcell⟩ := occ
                set e0 := edge ⟨j, jq⟩ with he0
                have sl : (slotOf ⟨i * q + j, J⟩).2 = (φ e0).1 ∧
                    (slotOf ⟨i * q + j, J⟩).1.val = 2 * i + (φ e0).2.val := by
                  have hm : (⟨(i * q + j) % q, hmod _⟩ : Fin q) = ⟨j, jq⟩ :=
                    Fin.ext (idiv i j jq).2
                  simp only [hslot, hm, (idiv i j jq).1, he0, and_self]
                rw [sl.1] at hri hcell
                rw [sl.2] at hcell
                set ring : Σ _ : BoxEdge (k + 1) N, ℕ := ⟨(φ e0).1, ri⟩ with hring
                have inside := inStep i (φ e0).2 (ringTime ω ring) hi hcell
                have nofire : ∀ j' < j, ∀ h : i * q + j' < n + 1, c ⟨i * q + j', h⟩ = false := by
                  intro j' hj' h
                  by_contra hne
                  rw [Bool.not_eq_false] at hne
                  obtain ⟨ri', hri', hcell'⟩ := (cval _).1 hne
                  have jq' : j' < q := by omega
                  set e1 := edge ⟨j', jq'⟩ with he1
                  have sl' : (slotOf ⟨i * q + j', h⟩).2 = (φ e1).1 ∧
                      (slotOf ⟨i * q + j', h⟩).1.val = 2 * i + (φ e1).2.val := by
                    have hm : (⟨(i * q + j') % q, hmod _⟩ : Fin q) = ⟨j', jq'⟩ :=
                      Fin.ext (idiv i j' jq').2
                    simp only [hslot, hm, (idiv i j' jq').1, he1, and_self]
                  rw [sl'.1] at hri' hcell'
                  rw [sl'.2] at hcell'
                  set ring' : Σ _ : BoxEdge (k + 1) N, ℕ := ⟨(φ e1).1, ri'⟩ with hring'
                  have inside' := inStep i (φ e1).2 (ringTime ω ring') hi hcell'
                  have eq := only i ring' ring hri' hri inside'.1 inside'.2 inside.1 inside.2
                  have eb : (φ e1).1 = (φ e0).1 := congrArg Sigma.fst eq
                  have eo : (φ e1).2 = (φ e0).2 := by
                    have et : ringTime ω ring' = ringTime ω ring := congrArg (ringTime ω) eq
                    by_contra hne'
                    have dj := disjoint_cells hG
                    have lt1 : 2 * i + (φ e1).2.val < G.card := by
                      have := (φ e1).2.isLt; omega
                    have lt0 : 2 * i + (φ e0).2.val < G.card := by
                      have := (φ e0).2.isLt; omega
                    have ne : (⟨_, lt1⟩ : Fin G.card) ≠ ⟨_, lt0⟩ := by
                      intro h
                      exact hne' (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
                    exact Set.disjoint_left.1 (dj ne) hcell' (by
                      change ringTime ω ring' ∈ cell G (2 * i + (φ e0).2.val)
                      rw [et]; exact hcell)
                  have := edge.injective (φinj (Prod.ext eb eo))
                  have := congrArg Fin.val this
                  simp only at this
                  omega
                rcases ih (by omega) with ⟨-, h2⟩ | ⟨⟨j', hj', h', w⟩, -⟩
                swap
                · rw [nofire j' hj' h'] at w
                  exact absurd w (by decide)
                refine Or.inr ⟨⟨j, by omega, J, hcj⟩, ?_⟩
                have step : flow ω N (t (i + 1)) = (φ e0).1.swap * flow ω N (t i) :=
                  flow_add_ring ω apart δK tle ring hri inside.1 inside.2 (fun s hs hlt =>
                    only i s ring (mem_boxRings.1 hs).1 hri hlt (mem_boxRings.1 hs).2.2
                      inside.1 inside.2)
                rw [step, Perm.mul_apply, ← h2]
                have av : a ⟨i * q + j, J⟩ = e0.val.1 := by
                  simp only [ha, ha₀, (idiv i j jq).2, Nat.mod_eq_of_lt jq, he0]
                have bv : b ⟨i * q + j, J⟩ = e0.val.2 := by
                  simp only [hb, hb₀, (idiv i j jq).2, Nat.mod_eq_of_lt jq, he0]
                have now : (st (base + (j + 1))).2
                    = Equiv.swap e0.val.1 e0.val.2 (st (base + j)).2 := by
                  rw [← add_assoc, next, hcj, av, bv]
                  rfl
                refine Subtype.ext ?_
                have key : ∀ (w : SpatialFrame.Slots (B := PUnit) Λ) (z' : Box (k + 1) N),
                    w.1.val = z'.val →
                    (Equiv.swap e0.val.1 e0.val.2 w).1.val = ((φ e0).1.swap z').val := by
                  intro w z' hw
                  have finj : Function.Injective
                      (fun v : SpatialFrame.Slots (B := PUnit) Λ => v.1.val) :=
                    fun u v h => Prod.ext (Subtype.ext h) rfl
                  have l := finj.swap_apply e0.val.1 e0.val.2 w
                  have rr := (Subtype.val_injective (p := fun y => y ∈ box (k + 1) N)).swap_apply
                    (φ e0).1.1.1 ⟨edgeHead (φ e0).1.edge, (φ e0).1.2⟩ z'
                  have mid : Equiv.swap e0.val.1.1.val e0.val.2.1.val w.1.val
                      = Equiv.swap (φ e0).1.1.1.val (edgeHead (φ e0).1.edge) z'.val := by
                    rcases hφ e0 with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
                    · rw [h1, h2, hw]
                    · rw [h1, h2, hw, Equiv.swap_comm]
                  unfold BoxEdge.swap
                  convert l.trans (mid.trans rr.symm) using 4
                show (st (base + (j + 1))).2.1.val = _
                rw [now]
                exact key _ _ rfl
          have positions : ∀ j ≤ q, ∃ u ∈ Set.Icc (0 : ℝ) 1, pos (base + j) = flow ω N u z := by
            intro j hj
            rcases inv j hj with ⟨-, h⟩ | ⟨-, h⟩
            · exact ⟨t i, t01 i hi.le, h⟩
            · exact ⟨t (i + 1), t01 (i + 1) hi, h⟩
          refine ⟨positions, ?_⟩
          have e : P * (n + 1) + (i + 1) * q = base + q := by
            rw [hbase, add_mul, one_mul, add_assoc]
          rw [e]
          rcases inv q le_rfl with ⟨none, h⟩ | ⟨-, h⟩
          swap
          · exact h
          rw [h, flow_no_ring ω tle]
          intro s hs
          obtain ⟨s1, s2, s3⟩ := mem_boxRings.1 hs
          by_contra hlt
          rw [not_le] at hlt
          -- a ring in this step would fire one of the two directions of its edge
          have half : ∃ o : Fin 2, ringTime ω s ∈ cell G (2 * i + o.val) := by
            have lt0 : 2 * i < M := by omega
            have lt1 : 2 * i + 1 < M := by omega
            have KM : (M : ℝ) = 2 * K := by rw [hM]; push_cast; ring
            have e0 : pt G (2 * i) = t i := by
              rw [ptG _ lt0.le, ht, KM]
              push_cast; field_simp
            have e2 : pt G (2 * i + 1 + 1) = t (i + 1) := by
              rw [ptG _ (by omega), ht, KM]
              push_cast; field_simp; ring
            by_cases h : ringTime ω s ≤ pt G (2 * i + 1)
            · exact ⟨0, by show pt G (2 * i) < _; rw [e0]; exact hlt, h⟩
            · exact ⟨1, not_le.1 h, by
                show ringTime ω s ≤ pt G (2 * i + 1 + 1)
                rw [e2]; exact s3⟩
          obtain ⟨o, ho⟩ := half
          obtain ⟨e1, he1⟩ := φsurj s.1 o
          set j := (edge.symm e1).val with hj
          have jq : j < q := (edge.symm e1).isLt
          have J := idx i j hi jq
          have hm : (⟨(i * q + j) % q, hmod _⟩ : Fin q) = edge.symm e1 :=
            Fin.ext (idiv i j jq).2
          have fire : c ⟨i * q + j, J⟩ = true := by
            rw [cval]
            have sl : (slotOf ⟨i * q + j, J⟩).2 = s.1 ∧
                (slotOf ⟨i * q + j, J⟩).1.val = 2 * i + o.val := by
              simp only [hslot, hm, Equiv.apply_symm_apply, he1, (idiv i j jq).1, and_self]
            rw [sl.1, sl.2]
            exact ⟨s.2, s1, ho⟩
          rw [none j jq J] at fire
          exact absurd fire (by decide)
        -- all steps of all periods
        have tK : t K = 1 := by rw [ht]; exact div_self KR.ne'
        have t0 : t 0 = 0 := by rw [ht]; simp
        have period : ∀ P i, i ≤ K → pos (P * (n + 1)) = (flow ω N 1 ^ P) ⟨0, h0⟩ →
            pos (P * (n + 1) + i * q) = flow ω N (t i) ((flow ω N 1 ^ P) ⟨0, h0⟩) := by
          intro P i
          induction i with
          | zero =>
            intro _ h
            rw [zero_mul, add_zero, t0, flow_zero, Perm.one_apply]
            exact h
          | succ i ih =>
            intro hi h
            exact (block P i (by omega) _ rfl (ih (by omega) h)).2
        have starts : ∀ P, pos (P * (n + 1)) = (flow ω N 1 ^ P) ⟨0, h0⟩ := by
          intro P
          induction P with
          | zero =>
            refine Subtype.ext ?_
            simp [hpos, hst, hv0]
          | succ P ih =>
            have h := period P K le_rfl ih
            rw [tK, ← hNat, ← Perm.mul_apply, ← pow_succ'] at h
            rw [add_mul, one_mul]
            exact h
        intro m
        set P := m / (n + 1) with hP
        set l := m % (n + 1) with hl
        set i := l / q with hi
        set j := l % q with hj
        have lK : l < K * q := by
          have hn1 : n + 1 = K * q := hNat
          rw [← hn1]
          exact Nat.mod_lt m n.succ_pos
        have iK : i < K := (Nat.div_lt_iff_lt_mul qpos).2 lK
        have split : m = P * (n + 1) + i * q + j := by
          have h1 : P * (n + 1) + l = m := by
            rw [mul_comm]; exact Nat.div_add_mod m (n + 1)
          have h2 : i * q + j = l := by
            rw [mul_comm]; exact Nat.div_add_mod l q
          omega
        obtain ⟨u, hu, e⟩ := (block P i iK _ rfl (period P i iK.le (starts P))).1 j
          (hmod _).le
        refine ⟨P, u, pos m, hu, ?_, rfl⟩
        conv_lhs => rw [split]
        exact e
      obtain ⟨P, u, v, hu, hv, hmv⟩ := visit m
      have out : v.val ∉ F := by rw [← hmv]; exact hm
      have bd : (v, u) ∈ boundary (k + 1) N := by
        refine ⟨?_, hu⟩
        by_contra hne
        push Not at hne
        apply out
        rw [hF, memBox]
        intro i
        have h1 := (memBox N v.val).1 v.property i
        have h2 := hne i
        rcases abs_cases (v.val i) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h1 h2 ⊢ <;> omega
      refine miss (v, u) bd ?_
      have l0 : label ω N (⟨0, h0⟩, 0) = ⟨0, h0⟩ := by
        unfold label
        rw [flow_zero]
        rfl
      have l1 : label ω N (v, u) = (flow ω N 1 ^ P) ⟨0, h0⟩ := by
        unfold label
        dsimp only
        rw [hv]
        exact Equiv.symm_apply_apply _ _
      rw [l0, l1]
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have : IsProbabilityMeasure (stirLaw (k + 1) β) := by
      unfold stirLaw; infer_instance
    -- the probabilities
    have prob : (stirLaw (k + 1) β).real {ω | coins N G ω ∘ ι ∈ Y} ≤ p := by
      set Z := univ.filter (fun η : Fin (nSlots (d := k + 1) N G + 1) → Bool => η ∘ ι ∈ Y)
        with hZ
      have cover : {ω : Rings (k + 1) | coins N G ω ∘ ι ∈ Y}
          ⊆ ⋃ η ∈ Z, {ω | coins N G ω = η} := by
        intro ω hω
        simp only [Set.mem_iUnion]
        exact ⟨coins N G ω, mem_filter.2 ⟨mem_univ _, hω⟩, rfl⟩
      have each : ∀ η ∈ Z, (stirLaw (k + 1) β).real {ω | coins N G ω = η}
          ≤ coinProb (yw N G β) η := by
        intro η _
        rcases law_coins hG β η with h | h
        · exact h.le
        have : {ω : Rings (k + 1) | coins N G ω = η} = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
          have := congrFun (show coins N G ω = η from hω) (Fin.last _)
          rw [h] at this
          simp [coins] at this
        rw [this, measureReal_empty]
        exact prod_nonneg fun j _ => by
          have := yw_mem (d := k + 1) N G β j
          split_ifs
          exacts [this.1, by linarith [this.2]]
      calc (stirLaw (k + 1) β).real {ω | coins N G ω ∘ ι ∈ Y}
          ≤ (stirLaw (k + 1) β).real (⋃ η ∈ Z, {ω | coins N G ω = η}) := measureReal_mono cover (measure_ne_top _ _)
        _ ≤ ∑ η ∈ Z, (stirLaw (k + 1) β).real {ω | coins N G ω = η} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ η ∈ Z, coinProb (yw N G β) η := sum_le_sum each
        _ = ∑ c ∈ Y, coinProb (yw N G β ∘ ι) c := sum_coinProb_comp _ ι ιinj Y
        _ = ∑ c ∈ Y, coinProb (fun _ => r K) c := by
            rw [show yw (d := k + 1) N G β ∘ ι = fun _ => r K from funext weights]
        _ ≤ p := discrete
    calc (stirLaw (k + 1) β).real {ω | Misses ω N (boundary (k + 1) N) (⟨0, h0⟩, 0)}
        ≤ (stirLaw (k + 1) β).real
            ({ω | coins N G ω ∘ ι ∈ Y} ∪ Close (d := k + 1) N K) := measureReal_mono sub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ p + _ := add_le_add prob le_rfl
  have lim := (tendsto_close (d := k + 1) N β).const_add p
  rw [add_zero] at lim
  exact ge_of_tendsto lim main

end RandomStirring
