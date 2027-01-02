/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Planes
public import SmoothAsphericalDimFour.Geometry.PlanePolytope

/-!
# The planes of the squared lattice, for all simplices

`lem:planes` for every simplex of the lattice with all unit squares cut from their centres, and with it
the data `PlaneData` of every flag subcomplex.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Planes

/-- `omega n - omega 0`. -/
def Dv (κ η : ℝ) (n : Fin 4 → ℤ) (a : Fin 4 → ℝ) : ℂ := omega κ η n a - omega κ η 0 a

theorem pos_zero : pos (0 : Fin 4 → ℤ) = 0 := by
  funext l
  simp [pos]

theorem kap_zero (κ : ℝ) : kap κ (0 : Fin 4 → ℤ) = 0 := by
  rw [kap, if_pos]
  intro l
  simp

theorem omega_zero (κ η : ℝ) (a : Fin 4 → ℝ) : omega κ η 0 a = ⟨∑ l, a l ^ 2, G η a⟩ := by
  simp [omega, pos_zero, kap_zero]

theorem w_eq (κ η : ℝ) (n : Fin 4 → ℤ) (p : (Fin 4 → ℝ) × ℂ) :
    w κ η n p = p.2 - Dv κ η n p.1 := by
  rw [w, Dv, omega_zero]
  ring

/-- The constant part of `Dv`. -/
def dc (κ η : ℝ) (n : Fin 4 → ℤ) : ℂ :=
  ⟨∑ l, pos n l ^ 2 + kap κ n, η / 2 * bil (pos n) (pos n)⟩

theorem Dv_eq (κ η : ℝ) (n : Fin 4 → ℤ) (a : Fin 4 → ℝ) :
    Dv κ η n a = dc κ η n - lin η n a := by
  refine Complex.ext ?_ ?_
  · rw [Dv, omega_zero, Complex.sub_re, Complex.sub_re]
    change (∑ l, (a l - pos n l) ^ 2 + kap κ n) - ∑ l, a l ^ 2
      = (∑ l, pos n l ^ 2 + kap κ n) - ∑ l, a l * (n l : ℝ)
    have h : ∑ l, (a l - pos n l) ^ 2
        = ∑ l, a l ^ 2 + ∑ l, pos n l ^ 2 - ∑ l, a l * (n l : ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pos]
      ring
    rw [h]
    ring
  · rw [Dv, omega_zero, Complex.sub_im, Complex.sub_im]
    change G η (a - pos n) - G η a
      = η / 2 * bil (pos n) (pos n) - η / 2 * bil a (fun l => (n l : ℝ))
    have h : bil a (fun l => (n l : ℝ)) = 2 * bil a (pos n) := by
      simp only [bil, pos, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [G, G, bil_sub_sub, h]
    ring

theorem lin_add (η : ℝ) (n : Fin 4 → ℤ) (a b : Fin 4 → ℝ) :
    lin η n (a + b) = lin η n a + lin η n b := by
  refine Complex.ext ?_ ?_
  · change ∑ l, (a l + b l) * (n l : ℝ) = ∑ l, a l * (n l : ℝ) + ∑ l, b l * (n l : ℝ)
    simp only [add_mul, Finset.sum_add_distrib]
  · change η / 2 * bil (a + b) (fun l => (n l : ℝ))
      = η / 2 * bil a (fun l => (n l : ℝ)) + η / 2 * bil b (fun l => (n l : ℝ))
    simp only [bil, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem lin_smul (η : ℝ) (n : Fin 4 → ℤ) (t : ℝ) (a : Fin 4 → ℝ) :
    lin η n (t • a) = t • lin η n a := by
  refine Complex.ext ?_ ?_
  · rw [Complex.smul_re]
    change ∑ l, (t * a l) * (n l : ℝ) = t * ∑ l, a l * (n l : ℝ)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · rw [Complex.smul_im]
    change η / 2 * bil (t • a) (fun l => (n l : ℝ)) = t * (η / 2 * bil a (fun l => (n l : ℝ)))
    have h : bil (t • a) (fun l => (n l : ℝ)) = t * bil a (fun l => (n l : ℝ)) := by
      simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h]
    ring

/-- `Dv` is affine. -/
theorem Dv_mid (κ η : ℝ) (n : Fin 4 → ℤ) (a b : Fin 4 → ℝ) :
    Dv κ η n ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (Dv κ η n a + Dv κ η n b) := by
  rw [Dv_eq, Dv_eq, Dv_eq, lin_smul, lin_add]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The function of a vertex, as an affine map. -/
def wA (κ η : ℝ) (n : Fin 4 → ℤ) : ((Fin 4 → ℝ) × ℂ) →ᵃ[ℝ] ℂ where
  toFun p := w κ η n p
  linear :=
    { toFun := fun p => p.2 + lin η n p.1
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, lin_add]
        ring
      map_smul' := fun t p => by
        simp only [Prod.smul_fst, Prod.smul_snd, lin_smul, RingHom.id_apply, smul_add] }
  map_vadd' p q := by
    change w κ η n (q + p) = q.2 + lin η n q.1 + w κ η n p
    rw [w_eq, w_eq, Dv_eq, Dv_eq, Prod.fst_add, Prod.snd_add, lin_add]
    ring

@[simp] theorem wA_apply (κ η : ℝ) (n : Fin 4 → ℤ) (p : (Fin 4 → ℝ) × ℂ) :
    wA κ η n p = w κ η n p := rfl

/-- The simplices of the lattice: the faces of the translates of the triangles `tri`. -/
def LatticeSimp (S : Finset (Fin 4 → ℤ)) : Prop :=
  ∃ (v : Fin 4 → ℤ) (i j : Fin 4) (σ ς : ℤ), (∀ l, Even (v l)) ∧ i ≠ j ∧ (σ = 1 ∨ σ = -1) ∧
    (ς = 1 ∨ ς = -1) ∧ ∀ d ∈ S, d - v ∈ tri i j σ ς

/-- `a` is a point of the simplex `S`: all of `S` is equally near, everything else is farther. -/
def IsPointOf (κ η μ : ℝ) (S : Finset (Fin 4 → ℤ)) (a : Fin 4 → ℝ) : Prop :=
  ∀ d ∈ S, (∀ e ∈ S, omega κ η e a = omega κ η d a) ∧
    ∀ u, IsVertex u → u ∉ S → (omega κ η d a).re + μ ≤ (omega κ η u a).re

/-- Being a point of a simplex is invariant under the even translations. -/
theorem isPointOf_translate (κ η μ : ℝ) (S : Finset (Fin 4 → ℤ)) (v : Fin 4 → ℤ)
    (hv : ∀ l, Even (v l)) (a : Fin 4 → ℝ)
    (h : IsPointOf κ η μ (S.image fun d => d - v) a) : IsPointOf κ η μ S (a + pos v) := by
  have om : ∀ n : Fin 4 → ℤ, omega κ η n (a + pos v) = omega κ η (n - v) a := by
    intro n
    exact omega_add κ η hv a
  intro d hd
  obtain ⟨h1, h2⟩ := h (d - v) (Finset.mem_image_of_mem _ hd)
  refine ⟨fun e he => ?_, fun u hu hus => ?_⟩
  · rw [om, om]
    exact h1 _ (Finset.mem_image_of_mem _ he)
  · rw [om, om]
    refine h2 _ (isVertex_sub hv hu) fun hmem => hus ?_
    obtain ⟨e, he, heq⟩ := Finset.mem_image.1 hmem
    rwa [← sub_left_inj.1 heq]

/-- Two points of two simplices give a point of the common face, their middle. -/
theorem isPointOf_mid {κ η μ : ℝ} (hμ : 0 ≤ μ) {T U S : Finset (Fin 4 → ℤ)} {a b : Fin 4 → ℝ}
    (ha : IsPointOf κ η μ T a) (hb : IsPointOf κ η μ U b) (hST : S ⊆ T) (hSU : S ⊆ U)
    (hS : ∀ d ∈ T, d ∈ U → d ∈ S) : IsPointOf κ η (μ / 2) S ((1 / 2 : ℝ) • (a + b)) := by
  have diff : ∀ (n m : Fin 4 → ℤ) (c : Fin 4 → ℝ),
      omega κ η n c - omega κ η m c = Dv κ η n c - Dv κ η m c := by
    intro n m c
    simp only [Dv]
    ring
  have mid : ∀ n m : Fin 4 → ℤ,
      omega κ η n ((1 / 2 : ℝ) • (a + b)) - omega κ η m ((1 / 2 : ℝ) • (a + b))
        = (1 / 2 : ℝ) • ((omega κ η n a - omega κ η m a) + (omega κ η n b - omega κ η m b)) := by
    intro n m
    rw [diff, diff n m a, diff n m b, Dv_mid, Dv_mid]
    simp only [Complex.real_smul]
    ring
  intro d hd
  obtain ⟨a1, a2⟩ := ha d (hST hd)
  obtain ⟨b1, b2⟩ := hb d (hSU hd)
  refine ⟨fun e he => ?_, fun u hu hus => ?_⟩
  · have := mid e d
    rw [a1 e (hST he), b1 e (hSU he), sub_self, sub_self, add_zero, smul_zero] at this
    exact sub_eq_zero.1 this
  · have hre := congrArg Complex.re (mid u d)
    rw [Complex.sub_re, Complex.smul_re, Complex.add_re, Complex.sub_re, Complex.sub_re,
      smul_eq_mul] at hre
    have geT : (omega κ η d a).re ≤ (omega κ η u a).re := by
      by_cases h : u ∈ T
      · rw [a1 u h]
      · linarith [a2 u hu h]
    have geU : (omega κ η d b).re ≤ (omega κ η u b).re := by
      by_cases h : u ∈ U
      · rw [b1 u h]
      · linarith [b2 u hu h]
    have : u ∉ T ∨ u ∉ U := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hus (hS u h.1 h.2)
    rcases this with h | h
    · linarith [a2 u hu h]
    · linarith [b2 u hu h]

/-- The squared length of a nonzero difference of two vertices is at least `2`. -/
theorem two_le_sq {n m : Fin 4 → ℤ} (hn : IsVertex n) (hm : IsVertex m) (h : n ≠ m) :
    (2 : ℤ) ≤ ∑ l, (n l - m l) ^ 2 := by
  have hev : Even (∑ l, (n l - m l) ^ 2) := by
    have h1 : Even (∑ l, (n l - m l)) := by
      rw [Finset.sum_sub_distrib]
      exact (even_sum_of_isVertex n hn).sub (even_sum_of_isVertex m hm)
    have h2 : Even (∑ l, ((n l - m l) ^ 2 - (n l - m l))) := by
      refine Finset.even_sum _ fun l _ => ?_
      have := Int.even_mul_pred_self (n l - m l)
      have e : (n l - m l) ^ 2 - (n l - m l) = (n l - m l) * (n l - m l - 1) := by ring
      rwa [e]
    rw [Finset.sum_sub_distrib] at h2
    have := h2.add h1
    rwa [sub_add_cancel] at this
  have hpos : 0 < ∑ l, (n l - m l) ^ 2 := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨l, Finset.mem_univ _, ?_⟩
    have : n l - m l ≠ 0 := sub_ne_zero.2 hl
    positivity
  obtain ⟨k, hk⟩ := hev
  omega

/-- The point of a vertex is the vertex. -/
theorem isPointOf_vertex {κ η μ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) (hμ : μ ≤ 1 / 4)
    {n : Fin 4 → ℤ} (hn : IsVertex n) : IsPointOf κ η μ {n} (pos n) := by
  intro d hd
  rw [Finset.mem_singleton] at hd
  subst hd
  refine ⟨fun e he => by rw [Finset.mem_singleton.1 he], fun u hu hus => ?_⟩
  have hne : d ≠ u := fun h => hus (Finset.mem_singleton.2 h.symm)
  have h2 : (2 : ℝ) ≤ ∑ l, ((d l : ℝ) - u l) ^ 2 := by exact_mod_cast two_le_sq hn hu hne
  have h3 : ∑ l, (pos d l - pos u l) ^ 2 = (∑ l, ((d l : ℝ) - u l) ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [pos]
      ring
  have hk : ∀ m : Fin 4 → ℤ, 0 ≤ kap κ m ∧ kap κ m ≤ κ := by
    intro m
    unfold kap
    split
    · exact ⟨le_rfl, hκ.le⟩
    · exact ⟨hκ.le, le_rfl⟩
  change (∑ l, (pos d l - pos d l) ^ 2 + kap κ d) + μ ≤ ∑ l, (pos d l - pos u l) ^ 2 + kap κ u
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  rw [h3]
  linarith [(hk d).2, (hk u).1]

theorem isVertex_of_mem_tri {i j : Fin 4} (hij : i ≠ j) {σ ς : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hς : ς = 1 ∨ ς = -1) {d : Fin 4 → ℤ} (hd : d ∈ tri i j σ ς) : IsVertex d := by
  unfold tri at hd
  rcases Finset.mem_insert.1 hd with h | h
  · exact Or.inl fun l => by simp [h]
  rcases Finset.mem_insert.1 h with h | h
  · refine Or.inl fun l => ?_
    rw [h]
    unfold unit
    by_cases hl : l = i
    · rw [hl, Pi.single_eq_same]
      exact even_two_mul σ
    · rw [Pi.single_eq_of_ne hl]
      exact Even.zero
  · rw [Finset.mem_singleton] at h
    refine Or.inr ?_
    have hodd : (Finset.univ.filter fun l => Odd (d l)) = {i, j} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, h, unit, Pi.add_apply]
      by_cases hli : l = i
      · subst hli
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
        rcases hσ with h | h <;> simp [h]
      · by_cases hlj : l = j
        · subst hlj
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hli, zero_add]
          rcases hς with h | h <;> simp [h]
        · simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj, hli, hlj]
    rw [hodd, Finset.card_pair hij]

/-- **Every simplex of the lattice has a point.** -/
theorem exists_isPointOf {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) (η : ℝ)
    {S : Finset (Fin 4 → ℤ)} (hS : LatticeSimp S) :
    ∃ a, IsPointOf κ η (κ / 82) S a := by
  have hμ : κ / 82 ≤ 1 / 4 := by linarith
  have hμ0 : (0 : ℝ) ≤ κ / 41 := by positivity
  have half : κ / 41 / 2 = κ / 82 := by ring
  -- the triangles
  have tp : ∀ (i j : Fin 4), i ≠ j → ∀ σ ς : ℤ, (σ = 1 ∨ σ = -1) → (ς = 1 ∨ ς = -1) →
      ∃ a, IsPointOf κ η (κ / 41) (tri i j σ ς) a := by
    intro i j hij σ ς hσ hς
    obtain ⟨a, h1, h2⟩ := exists_base_triangle hij hσ hς hκ hκ' η
    refine ⟨a, fun d hd => ⟨fun e he => ?_, fun u hu hus => ?_⟩⟩
    · rw [h1 e he, h1 d hd]
    · rw [h1 d hd]
      exact h2 u hu hus
  have weaken : ∀ (T : Finset (Fin 4 → ℤ)) (a), IsPointOf κ η (κ / 41) T a →
      IsPointOf κ η (κ / 82) T a := fun T a h d hd =>
    ⟨(h d hd).1, fun u hu hus => by linarith [(h d hd).2 u hu hus]⟩
  -- a subset of a base triangle
  have base : ∀ (i j : Fin 4), i ≠ j → ∀ σ ς : ℤ, (σ = 1 ∨ σ = -1) → (ς = 1 ∨ ς = -1) →
      ∀ T : Finset (Fin 4 → ℤ), T ⊆ tri i j σ ς → ∃ a, IsPointOf κ η (κ / 82) T a := by
    intro i j hij σ ς hσ hς T hT
    set B := unit i (2 * σ) with hB
    set C := unit i σ + unit j ς with hC
    have htri : tri i j σ ς = {0, B, C} := rfl
    -- the edge from `0` to a centre
    have edgeC : ∀ (i j : Fin 4), i ≠ j → ∀ σ ς : ℤ, (σ = 1 ∨ σ = -1) → (ς = 1 ∨ ς = -1) →
        ∀ T : Finset (Fin 4 → ℤ), T ⊆ {0, unit i σ + unit j ς} → 0 ∈ T →
          unit i σ + unit j ς ∈ T → ∃ a, IsPointOf κ η (κ / 82) T a := by
      intro i j hij σ ς hσ hς T hT h0 hc
      obtain ⟨a, ha⟩ := tp i j hij σ ς hσ hς
      obtain ⟨b, hb⟩ := tp j i hij.symm ς σ hς hσ
      have hcc : unit j ς + unit i σ = unit i σ + unit j ς := add_comm _ _
      refine ⟨(1 / 2 : ℝ) • (a + b), half ▸ isPointOf_mid hμ0 ha hb ?_ ?_ ?_⟩
      · intro d hd
        rcases Finset.mem_insert.1 (hT hd) with h | h
        · simp [tri, h]
        · simp [tri, Finset.mem_singleton.1 h]
      · intro d hd
        rcases Finset.mem_insert.1 (hT hd) with h | h
        · simp [tri, h]
        · rw [Finset.mem_singleton.1 h, ← hcc]
          simp [tri]
      · intro d hd hd'
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hd hd'
        rcases hd with h | h | h
        · rwa [h]
        · exfalso
          have hsi : σ ≠ 0 := by rcases hσ with h | h <;> omega
          have hsj : ς ≠ 0 := by rcases hς with h | h <;> omega
          rcases hd' with h' | h' | h'
          · have := congrFun (h.symm.trans h') i
            simp [unit] at this
            exact hsi this
          · have := congrFun (h.symm.trans h') i
            simp [unit, hij] at this
            exact hsi this
          · have := congrFun (h.symm.trans h') i
            simp [unit, hij] at this
            omega
        · rwa [h]
    have hvert : ∀ n ∈ tri i j σ ς, T = {n} → ∃ a, IsPointOf κ η (κ / 82) T a := by
      intro n hn hTn
      exact ⟨pos n, hTn ▸ isPointOf_vertex hκ hκ' hμ (isVertex_of_mem_tri hij hσ hς hn)⟩
    have only : ∀ x : Fin 4 → ℤ, x ∈ T → (∀ y ∈ T, y = x) → T = {x} := fun x hx h =>
      Finset.eq_singleton_iff_unique_mem.2 ⟨hx, h⟩
    have hmem : ∀ d ∈ T, d = 0 ∨ d = B ∨ d = C := fun d hd => by
      have := hT hd
      rw [htri] at this
      simpa using this
    by_cases h0 : (0 : Fin 4 → ℤ) ∈ T
    · by_cases hb : B ∈ T
      · by_cases hc : C ∈ T
        · obtain ⟨a, ha⟩ := tp i j hij σ ς hσ hς
          refine ⟨a, weaken T a fun d hd => ⟨fun e he => (ha d (hT hd)).1 e (hT he),
            fun u hu hus => (ha d (hT hd)).2 u hu fun h => hus ?_⟩⟩
          rw [htri] at h
          rcases (by simpa using h : u = 0 ∨ u = B ∨ u = C) with h | h | h <;> rw [h] <;>
            assumption
        · -- the lattice edge: the middle of the points of the two triangles at it
          obtain ⟨a, ha⟩ := tp i j hij σ 1 hσ (Or.inl rfl)
          obtain ⟨b, hb'⟩ := tp i j hij σ (-1) hσ (Or.inr rfl)
          have sub : ∀ s : ℤ, T ⊆ tri i j σ s := by
            intro s d hd
            rcases hmem d hd with h | h | h
            · simp [tri, h]
            · simp [tri, h, hB]
            · exact absurd (h ▸ hd) hc
          refine ⟨(1 / 2 : ℝ) • (a + b),
            half ▸ isPointOf_mid hμ0 ha hb' (sub 1) (sub (-1)) fun d hd hd' => ?_⟩
          simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hd hd'
          rcases hd with h | h | h
          · rwa [h]
          · rw [h]
            exact hb
          · exfalso
            have hsi : σ ≠ 0 := by rcases hσ with h | h <;> omega
            rcases hd' with h' | h' | h'
            · have := congrFun (h.symm.trans h') i
              simp [unit, hij] at this
              exact hsi this
            · have := congrFun (h.symm.trans h') i
              simp [unit, hij] at this
              omega
            · have := congrFun (h.symm.trans h') j
              simp [unit, hij.symm] at this
      · by_cases hc : C ∈ T
        · refine edgeC i j hij σ ς hσ hς T (fun d hd => ?_) h0 hc
          rcases hmem d hd with h | h | h
          · simp [h]
          · exact absurd (h ▸ hd) hb
          · simp [h, hC]
        · refine hvert 0 (by simp [tri]) (only 0 h0 fun y hy => ?_)
          rcases hmem y hy with h | h | h
          · exact h
          · exact absurd (h ▸ hy) hb
          · exact absurd (h ▸ hy) hc
    · by_cases hb : B ∈ T
      · by_cases hc : C ∈ T
        · -- translate by `B`
          have hBev : ∀ l, Even (B l) := by
            intro l
            rw [hB]
            unfold unit
            by_cases hl : l = i
            · rw [hl, Pi.single_eq_same]
              exact even_two_mul σ
            · rw [Pi.single_eq_of_ne hl]
              exact Even.zero
          have hCB : C - B = unit i (-σ) + unit j ς := by
            funext l
            by_cases hl : l = i
            · subst hl
              simp [hC, hB, unit, hij]
              ring
            · simp [hC, hB, unit, hl]
          have himg : ∀ d ∈ T.image (fun d => d - B), d = 0 ∨ d = C - B := by
            intro d hd
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
            rcases hmem e he with h | h | h
            · exact absurd (h ▸ he) h0
            · exact Or.inl (by rw [h, sub_self])
            · exact Or.inr (by rw [h])
          obtain ⟨a, ha⟩ := edgeC i j hij (-σ) ς (by omega) hς (T.image fun d => d - B)
            (fun d hd => by
              rcases himg d hd with h | h
              · simp [h]
              · rw [h, hCB]
                simp)
            (Finset.mem_image.2 ⟨B, hb, sub_self _⟩)
            (Finset.mem_image.2 ⟨C, hc, hCB⟩)
          exact ⟨a + pos B, isPointOf_translate κ η _ T B hBev a ha⟩
        · refine hvert B (by simp [tri, hB]) (only B hb fun y hy => ?_)
          rcases hmem y hy with h | h | h
          · exact absurd (h ▸ hy) h0
          · exact h
          · exact absurd (h ▸ hy) hc
      · by_cases hc : C ∈ T
        · refine hvert C (by simp [tri, hC]) (only C hc fun y hy => ?_)
          rcases hmem y hy with h | h | h
          · exact absurd (h ▸ hy) h0
          · exact absurd (h ▸ hy) hb
          · exact h
        · refine ⟨0, fun d hd => ?_⟩
          rcases hmem d hd with h | h | h
          · exact absurd (h ▸ hd) h0
          · exact absurd (h ▸ hd) hb
          · exact absurd (h ▸ hd) hc
  obtain ⟨v, i, j, σ, ς, hv, hij, hσ, hς, h⟩ := hS
  obtain ⟨a, ha⟩ := base i j hij σ ς hσ hς (S.image fun d => d - v) (fun d hd => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
    exact h e he)
  exact ⟨a + pos v, isPointOf_translate κ η _ S v hv a ha⟩

/-- **The functions of a simplex are independent.** -/
theorem surj_w {κ η : ℝ} (hη : η ≠ 0) {S : Finset (Fin 4 → ℤ)} (hS : LatticeSimp S)
    (c : (Fin 4 → ℤ) → ℂ) : ∃ p, ∀ d ∈ S, w κ η d p = c d := by
  obtain ⟨v, i, j, σ, ς, hv, hij, hσ, hς, h⟩ := hS
  set B := unit i (2 * σ) with hB
  set C := unit i σ + unit j ς with hC
  obtain ⟨a, h1, h2⟩ := surjective_triangle hij hσ hς hη
    (c (B + v) - c (0 + v) + dc κ η B) (c (C + v) - c (0 + v) + dc κ η C)
  set z : ℂ := c (0 + v) with hz
  set q : (Fin 4 → ℝ) → ℂ := fun x => ⟨∑ l, x l ^ 2, G η x⟩ with hq
  refine ⟨(a + pos v, z + q a - q (a + pos v)), fun d hd => ?_⟩
  have shift : ∀ n : Fin 4 → ℤ, omega κ η (v + n) (a + pos v) = omega κ η n a :=
    fun n => by
      have := omega_add κ η (n := v + n) hv a
      rwa [add_sub_cancel_left] at this
  have e : w κ η d (a + pos v, z + q a - q (a + pos v)) = w κ η (d - v) (a, z) := by
    have hs := shift (d - v)
    rw [add_sub_cancel] at hs
    change z + q a - q (a + pos v) + q (a + pos v) - omega κ η d (a + pos v)
      = z + q a - omega κ η (d - v) a
    rw [hs]
    ring
  rw [e, w_eq, Dv_eq]
  have hd' : d = (d - v) + v := (sub_add_cancel d v).symm
  have hm := h d hd
  rw [show c d = c ((d - v) + v) by rw [← hd']]
  unfold tri at hm
  rcases Finset.mem_insert.1 hm with hm | hm
  · rw [hm]
    have hdc : dc κ η 0 = 0 := by
      refine Complex.ext ?_ ?_
      · simp [dc, pos_zero, kap_zero]
      · simp [dc, pos_zero, bil]
    have hlin : lin η 0 a = 0 := by
      refine Complex.ext ?_ ?_
      · simp [lin]
      · simp [lin, bil]
    change z - (dc κ η 0 - lin η 0 a) = c (0 + v)
    rw [hdc, hlin, sub_zero, sub_zero]
  rcases Finset.mem_insert.1 hm with hm | hm
  · rw [hm]
    change z - (dc κ η B - lin η B a) = c (B + v)
    rw [h1]
    ring
  · rw [Finset.mem_singleton] at hm
    rw [hm]
    change z - (dc κ η C - lin η C a) = c (C + v)
    rw [h2]
    ring

/-- **The plane data of a flag subcomplex of the squared lattice.** -/
theorem exists_planeData {κ η : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) (hη : η ≠ 0)
    (X : Finset (Fin 4 → ℤ)) (hX : ∀ n ∈ X, IsVertex n) (Simp : Finset X → Prop)
    (hempty : Simp ∅) (hmono : ∀ S T : Finset X, S ⊆ T → Simp T → Simp S)
    (hflag : ∀ S : Finset X, (∀ v ∈ S, ∀ u ∈ S, ∀ [DecidableEq X], Simp {v, u}) → Simp S)
    (hlat : ∀ S : Finset X, Simp S → S.Nonempty →
      LatticeSimp (S.map (Function.Embedding.subtype _))) :
    ∃ D : Geometry.PlaneData ((Fin 4 → ℝ) × ℂ) X, D.Simp = Simp ∧ (∀ v, D.w v = wA κ η v.1) ∧
      ∀ S, Simp S → S.Nonempty →
        IsPointOf κ η (κ / 82) (S.map (Function.Embedding.subtype _)) (D.pt S).1 := by
  classical
  have key : ∀ S : Finset X, ∃ p : (Fin 4 → ℝ) × ℂ, Simp S →
      (∀ v ∈ S, w κ η v.1 p = 0) ∧ (∀ u ∉ S, (w κ η u.1 p).re ≤ -(κ / 82)) ∧
        (S.Nonempty → IsPointOf κ η (κ / 82) (S.map (Function.Embedding.subtype _)) p.1) := by
    intro S
    by_cases hS : Simp S
    swap
    · exact ⟨0, fun h => absurd h hS⟩
    rcases S.eq_empty_or_nonempty with h0 | h0
    · refine ⟨(0, -1), fun _ => ⟨fun v hv => ?_, fun u _ => ?_,
        fun h => absurd h0 h.ne_empty⟩⟩
      · rw [h0] at hv
        exact absurd hv (Finset.notMem_empty v)
      · have hk : 0 ≤ kap κ u.1 := by
          unfold kap
          split
          · exact le_rfl
          · exact hκ.le
        have hs : 0 ≤ ∑ l, pos u.1 l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hl : lin η u.1 0 = 0 := by
          refine Complex.ext ?_ ?_
          · simp [lin]
          · simp [lin, bil]
        rw [w_eq, Dv_eq, hl, sub_zero, Complex.sub_re]
        change (-1 : ℂ).re - (∑ l, pos u.1 l ^ 2 + kap κ u.1) ≤ -(κ / 82)
        rw [Complex.neg_re, Complex.one_re]
        linarith
    · obtain ⟨a, ha⟩ := exists_isPointOf hκ hκ' η (hlat S hS h0)
      obtain ⟨v₀, hv₀⟩ := h0
      have hmem : ∀ v : X, v.1 ∈ S.map (Function.Embedding.subtype _) ↔ v ∈ S := fun v =>
        Finset.mem_map' (Function.Embedding.subtype _)
      have h := ha v₀.1 ((hmem v₀).2 hv₀)
      set z : ℂ := omega κ η v₀.1 a - ⟨∑ l, a l ^ 2, G η a⟩ with hz
      have hw : ∀ n : Fin 4 → ℤ, w κ η n (a, z) = omega κ η v₀.1 a - omega κ η n a := by
        intro n
        change z + ⟨∑ l, a l ^ 2, G η a⟩ - omega κ η n a = _
        rw [hz]
        ring
      refine ⟨(a, z), fun _ => ⟨fun v hv => ?_, fun u hu => ?_, fun _ => ha⟩⟩
      · rw [hw, h.1 v.1 ((hmem v).2 hv), sub_self]
      · rw [hw, Complex.sub_re]
        have := h.2 u.1 (hX _ u.2) fun h => hu ((hmem u).1 h)
        linarith
  choose pt hpt using key
  refine ⟨{ w := fun v => wA κ η v.1
            Simp := Simp
            empty := hempty
            mono := hmono
            flag := hflag
            surj := ?_
            pt := pt
            μ := κ / 82
            μ_pos := by positivity
            w_pt := fun S hS v hv => (hpt S hS).1 v hv
            re_pt := fun S hS u hu => (hpt S hS).2.1 u hu }, rfl, fun _ => rfl,
      fun S hS hne => (hpt S hS).2.2 hne⟩
  intro S hS c
  rcases S.eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, fun v hv => ?_⟩
    rw [h0] at hv
    exact absurd hv (Finset.notMem_empty v)
  · set c' : (Fin 4 → ℤ) → ℂ := fun n => if h : n ∈ X then c ⟨n, h⟩ else 0 with hc'
    obtain ⟨p, hp⟩ := surj_w (κ := κ) hη (hlat S hS h0) c'
    refine ⟨p, fun v hv => ?_⟩
    have := hp v.1 ((Finset.mem_map' (Function.Embedding.subtype _)).2 hv)
    simpa [hc', v.2] using this

end SmoothAsphericalDimFour.Planes
