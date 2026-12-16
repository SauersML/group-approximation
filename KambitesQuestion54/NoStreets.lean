/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KambitesQuestion54.Growth
public import KambitesQuestion54.Turns
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An obstruction to soficity of monoids

Let `j : G →* N` be a homomorphism from a group to a monoid, and let `x` be an element of `N`. Call an element
`k` of `G` a *street* for `x` if `t * x = x * j k` for some `t` in `N`, and if there are 120 elements `g c` of
`G` such that all products `x * j (g c)` are different but `x * j (k * g c) = x * j k` for all `c`.

In a finite model of `N` let `A` be the map by which `x` acts. The first condition says that `k` maps fibres of `A`
almost into fibres of `A`. By the second one it puts many of them into the same fibre. So the fibres grow along `k`
(`mostly_fib_lt_of_street`). If `G` contains elements `s`, `r` as in `KambitesQuestion54/Turns.lean`, then the
two shears `u`, `l` cannot both be streets, unless `N` is not sofic (`not_isSoficMonoid_of_streets`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace KambitesQuestion54

section Model

variable {N G : Type*} [Monoid N] [Group G]

/-- The products of elements of `D` are exact at the point `v`, different elements of `D` have different values
there, the elements of the finite set `F` act there as the permutations `σ a`, and their products are exact. -/
def Exact {V : Type*} (act : N → V → V) (σ : G → Perm V) (j : G →* N) (D : Finset N) (F : Finset G)
    (v : V) : Prop :=
  ((∀ p ∈ D, ∀ q ∈ D, act p (act q v) = act (p * q) v) ∧
    ∀ p ∈ D, ∀ q ∈ D, p ≠ q → act p v ≠ act q v) ∧
  (∀ a ∈ F, act (j a) v = σ a v) ∧ ∀ a ∈ F, ∀ b ∈ F, σ a (σ b v) = σ (a * b) v

/-- A sofic monoid has finite models in which a finite part of a group acts by permutations, with an
arbitrarily small proportion of exceptions. -/
theorem exists_model (hN : IsSoficMonoid N) (j : G →* N) (D : Finset N) (F : Finset G) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (act : N → V → V) (σ : G → Perm V),
      Mostly δ (Exact act σ j D F) := by
  classical
  -- the elements in question, and the precision
  obtain ⟨F₁, hF, hFF⟩ : ∃ F₁ : Finset G, (∀ a ∈ F, a ∈ F₁) ∧ ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F₁ :=
    ⟨F ∪ (F ×ˢ F).image fun q => q.1 * q.2, fun a ha => Finset.mem_union_left _ ha, fun a ha b hb =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)⟩
  obtain ⟨K, hD, hKj, hKi⟩ : ∃ K : Finset N, (∀ p ∈ D, p ∈ K) ∧ (∀ a ∈ F₁, j a ∈ K) ∧
      ∀ a ∈ F₁, j a⁻¹ ∈ K :=
    ⟨D ∪ (F₁.image (fun a => j a) ∪ F₁.image fun a => j a⁻¹), fun p hp => Finset.mem_union_left _ hp,
      fun a ha => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)),
      fun a ha => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (K.card : ℝ) * K.card + K.card * K.card + (F₁.card + F.card * F₁.card) + 1 :=
    ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ / c := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos hδ hc0
  have hcε : c * ε = δ := by
    have hc1 : c ≠ 0 := hc0.ne'
    rw [hε]
    field_simp
  obtain ⟨V, hVfin, hVne, act, h1, h2, h3⟩ := hN K ε hε0
  have hVf : Fintype V := Fintype.ofFinite V
  -- the permutations
  have hex : ∀ a : G, ∃ τ : Perm V, a ∈ F₁ → Mostly ε fun v => act (j a) v = τ v := by
    intro a
    by_cases ha : a ∈ F₁
    · have h4 : Mostly ε fun v => act (j a) (act (j a⁻¹) v) = v := by
        refine (Mostly.of_le_proportion (h2 _ (hKj a ha) _ (hKi a ha))).mono fun v hv => ?_
        have hv' : act (j a) (act (j a⁻¹) v) = act (j a * j a⁻¹) v := hv
        rw [hv', ← map_mul, mul_inv_cancel, map_one]
        exact h1 v
      obtain ⟨τ, hτ⟩ := exists_perm_mostly (act (j a)) (act (j a⁻¹)) h4
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨1, fun h => absurd h ha⟩
  choose σ hσ using hex
  -- the four lists of conditions
  have e1 : Mostly ((K.card : ℝ) * (K.card * ε)) fun v =>
      ∀ p ∈ K, ∀ q ∈ K, act p (act q v) = act (p * q) v :=
    Mostly.forall_finset K (mul_nonneg (Nat.cast_nonneg _) hε0.le) fun p hp =>
      Mostly.forall_finset K hε0.le fun q hq => Mostly.of_le_proportion (h2 p hp q hq)
  have e2 : Mostly ((K.card : ℝ) * (K.card * ε)) fun v =>
      ∀ p ∈ K, ∀ q ∈ K, p ≠ q → act p v ≠ act q v :=
    Mostly.forall_finset K (mul_nonneg (Nat.cast_nonneg _) hε0.le) fun p hp =>
      Mostly.forall_finset K hε0.le fun q hq => by
        by_cases hpq : p = q
        · exact Mostly.of_forall hε0.le fun v hne => absurd hpq hne
        · exact (Mostly.not_of_proportion_le (h3 p hp q hq hpq)).mono fun v hv _ => hv
  have e3 : Mostly ((F₁.card : ℝ) * ε) fun v => ∀ a ∈ F₁, act (j a) v = σ a v :=
    Mostly.forall_finset F₁ hε0.le fun a ha => hσ a ha
  have e4 : Mostly ((F.card : ℝ) * (F₁.card * ε)) fun v =>
      ∀ b ∈ F, ∀ a ∈ F₁, act (j a) (σ b v) = σ a (σ b v) :=
    Mostly.forall_finset F (mul_nonneg (Nat.cast_nonneg _) hε0.le) fun b _ => e3.comp_perm (σ b)
  refine ⟨V, hVf, hVne, act, σ, (((e1.and e2).and (e3.and e4)).weaken ?_).mono ?_⟩
  · have h5 : (K.card : ℝ) * (K.card * ε) + K.card * (K.card * ε) + (F₁.card * ε + F.card * (F₁.card * ε)) =
        c * ε - ε := by
      rw [hc]
      ring
    rw [h5, hcε]
    linarith
  · rintro v ⟨⟨m, d⟩, a1, a2⟩
    refine ⟨⟨fun p hp q hq => m p (hD p hp) q (hD q hq), fun p hp q hq => d p (hD p hp) q (hD q hq)⟩,
      fun a ha => a1 a (hF a ha), fun a ha b hb => ?_⟩
    have i1 : act (j a) (act (j b) v) = act (j a * j b) v :=
      m _ (hKj a (hF a ha)) _ (hKj b (hF b hb))
    rw [a1 b (hF b hb), a2 b hb a (hF a ha), ← map_mul, a1 (a * b) (hFF a ha b hb)] at i1
    exact i1

/-- **The fibres of `x` grow along a street.** -/
theorem mostly_fib_lt_of_street {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι] {act : N → V → V}
    {σ : G → Perm V} {j : G →* N} {D : Finset N} {F : Finset G} {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood : Mostly δ (Exact act σ j D F)) {x t : N} {k : G} {g : ι → G} (hx : x ∈ D) (ht : t ∈ D)
    (hj : ∀ a ∈ F, j a ∈ D) (hxj : ∀ a ∈ F, x * j a ∈ D) (hk : k ∈ F) (hg : ∀ c, g c ∈ F)
    (hkg : ∀ c, k * g c ∈ F) (h1 : t * x = x * j k) (h2 : ∀ c, x * j (k * g c) = x * j k)
    (h3 : ∀ c c', c ≠ c' → x * j (g c) ≠ x * j (g c')) :
    Mostly (1 / (Fintype.card ι : ℝ) + (δ + Fintype.card ι * (3 * δ)))
      fun v => fib (act x) v < fib (act x) (σ k v) := by
  have hval : ∀ v, Exact act σ j D F v → ∀ a ∈ F, act x (σ a v) = act (x * j a) v := by
    rintro v ⟨⟨m, _⟩, e, _⟩ a ha
    rw [← e a ha, m x hx (j a) (hj a ha)]
  refine mostly_fib_lt (act x) (act t) (σ k) (fun c => σ (g c)) hδ (hgood.mono ?_) (hgood.mono ?_)
  · intro v hv
    have h4 : act t (act x v) = act (t * x) v := hv.1.1 t ht x hx
    rw [hval v hv k hk, h4, h1]
  · intro v hv
    refine ⟨fun c c' hcc => ?_, fun c => ?_⟩
    · have h4 : act (x * j (g c)) v ≠ act (x * j (g c')) v :=
        hv.1.2 _ (hxj _ (hg c)) _ (hxj _ (hg c')) (h3 c c' hcc)
      rw [← hval v hv _ (hg c), ← hval v hv _ (hg c')] at h4
      exact h4
    · have h4 : σ k (σ (g c) v) = σ (k * g c) v := hv.2.2 k hk (g c) (hg c)
      have h5 : act x (σ k (σ (g c) v)) = act x (σ k v) := by
        rw [h4, hval v hv _ (hkg c), hval v hv k hk, h2]
      exact h5

end Model

/-- **A monoid in which both shears are streets is not sofic.** -/
theorem not_isSoficMonoid_of_streets {N G ι : Type*} [Monoid N] [Group G] [Fintype ι]
    (hι : Fintype.card ι = 120) (j : G →* N) {x tu tl : N} {s r z u l : G} {gu gl : ι → G}
    (hz : s * s = z) (hzz : z * z = 1) (hr : r * (r * r) = 1) (hrz : r * z = z * r) (hu : u = s * r)
    (hl : l = z * (s * (r * r)))
    (hu1 : tu * x = x * j u) (hu2 : ∀ c, x * j (u * gu c) = x * j u)
    (hu3 : ∀ c c', c ≠ c' → x * j (gu c) ≠ x * j (gu c'))
    (hl1 : tl * x = x * j l) (hl2 : ∀ c, x * j (l * gl c) = x * j l)
    (hl3 : ∀ c c', c ≠ c' → x * j (gl c) ≠ x * j (gl c')) :
    ¬ IsSoficMonoid N := by
  classical
  intro hN
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hι]; norm_num)
  obtain ⟨F, hF, hFu, hFl, hFuu, hFll⟩ : ∃ F : Finset G,
      (∀ g ∈ [1, r, r * r, z, z * r, z * (r * r), s, z * s, u, l], g ∈ F) ∧ (∀ c, gu c ∈ F) ∧
      (∀ c, gl c ∈ F) ∧ (∀ c, u * gu c ∈ F) ∧ ∀ c, l * gl c ∈ F :=
    ⟨[1, r, r * r, z, z * r, z * (r * r), s, z * s, u, l].toFinset ∪
        ((Finset.univ.image gu ∪ Finset.univ.image gl) ∪
          (Finset.univ.image (fun c => u * gu c) ∪ Finset.univ.image fun c => l * gl c)),
      fun g hg => Finset.mem_union_left _ (List.mem_toFinset.mpr hg),
      fun c => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩))),
      fun c => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩))),
      fun c => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩))),
      fun c => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)))⟩
  have hFu' : u ∈ F := hF u (by simp)
  have hFl' : l ∈ F := hF l (by simp)
  obtain ⟨D, hx, htu, htl, hj, hxj⟩ : ∃ D : Finset N, x ∈ D ∧ tu ∈ D ∧ tl ∈ D ∧ (∀ a ∈ F, j a ∈ D) ∧
      ∀ a ∈ F, x * j a ∈ D :=
    ⟨insert x (insert tu (insert tl (F.image (fun a => j a) ∪ F.image fun a => x * j a))),
      Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      fun a ha => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))),
      fun a ha => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))))⟩
  obtain ⟨V, _, _, act, σ, hgood⟩ := exists_model hN j D F (δ := 1 / 200000) (by norm_num)
  have growU := mostly_fib_lt_of_street (by norm_num) hgood hx htu hj hxj hFu' hFu hFuu hu1 hu2 hu3
  have growL := mostly_fib_lt_of_street (by norm_num) hgood hx htl hj hxj hFl' hFl hFll hl1 hl2 hl3
  have hprod : Mostly (1 / 200000) fun v => ∀ a ∈ F, ∀ b ∈ F, σ a (σ b v) = σ (a * b) v :=
    hgood.mono fun v hv => hv.2.2
  have h := one_le_of_growth hz hzz hr hrz hu hl σ (fib (act x)) F hF hprod growU growL
  rw [hι] at h
  norm_num at h

end KambitesQuestion54
