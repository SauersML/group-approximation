import GroupApproximation.SmoothCAT.Assumed

/-!
# Piecewise affine maps on a set

`IsPiecewiseAffineOn f s` passes to smaller sets, sums and compositions, and it holds for affine
maps.
On a compact set one finite set of affine maps is enough.
-/

open scoped Topology

namespace SmoothCAT

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace IsPiecewiseAffineOn

theorem mono {f : E → F} {s t : Set E} (h : IsPiecewiseAffineOn f t) (hst : s ⊆ t) :
    IsPiecewiseAffineOn f s := by
  refine ⟨h.1.mono hst, fun x hx => ?_⟩
  obtain ⟨N, hN, A, hA⟩ := h.2 x (hst hx)
  exact ⟨N, hN, A, fun y hy => hA y ⟨hy.1, hst hy.2⟩⟩

theorem congr {f g : E → F} {s : Set E} (h : IsPiecewiseAffineOn f s) (e : Set.EqOn g f s) :
    IsPiecewiseAffineOn g s := by
  refine ⟨h.1.congr e, fun x hx => ?_⟩
  obtain ⟨N, hN, A, hA⟩ := h.2 x hx
  refine ⟨N, hN, A, fun y hy => ?_⟩
  obtain ⟨a, ha, e'⟩ := hA y hy
  exact ⟨a, ha, (e hy.2).trans e'⟩

theorem comp {g : F → G} {f : E → F} {s : Set E} {t : Set F} (hg : IsPiecewiseAffineOn g t)
    (hf : IsPiecewiseAffineOn f s) (h : Set.MapsTo f s t) :
    IsPiecewiseAffineOn (fun x => g (f x)) s := by
  classical
  refine ⟨hg.1.comp hf.1 h, fun x hx => ?_⟩
  obtain ⟨N, hN, A, hA⟩ := hf.2 x hx
  obtain ⟨N', hN', A', hA'⟩ := hg.2 (f x) (h hx)
  obtain ⟨M, hM, hMN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hf.1 x hx).preimage_mem_nhdsWithin hN')
  refine ⟨N ∩ M, Filter.inter_mem hN hM, Finset.image₂ (fun a' a => a'.comp a) A' A, ?_⟩
  rintro y ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨a, ha, e⟩ := hA y ⟨h1, h3⟩
  obtain ⟨a', ha', e'⟩ := hA' (f y) ⟨hMN ⟨h2, h3⟩, h h3⟩
  exact ⟨a'.comp a, Finset.mem_image₂_of_mem ha' ha, e'.trans (congrArg a' e)⟩

theorem of_affineMap (a : E →ᵃ[ℝ] F) (ha : Continuous a) (s : Set E) :
    IsPiecewiseAffineOn (fun x => a x) s :=
  ⟨ha.continuousOn, fun _ _ => ⟨Set.univ, Filter.univ_mem, {a}, fun _ _ =>
    ⟨a, Finset.mem_singleton_self a, rfl⟩⟩⟩

theorem of_linear (l : E →L[ℝ] F) (s : Set E) : IsPiecewiseAffineOn (fun x => l x) s :=
  of_affineMap (l : E →ₗ[ℝ] F).toAffineMap l.continuous s

theorem of_linearMap [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] F) (s : Set E) :
    IsPiecewiseAffineOn (fun x => l x) s :=
  of_affineMap l.toAffineMap l.continuous_of_finiteDimensional s

theorem add {f g : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun x => f x + g x) s := by
  classical
  refine ⟨hf.1.add hg.1, fun x hx => ?_⟩
  obtain ⟨N, hN, A, hA⟩ := hf.2 x hx
  obtain ⟨M, hM, B, hB⟩ := hg.2 x hx
  refine ⟨N ∩ M, Filter.inter_mem hN hM, Finset.image₂ (fun a b => a + b) A B, ?_⟩
  rintro y ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨a, ha, e⟩ := hA y ⟨h1, h3⟩
  obtain ⟨b, hb, e'⟩ := hB y ⟨h2, h3⟩
  exact ⟨a + b, Finset.mem_image₂_of_mem ha hb, congrArg₂ (· + ·) e e'⟩

/-- On a compact set one finite set of affine maps is enough. -/
theorem exists_finset {f : E → F} {s : Set E} (hs : IsCompact s) (hf : IsPiecewiseAffineOn f s) :
    ∃ A : Finset (E →ᵃ[ℝ] F), ∀ y ∈ s, ∃ a ∈ A, f y = a y := by
  classical
  choose! N hN A hA using hf.2
  obtain ⟨t, ht, hst⟩ := hs.elim_nhds_subcover N hN
  refine ⟨t.biUnion A, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hst hy)
  obtain ⟨a, ha, e⟩ := hA x (ht x hx) y ⟨hyx, hy⟩
  exact ⟨a, Finset.mem_biUnion.2 ⟨x, hx, ha⟩, e⟩

/-- A map that respects sums and multiples up to its value at `0` is affine. -/
theorem of_add_smul [FiniteDimensional ℝ E] {f : E → F}
    (h1 : ∀ x y, f (x + y) = f x + f y - f 0)
    (h2 : ∀ (r : ℝ) x, f (r • x) = r • f x + (1 - r) • f 0) (s : Set E) :
    IsPiecewiseAffineOn f s := by
  have hl : IsLinearMap ℝ fun x => f x - f 0 := by
    refine ⟨fun x y => ?_, fun r x => ?_⟩
    · show f (x + y) - f 0 = f x - f 0 + (f y - f 0)
      rw [h1]
      abel
    · show f (r • x) - f 0 = r • (f x - f 0)
      rw [h2, smul_sub, sub_smul, one_smul]
      abel
  have hc : Continuous fun x => (IsLinearMap.mk' _ hl) x + f 0 :=
    (LinearMap.continuous_of_finiteDimensional (IsLinearMap.mk' _ hl)).add continuous_const
  have k := of_affineMap ((IsLinearMap.mk' _ hl).toAffineMap + AffineMap.const ℝ E (f 0)) hc s
  refine k.congr fun x _ => ?_
  show f x = f x - f 0 + f 0
  rw [sub_add_cancel]

end IsPiecewiseAffineOn

end SmoothCAT
