import Mathlib
import GroupApproximation.LochNess.Circles

/-!
# Lifting homeomorphisms and isotopies through the covering of a free action

`p : E → X` is the covering map of a free action of a group `G` (Mathlib: `IsQuotientCoveringMap p G`), and
`E` is simply connected and locally path connected. In the package on the Loch Ness monster surface `E` is
the upper half-plane.

* `exists_lift`: every homeomorphism of `X` lifts to `E`, with a prescribed value at one point.
* `exists_smul_eq_of_lifts`: two lifts of the same homeomorphism differ by an element of `G`.
* `exists_mulEquiv_of_lifts`: a lift normalizes the action of `G`.
* `exists_isotopy_lift`: an isotopy lifts to an isotopy.
* `exists_lift_commute`: a homeomorphism isotopic to the identity has a lift that commutes with `G`. If the
  isotopy fixes the points of `P`, the lifted isotopy fixes all points over `P`.
-/

open Topology unitInterval

namespace GroupApproximation.LochNess.HalfPlane

section Lifting

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X}

/-- The homeomorphism `k` upstairs is a lift of the homeomorphism `h` downstairs. -/
def Lifts (p : E → X) (k : E ≃ₜ E) (h : X ≃ₜ X) : Prop := ∀ x, p (k x) = h (p x)

theorem Lifts.one : Lifts p 1 1 := fun _ => rfl

theorem Lifts.mul {k k' : E ≃ₜ E} {h h' : X ≃ₜ X} (hk : Lifts p k h) (hk' : Lifts p k' h') :
    Lifts p (k * k') (h * h') := fun x => (hk (k' x)).trans (congrArg h (hk' x))

theorem Lifts.inv {k : E ≃ₜ E} {h : X ≃ₜ X} (hk : Lifts p k h) : Lifts p k⁻¹ h⁻¹ := by
  intro x
  apply h.injective
  have h1 := hk (k⁻¹ x)
  rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at h1
  rw [Homeomorph.inv_apply, Homeomorph.inv_apply, Homeomorph.apply_symm_apply, ← h1]

/-- Two continuous maps into `E` with the same image in `X` differ by an element of `G`. -/
theorem exists_smul_eq {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    (hp : IsQuotientCoveringMap p G) {f f' : A → E} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ x, p (f' x) = p (f x)) : ∃ g : G, ∀ x, f' x = g • f x := by
  have := hp.toContinuousConstSMul
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (h a)
  have hcomp : p ∘ f' = p ∘ fun x => g • f x := by
    funext x
    exact (h x).trans (hp.map_smul g).symm
  exact ⟨g, fun x => congrFun
    (hp.isCoveringMap.eq_of_comp_eq hf' (hf.const_smul g) hcomp a hg.symm) x⟩

/-- Two lifts of the same homeomorphism differ by an element of `G`. -/
theorem exists_smul_eq_of_lifts [ConnectedSpace E] (hp : IsQuotientCoveringMap p G)
    {k k' : E ≃ₜ E} {h : X ≃ₜ X} (hk : Lifts p k h) (hk' : Lifts p k' h) :
    ∃ g : G, ∀ x, k' x = g • k x :=
  exists_smul_eq hp k.continuous k'.continuous fun x => (hk' x).trans (hk x).symm

/-- A lift normalizes the action of `G`: it induces an automorphism of `G`. -/
theorem exists_mulEquiv_of_lifts [ConnectedSpace E] (hp : IsQuotientCoveringMap p G)
    {k : E ≃ₜ E} {h : X ≃ₜ X} (hk : Lifts p k h) :
    ∃ φ : G ≃* G, ∀ g x, k (g • x) = φ g • k x := by
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  have key : ∀ {k : E ≃ₜ E} {h : X ≃ₜ X}, Lifts p k h → ∀ g : G, ∃ g' : G, ∀ x,
      k (g • x) = g' • k x := by
    intro k h hk g
    refine exists_smul_eq hp k.continuous (k.continuous.comp (continuous_const_smul g)) fun x => ?_
    calc p (k (g • x)) = h (p (g • x)) := hk _
      _ = h (p x) := congrArg h (hp.map_smul g)
      _ = p (k x) := (hk x).symm
  choose φ hφ using key hk
  choose ψ hψ using key hk.inv
  have h1 : ∀ g, ψ (φ g) = g := by
    intro g
    apply IsCancelSMul.right_cancel _ _ a
    calc ψ (φ g) • a = ψ (φ g) • k⁻¹ (k a) := by
          rw [Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
      _ = k⁻¹ (φ g • k a) := (hψ _ _).symm
      _ = k⁻¹ (k (g • a)) := by rw [hφ]
      _ = g • a := by rw [Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
  have h2 : ∀ g, φ (ψ g) = g := by
    intro g
    apply IsCancelSMul.right_cancel _ _ a
    calc φ (ψ g) • a = φ (ψ g) • k (k⁻¹ a) := by
          rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply]
      _ = k (ψ g • k⁻¹ a) := (hφ _ _).symm
      _ = k (k⁻¹ (g • a)) := by rw [hψ]
      _ = g • a := by rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply]
  have h3 : ∀ g g', φ (g * g') = φ g * φ g' := by
    intro g g'
    apply IsCancelSMul.right_cancel _ _ (k a)
    calc φ (g * g') • k a = k (g • g' • a) := by rw [← hφ, mul_smul]
      _ = (φ g * φ g') • k a := by rw [hφ, hφ, mul_smul]
  exact ⟨{ toFun := φ, invFun := ψ, left_inv := h1, right_inv := h2, map_mul' := h3 }, hφ⟩

/-- Along a lifted isotopy the induced automorphism of `G` does not change. -/
theorem isotopy_lift_smul (hp : IsQuotientCoveringMap p G) {H : I → (X ≃ₜ X)}
    {K : I → (E ≃ₜ E)} (hK : Continuous fun q : I × E => K q.1 q.2)
    (hKH : ∀ t, Lifts p (K t) (H t)) {g g' : G} (h0 : ∀ x, K 0 (g • x) = g' • K 0 x)
    (t : I) (x : E) : K t (g • x) = g' • K t x := by
  have := hp.toContinuousConstSMul
  have h1 : Continuous fun s : I => K s (g • x) :=
    hK.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun s : I => K s x := hK.comp (continuous_id.prodMk continuous_const)
  have he : (p ∘ fun s : I => K s (g • x)) = p ∘ fun s : I => g' • K s x := by
    funext s
    calc p (K s (g • x)) = H s (p (g • x)) := hKH s _
      _ = H s (p x) := congrArg (H s) (hp.map_smul g)
      _ = p (K s x) := (hKH s x).symm
      _ = p (g' • K s x) := (hp.map_smul g').symm
  exact congrFun (hp.isCoveringMap.eq_of_comp_eq h1 (h2.const_smul g') he 0 (h0 x)) t

/-- A lifted isotopy that starts at the identity fixes all points over a point that stays fixed. -/
theorem isotopy_lift_fix (hp : IsQuotientCoveringMap p G) {H : I → (X ≃ₜ X)}
    {K : I → (E ≃ₜ E)} (hK : Continuous fun q : I × E => K q.1 q.2)
    (hKH : ∀ t, Lifts p (K t) (H t)) (h0 : K 0 = 1) {x : E} (hx : ∀ t, H t (p x) = p x)
    (t : I) : K t x = x := by
  have h1 : Continuous fun s : I => K s x := hK.comp (continuous_id.prodMk continuous_const)
  have he : (p ∘ fun s : I => K s x) = p ∘ fun _ : I => x := by
    funext s
    exact (hKH s x).trans (hx s)
  have h2 : K 0 x = x := by rw [h0, Homeomorph.one_apply]
  exact congrFun (hp.isCoveringMap.eq_of_comp_eq h1 continuous_const he 0 h2) t

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- Every homeomorphism of `X` lifts, with a prescribed value at one point. -/
theorem exists_lift (hp : IsQuotientCoveringMap p G) (h : X ≃ₜ X) (x y : E)
    (hxy : p y = h (p x)) : ∃ k : E ≃ₜ E, Lifts p k h ∧ k x = y := by
  have cov := hp.isCoveringMap
  have hyx : p x = h.symm (p y) := by rw [hxy, Homeomorph.symm_apply_apply]
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun z => h (p z), h.continuous.comp hp.continuous⟩ x y hxy
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun z => h.symm (p z), h.symm.continuous.comp hp.continuous⟩ y x hyx
  have hf' : ∀ z, p (f z) = h (p z) := fun z => congrFun hf z
  have hg' : ∀ z, p (g z) = h.symm (p z) := fun z => congrFun hg z
  have hgf : (g ∘ f : E → E) = id := by
    refine cov.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id ?_ x ?_
    · funext z
      change p (g (f z)) = p z
      rw [hg', hf', Homeomorph.symm_apply_apply]
    · change g (f x) = x
      rw [hf0, hg0]
  have hfg : (f ∘ g : E → E) = id := by
    refine cov.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id ?_ y ?_
    · funext z
      change p (f (g z)) = p z
      rw [hf', hg', Homeomorph.apply_symm_apply]
    · change f (g y) = y
      rw [hg0, hf0]
  exact ⟨{ toFun := f, invFun := g, left_inv := congrFun hgf, right_inv := congrFun hfg,
           continuous_toFun := f.continuous, continuous_invFun := g.continuous }, hf', hf0⟩

/-- Every homeomorphism of `X` lifts. -/
theorem exists_lifts (hp : IsQuotientCoveringMap p G) (h : X ≃ₜ X) :
    ∃ k : E ≃ₜ E, Lifts p k h := by
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  obtain ⟨y, hy⟩ := hp.surjective (h (p x))
  obtain ⟨k, hk, -⟩ := exists_lift hp h x y hy
  exact ⟨k, hk⟩

/-- Every isotopy of `X` lifts, with a prescribed lift at time `0`. -/
theorem exists_isotopy_lift (hp : IsQuotientCoveringMap p G) {H : I → (X ≃ₜ X)}
    (hH : Continuous fun q : I × X => H q.1 q.2) {k : E ≃ₜ E} (hk : Lifts p k (H 0)) :
    ∃ K : I → (E ≃ₜ E), Continuous (fun q : I × E => K q.1 q.2) ∧ K 0 = k ∧
      ∀ t, Lifts p (K t) (H t) := by
  have cov := hp.isCoveringMap
  let HE : C(I × E, X) := ⟨fun q => H q.1 (p q.2),
    hH.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
  let k0 : C(E, E) := ⟨k, k.continuous⟩
  have h0 : ∀ a, HE (0, a) = p (k0 a) := fun a => (hk a).symm
  let L : C(I × E, E) := cov.liftHomotopy HE k0 h0
  have hL : ∀ t x, p (L (t, x)) = H t (p x) := fun t x =>
    congrFun (cov.liftHomotopy_lifts HE k0 h0) (t, x)
  have hL0 : ∀ x, L (0, x) = k x := fun x => cov.liftHomotopy_zero HE k0 h0 x
  have key : ∀ t, ∃ k' : E ≃ₜ E, ∀ x, k' x = L (t, x) := by
    intro t
    obtain ⟨a⟩ := (inferInstance : Nonempty E)
    obtain ⟨k', hk', hk'a⟩ := exists_lift hp (H t) a (L (t, a)) (hL t a)
    have hc : Continuous fun x => L (t, x) :=
      L.continuous.comp (continuous_const.prodMk continuous_id)
    have he : p ∘ k' = p ∘ fun x => L (t, x) := by
      funext x
      exact (hk' x).trans (hL t x).symm
    exact ⟨k', fun x => congrFun (cov.eq_of_comp_eq k'.continuous hc he a hk'a) x⟩
  choose K hK using key
  refine ⟨K, ?_, ?_, ?_⟩
  · have : (fun q : I × E => K q.1 q.2) = L := by
      funext q
      exact hK q.1 q.2
    rw [this]
    exact L.continuous
  · ext x
    exact (hK 0 x).trans (hL0 x)
  · intro t x
    rw [hK]
    exact hL t x

/-- An isotopy that starts at the identity lifts to one that starts at the identity and commutes
with `G` at all times. -/
theorem exists_isotopy_lift_commute (hp : IsQuotientCoveringMap p G) {H : I → (X ≃ₜ X)}
    (hH : Continuous fun q : I × X => H q.1 q.2) (h0 : H 0 = 1) :
    ∃ K : I → (E ≃ₜ E), Continuous (fun q : I × E => K q.1 q.2) ∧ K 0 = 1 ∧
      (∀ t, Lifts p (K t) (H t)) ∧ ∀ t (g : G) x, K t (g • x) = g • K t x := by
  obtain ⟨K, hK, hK0, hKH⟩ := exists_isotopy_lift hp hH (k := 1)
    (by rw [h0]; exact Lifts.one)
  refine ⟨K, hK, hK0, hKH, fun t g x => isotopy_lift_smul hp hK hKH (fun y => ?_) t x⟩
  rw [hK0, Homeomorph.one_apply, Homeomorph.one_apply]

/-- A homeomorphism that is isotopic to the identity has a lift that commutes with `G`. If the isotopy
fixes the points of `P`, then the lift is isotopic to the identity by an isotopy that fixes all points
over `P`. -/
theorem exists_lift_commute (hp : IsQuotientCoveringMap p G) {P : Set X} {h : X ≃ₜ X}
    (hh : h ∈ isotopic P) :
    ∃ k ∈ isotopic (p ⁻¹' P), Lifts p k h ∧ ∀ (g : G) x, k (g • x) = g • k x := by
  obtain ⟨H, hH, h0, h1, hP⟩ := hh
  obtain ⟨K, hK, hK0, hKH, hc⟩ := exists_isotopy_lift_commute hp hH h0
  have h2 := hKH 1
  rw [h1] at h2
  exact ⟨K 1, ⟨K, hK, hK0, rfl, fun t x hx =>
    isotopy_lift_fix hp hK hKH hK0 (fun s => hP s _ hx) t⟩, h2, hc 1⟩

/-- For a homeomorphism isotopic to the identity every lift acts on `G` by conjugation with one
element. -/
theorem exists_conj_of_isotopic (hp : IsQuotientCoveringMap p G) {P : Set X} {h : X ≃ₜ X}
    (hh : h ∈ isotopic P) {k : E ≃ₜ E} (hk : Lifts p k h) :
    ∃ c : G, ∀ (g : G) x, k (g • x) = (c * g * c⁻¹) • k x := by
  obtain ⟨k', -, hk', hc⟩ := exists_lift_commute hp hh
  obtain ⟨c, hck⟩ := exists_smul_eq_of_lifts hp hk' hk
  refine ⟨c, fun g x => ?_⟩
  rw [hck, hck, hc, mul_smul, mul_smul, inv_smul_smul]

/-- If `h` and `h'` differ by an isotopy, every lift of `h` acts on `G` like some lift of `h'`. -/
theorem exists_lifts_same_action (hp : IsQuotientCoveringMap p G) {P : Set X} {h h' : X ≃ₜ X}
    (hh : h' * h⁻¹ ∈ isotopic P) {k : E ≃ₜ E} (hk : Lifts p k h) :
    ∃ k' : E ≃ₜ E, Lifts p k' h' ∧
      ∀ (g g' : G), (∀ x, k (g • x) = g' • k x) → ∀ x, k' (g • x) = g' • k' x := by
  obtain ⟨j, -, hj, hc⟩ := exists_lift_commute hp hh
  refine ⟨j * k, ?_, fun g g' hgg' x => ?_⟩
  · have h1 := hj.mul hk
    rwa [inv_mul_cancel_right] at h1
  · rw [Homeomorph.mul_apply, Homeomorph.mul_apply, hgg', hc]

end Lifting

end GroupApproximation.LochNess.HalfPlane
