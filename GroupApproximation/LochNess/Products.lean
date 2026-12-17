import GroupApproximation.LochNess.Circles
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Compactness.Compact

/-!
# Infinite products of homeomorphisms with disjoint supports

`R 0, R 1, ...` are closed subsets of `X`, pairwise disjoint and locally finite, for example rings
around a point of a surface that go to the end of the surface. If `f n` is the identity outside
`R n`, then all `f n` together are one homeomorphism (`exists_product`). A group `Γ` of
homeomorphisms that is given by a local condition contains it.
-/

namespace GroupApproximation.LochNess

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-- `Γ` is given by a local condition: it contains every homeomorphism that agrees near every point
with some element of `Γ`. -/
def IsLocal (Γ : Subgroup (X ≃ₜ X)) : Prop :=
  ∀ h : X ≃ₜ X, (∀ x, ∃ g ∈ Γ, ∀ᶠ y in 𝓝 x, h y = g y) → h ∈ Γ

/-- The homeomorphisms that are the identity outside `K`. -/
def supportedIn (K : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {h | ∀ x, x ∉ K → h x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x hx
    change g (h x) = x
    rw [hh x hx, hg x hx]
  inv_mem' := by
    intro g hg x hx
    change g.symm x = x
    rw [Homeomorph.symm_apply_eq, hg x hx]

theorem apply_mem_iff {K : Set X} {h : X ≃ₜ X} (hh : h ∈ supportedIn K) (x : X) :
    h x ∈ K ↔ x ∈ K := by
  constructor
  · intro h1
    by_contra hx
    rw [hh x hx] at h1
    exact hx h1
  · intro h1
    by_contra hx
    have h2 : h x = x := h.injective (hh (h x) hx)
    rw [h2] at hx
    exact hx h1

section Product

variable {R : ℕ → Set X}

open Classical in
/-- The map that is `f n` on `R n`, for all `n`, and the identity elsewhere. -/
noncomputable def glue (R : ℕ → Set X) (f : ℕ → X ≃ₜ X) (x : X) : X :=
  if h : ∃ n, x ∈ R n then f h.choose x else x

theorem glue_of_mem (hd : Pairwise fun m n => Disjoint (R m) (R n)) (f : ℕ → X ≃ₜ X) {n : ℕ} {x : X}
    (hx : x ∈ R n) : glue R f x = f n x := by
  have h : ∃ n, x ∈ R n := ⟨n, hx⟩
  have h1 : h.choose = n := by
    by_contra hne
    exact disjoint_left.1 (hd hne) h.choose_spec hx
  unfold glue
  rw [dif_pos h, h1]

theorem glue_of_notMem (f : ℕ → X ≃ₜ X) {x : X} (hx : ∀ n, x ∉ R n) : glue R f x = x := by
  unfold glue
  exact dif_neg fun h => hx _ h.choose_spec

/-- Near every point the glued map is one of the `f n`, or the identity. -/
theorem glue_local (hc : ∀ n, IsClosed (R n)) (hd : Pairwise fun m n => Disjoint (R m) (R n))
    (hl : LocallyFinite R) {f : ℕ → X ≃ₜ X} (hf : ∀ n, f n ∈ supportedIn (R n)) (x : X) :
    (∃ n, ∀ᶠ y in 𝓝 x, glue R f y = f n y) ∨ ∀ᶠ y in 𝓝 x, glue R f y = y := by
  by_cases hx : ∃ n, x ∈ R n
  · obtain ⟨n, hn⟩ := hx
    left
    refine ⟨n, ?_⟩
    have h1 : IsClosed (⋃ m : {m : ℕ // m ≠ n}, R m) :=
      (hl.comp_injective Subtype.val_injective).isClosed_iUnion fun m => hc m
    have h2 : x ∉ ⋃ m : {m : ℕ // m ≠ n}, R m := by
      intro h
      obtain ⟨m, hm⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hd m.2) hm hn
    filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy
    by_cases hyn : y ∈ R n
    · exact glue_of_mem hd f hyn
    · rw [hf n y hyn]
      refine glue_of_notMem f fun m hm => ?_
      by_cases e : m = n
      · exact hyn (e ▸ hm)
      · exact hy (mem_iUnion.2 ⟨⟨m, e⟩, hm⟩)
  · right
    have h1 : IsClosed (⋃ m, R m) := hl.isClosed_iUnion hc
    have h2 : x ∉ ⋃ m, R m := fun h => hx (mem_iUnion.1 h)
    filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy
    exact glue_of_notMem f fun m hm => hy (mem_iUnion.2 ⟨m, hm⟩)

theorem continuous_glue (hc : ∀ n, IsClosed (R n)) (hd : Pairwise fun m n => Disjoint (R m) (R n))
    (hl : LocallyFinite R) {f : ℕ → X ≃ₜ X} (hf : ∀ n, f n ∈ supportedIn (R n)) :
    Continuous (glue R f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases glue_local hc hd hl hf x with ⟨n, h⟩ | h
  · exact (f n).continuous.continuousAt.congr (h.mono fun y hy => hy.symm)
  · exact continuousAt_id.congr (h.mono fun y hy => hy.symm)

theorem glue_glue (hd : Pairwise fun m n => Disjoint (R m) (R n)) {f g : ℕ → X ≃ₜ X}
    (hf : ∀ n, f n ∈ supportedIn (R n)) (hgf : ∀ n x, g n (f n x) = x) (x : X) :
    glue R g (glue R f x) = x := by
  by_cases hx : ∃ n, x ∈ R n
  · obtain ⟨n, hn⟩ := hx
    rw [glue_of_mem hd f hn, glue_of_mem hd g ((apply_mem_iff (hf n) x).2 hn), hgf]
  · have hx' : ∀ n, x ∉ R n := fun n hn => hx ⟨n, hn⟩
    rw [glue_of_notMem f hx', glue_of_notMem g hx']

/-- **Infinite products over disjoint closed sets that are locally finite.** -/
theorem exists_product (hc : ∀ n, IsClosed (R n)) (hd : Pairwise fun m n => Disjoint (R m) (R n))
    (hl : LocallyFinite R) {f : ℕ → X ≃ₜ X} (hf : ∀ n, f n ∈ supportedIn (R n)) :
    ∃ F : X ≃ₜ X, (∀ n, ∀ x ∈ R n, F x = f n x) ∧ (∀ x, (∀ n, x ∉ R n) → F x = x) ∧
      ∀ x, (∃ n, ∀ᶠ y in 𝓝 x, F y = f n y) ∨ ∀ᶠ y in 𝓝 x, F y = y := by
  have hf' : ∀ n, (f n)⁻¹ ∈ supportedIn (R n) := fun n => (supportedIn (R n)).inv_mem (hf n)
  let F : X ≃ₜ X :=
    { toFun := glue R f
      invFun := glue R fun n => (f n)⁻¹
      left_inv := glue_glue hd hf fun n x => (f n).symm_apply_apply x
      right_inv := glue_glue hd hf' fun n x => (f n).apply_symm_apply x
      continuous_toFun := continuous_glue hc hd hl hf
      continuous_invFun := continuous_glue hc hd hl hf' }
  exact ⟨F, fun n x hx => glue_of_mem hd f hx, fun x hx => glue_of_notMem f hx,
    glue_local hc hd hl hf⟩

variable {Γ : Subgroup (X ≃ₜ X)} {p : X}

/-- Infinite products in `fixing Γ p`. Let `Γ` be given by a local condition, and let `f n` be the
identity outside `R n`. Then some element of `fixing Γ p` agrees on every `R n` with `f n`. -/
theorem exists_product_fixing (hΓ : IsLocal Γ) (hc : ∀ n, IsClosed (R n))
    (hd : Pairwise fun m n => Disjoint (R m) (R n)) (hl : LocallyFinite R) (f : ℕ → fixing Γ p)
    (hf : ∀ n, toHomeo (f n) ∈ supportedIn (R n)) :
    ∃ F : fixing Γ p, ∀ n, ∀ x ∈ R n, toHomeo F x = toHomeo (f n) x := by
  obtain ⟨F, h1, h2, h3⟩ := exists_product hc hd hl hf
  have hF : F ∈ Γ := by
    refine hΓ F fun x => ?_
    rcases h3 x with ⟨n, h⟩ | h
    · exact ⟨toHomeo (f n), (f n : Γ).2, h⟩
    · exact ⟨1, Γ.one_mem, h⟩
  have hFp : F p = p := by
    by_cases hp : ∃ n, p ∈ R n
    · obtain ⟨n, hn⟩ := hp
      rw [h1 n p hn]
      exact toHomeo_fix (f n)
    · exact h2 p fun n hn => hp ⟨n, hn⟩
  exact ⟨⟨⟨F, hF⟩, hFp⟩, h1⟩

/-- Infinite products of products of `a n` and `b n`, which are the identity outside `R n`, if `Γ`
is given by a local condition. -/
theorem exists_product_closure (hΓ : IsLocal Γ) (hc : ∀ n, IsClosed (R n))
    (hd : Pairwise fun m n => Disjoint (R m) (R n)) (hl : LocallyFinite R)
    {a b : ℕ → fixing Γ p} (ha : ∀ n, toHomeo (a n) ∈ supportedIn (R n))
    (hb : ∀ n, toHomeo (b n) ∈ supportedIn (R n)) (f : ℕ → fixing Γ p)
    (hf : ∀ n, f n ∈ Subgroup.closure ({a n, b n} : Set (fixing Γ p))) :
    ∃ F : fixing Γ p, ∀ n, ∀ x ∈ R n, toHomeo F x = toHomeo (f n) x := by
  refine exists_product_fixing hΓ hc hd hl f fun n => ?_
  let φ : fixing Γ p →* (X ≃ₜ X) := Γ.subtype.comp (fixing Γ p).subtype
  have h1 : Subgroup.closure ({a n, b n} : Set (fixing Γ p)) ≤ (supportedIn (R n)).comap φ := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ha n
    · exact hb n
  exact h1 (hf n)

/-- The assumption `hprod` of the abstract theorem, for the classes of circles `c n` in `R n`, if
`Γ` is given by a local condition. -/
theorem exists_product_of_closure (hΓ : IsLocal Γ) (hc : ∀ n, IsClosed (R n))
    (hd : Pairwise fun m n => Disjoint (R m) (R n)) (hl : LocallyFinite R) {c : ℕ → Set X}
    (hcR : ∀ n, c n ⊆ R n) {a b : ℕ → fixing Γ p} (ha : ∀ n, toHomeo (a n) ∈ supportedIn (R n))
    (hb : ∀ n, toHomeo (b n) ∈ supportedIn (R n)) (f : ℕ → fixing Γ p)
    (hf : ∀ n, f n ∈ Subgroup.closure ({a n, b n} : Set (fixing Γ p))) :
    ∃ F : fixing Γ p, ∀ n, F • base Γ p (c n) = f n • base Γ p (c n) := by
  obtain ⟨F, hF⟩ := exists_product_closure hΓ hc hd hl ha hb f hf
  exact ⟨F, fun n => smul_base_congr fun x hx => hF n x (hcR n hx)⟩

/-- An element with compact support is the identity on almost all sets `R n`. -/
theorem fixed_of_compact (hl : LocallyFinite R) {h : X ≃ₜ X} {K : Set X} (hK : IsCompact K)
    (hh : h ∈ supportedIn K) : ∃ N, ∀ n, N ≤ n → ∀ x ∈ R n, h x = x := by
  obtain ⟨N, hN⟩ := (hl.finite_nonempty_inter_compact hK).bddAbove
  refine ⟨N + 1, fun n hn x hx => hh x fun hxK => ?_⟩
  have h2 : n ≤ N := hN ⟨x, hx, hxK⟩
  omega

/-- An element with compact support fixes the classes of almost all circles `c n`. -/
theorem smul_base_of_compact (hl : LocallyFinite R) {c : ℕ → Set X} (hcR : ∀ n, c n ⊆ R n)
    {h : fixing Γ p} {K : Set X} (hK : IsCompact K) (hh : toHomeo h ∈ supportedIn K) :
    ∃ N, ∀ n, N ≤ n → h • base Γ p (c n) = base Γ p (c n) := by
  obtain ⟨N, hN⟩ := fixed_of_compact hl hK hh
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ∀ x ∈ c n, toHomeo h x = toHomeo (1 : fixing Γ p) x := fun x hx =>
    hN n hn x (hcR n hx)
  have h3 := smul_base_congr h1
  rwa [one_smul] at h3

end Product

end GroupApproximation.LochNess
