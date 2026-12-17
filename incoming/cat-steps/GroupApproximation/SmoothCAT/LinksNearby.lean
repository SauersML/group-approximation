import GroupApproximation.SmoothCAT.ConicPieces
import GroupApproximation.SmoothCAT.SphericalComplex
import GroupApproximation.SmoothCAT.SphericalGlobal
import GroupApproximation.SmoothCAT.SphericalNearby

/-!
# CAT(1) for all links and for all Gram matrices near a given one

`sphericalNearby` says: if neither `L` nor a link in `L` contains an isometric circle of length at most `2π` for
the Gram matrix `G`, then `L` is CAT(1) for all Gram matrices near `G`. Here the same is proved for `L` and all its
links at once (`linksSphericalNearby`).

A link in `L` is `L` itself or a link in the link of a vertex `u` (`IsLinkOf.first`). The matrix of the link of `u`
depends continuously on the matrix of `L`. So the statement follows by induction on the size of the simplices.
-/

open Filter
open scoped Topology

namespace SmoothCAT

/-- A link in `L` is `L` itself or a link in the link of a vertex of `L`. -/
theorem IsLinkOf.first {U : Type*} [DecidableEq U] {L L₁ : Cx U} {G G₁ : Matrix U U ℝ}
    (h : IsLinkOf L G L₁ G₁) : (L₁ = L ∧ G₁ = G) ∨
      ∃ u, {u} ∈ L.faces ∧ IsLinkOf (linkCx L u) (linkMatrix G u) L₁ G₁ := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step w _ hw ih =>
    rcases ih with ⟨e1, e2⟩ | ⟨u, hu, k⟩
    · rw [e1] at hw
      rw [e1, e2]
      exact Or.inr ⟨w, hw, IsLinkOf.refl⟩
    · exact Or.inr ⟨u, hu, IsLinkOf.step w k hw⟩

section Nearby

variable {U : Type} [Fintype U] [DecidableEq U]

/-- The step of the induction: if the statement holds for the links of the vertices, then it holds for `L`. -/
theorem links_nearby_step (h : SphericalNearby) {L : Cx U} {G : Matrix U U ℝ} (hG : IsGram L G)
    (hno : NoCircles L G) (links : ∀ u, {u} ∈ L.faces → ∀ᶠ G' in 𝓝 (linkMatrix G u),
      (∀ a b, G' a b = G' b a) → ∀ L₁ G₁, IsLinkOf (linkCx L u) G' L₁ G₁ → LinkIsSpherical L₁ G₁) :
    ∀ᶠ G' in 𝓝 G, (∀ a b, G' a b = G' b a) → ∀ L₁ G₁, IsLinkOf L G' L₁ G₁ → LinkIsSpherical L₁ G₁ := by
  obtain ⟨κ, hκ, M, -, ev⟩ := hG.exists_good
  have H : Good L κ M G := ev.self_of_nhds hG.symm
  have ev2 : ∀ᶠ G' in 𝓝 G, ∀ u, {u} ∈ L.faces → (∀ a b, G' a b = G' b a) →
      ∀ L₁ G₁, IsLinkOf (linkCx L u) (linkMatrix G' u) L₁ G₁ → LinkIsSpherical L₁ G₁ := by
    refine eventually_all.2 fun u => ?_
    by_cases hu : {u} ∈ L.faces
    · have k := (tendsto_linkMatrix (H.vertex_pos hκ hu)).eventually (links u hu)
      exact k.mono fun _ h' _ hs => h' fun a b => linkMatrix_symm hs u a b
    · exact Eventually.of_forall fun _ h' => absurd h' hu
  filter_upwards [h U L G hG hno, ev2] with _ g1 g2 hs L₁ G₁ hL
  rcases hL.first with ⟨e1, e2⟩ | ⟨u, hu, k⟩
  · rw [e1, e2]
    exact g1 hs
  · exact g2 u hu hs L₁ G₁ k

end Nearby

/-- `LinksSphericalNearby` follows from `SphericalNearby`. -/
theorem linksSphericalNearby_of (h : SphericalNearby) : LinksSphericalNearby := by
  have key : ∀ n : ℕ, ∀ (U : Type) [Fintype U] [DecidableEq U] (L : Cx U) (G : Matrix U U ℝ),
      (∀ s ∈ L.faces, s.card ≤ n) → IsGram L G → NoCircles L G → ∀ᶠ G' in 𝓝 G,
        (∀ a b, G' a b = G' b a) → ∀ L₁ G₁, IsLinkOf L G' L₁ G₁ → LinkIsSpherical L₁ G₁ := by
    intro n
    induction n with
    | zero =>
      intro U _ _ L G hn hG hno
      refine links_nearby_step h hG hno fun u hu => ?_
      have k := hn {u} hu
      rw [Finset.card_singleton] at k
      exact absurd k (by norm_num)
    | succ _ ih =>
      intro U _ _ L G hn hG hno
      refine links_nearby_step h hG hno fun u hu => ?_
      obtain ⟨κ, hκ, M, -, ev⟩ := hG.exists_good
      have H : Good L κ M G := ev.self_of_nhds hG.symm
      refine ih U (linkCx L u) (linkMatrix G u) (fun _ ht => ?_) (hG.link (H.vertex_pos hκ hu))
        (hno.link hu)
      obtain ⟨-, h1, h3⟩ := ht
      have k := hn _ h3
      rw [Finset.card_insert_of_notMem h1] at k
      exact Nat.le_of_succ_le_succ k
  intro U _ _ L G hG hno
  exact key (Fintype.card U) U L G (fun s _ => Finset.card_le_univ s) hG hno

/-- For all Gram matrices near `G` the complex `L` and all its links are CAT(1). -/
theorem linksSphericalNearby : LinksSphericalNearby :=
  linksSphericalNearby_of (sphericalNearby linkMetricExists sphericalOfLocal)

end SmoothCAT
