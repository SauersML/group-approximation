import GroupApproximation.Dye.Quasitiling
import Mathlib

/-!
# A patch that fills all large invariant sets

A *patch* is a finite family `V` of finite subsets of a group `G`; a copy of it in `F` moves every
member by a right translation, so that the images are disjoint and lie in `F`.  In an infinite
amenable group there are for all `K` and `ε` a patch with `(K, ε)`-invariant members such that
disjoint copies of it fill every sufficiently invariant finite set up to the share `ε`
(`exists_fills`).

By the quasi-tiling theorem every invariant set is tiled, up to a small share, by finitely many
shapes.  The numbers of tiles of the shapes, relative to the size of the set, are rounded; one of
the finitely many results occurs for sets `S` that are as invariant as we like.  The patch is the
family of tiles of one such set `F₀`, without the rare shapes.  A second use of the quasi-tiling
theorem, now with the sets `S` as shapes, shows that every invariant set has nearly the same
relative numbers of tiles as `F₀`.
-/

open Finset

namespace NoQuantitativeDye

variable {G : Type} [Group G]

/-- Disjoint copies of the patch `V` fill every sufficiently invariant set up to the share `ε`. -/
def Fills {m : ℕ} (V : Fin m → Finset G) (ε : ℝ) : Prop :=
  ∃ (K : Finset G) (δ : ℝ), 0 < δ ∧ ∀ F, Invariant K δ F → ∃ (n : ℕ) (c : Fin n → Fin m → G),
    (∀ a i, tile (V i) (c a i) ⊆ F) ∧
    (Pairwise fun p q : Fin n × Fin m ↦
      Disjoint (tile (V p.2) (c p.1 p.2)) (tile (V q.2) (c q.1 q.2))) ∧
    (1 - ε) * #F ≤ n * ∑ i, (#(V i) : ℝ)

/-! ### Translates, large sets, large subsets -/

theorem mul_mem_tile {S : Finset G} {s : G} (hs : s ∈ S) (c : G) : s * c ∈ tile S c :=
  mem_tile.2 (by rwa [mul_inv_cancel_right])

theorem tile_tile (S : Finset G) (c d : G) : tile (tile S c) d = tile S (c * d) := by
  ext g
  rw [mem_tile, mem_tile, mem_tile, mul_inv_rev, mul_assoc]

theorem tile_one (S : Finset G) : tile S 1 = S := by
  ext g
  rw [mem_tile, inv_one, mul_one]

open Classical in
/-- A set that is very invariant under `K` has at least as many points as `K`. -/
theorem Invariant.card_le_card {K F : Finset G} {δ : ℝ} (h : Invariant K δ F)
    (hK : (#K : ℝ) * δ < 1) : #K ≤ #F := by
  have h1 : (#(K.biUnion fun k ↦ {f ∈ F | k * f ∉ F}) : ℝ) ≤ #K * (δ * #F) := by
    calc (#(K.biUnion fun k ↦ {f ∈ F | k * f ∉ F}) : ℝ)
        ≤ ∑ k ∈ K, (#{f ∈ F | k * f ∉ F} : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ #K • (δ * #F) := sum_le_card_nsmul K _ _ fun k hk ↦
          h.card_le hk fun f hf ↦ mem_filter.1 hf
      _ = #K * (δ * #F) := nsmul_eq_mul _ _
  have h2 : (0 : ℝ) < #F := Nat.cast_pos.2 h.1.card_pos
  have h3 := mul_lt_mul_of_pos_right hK h2
  have h4 : (#(K.biUnion fun k ↦ {f ∈ F | k * f ∉ F}) : ℝ) < #F := by linarith
  obtain ⟨f, hf, h5⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.1 h4)
  refine card_le_card_of_injOn (fun k ↦ k * f) (fun k hk ↦ ?_) fun a _ b _ h ↦ mul_right_cancel h
  by_contra h6
  exact h5 (mem_biUnion.2
    ⟨k, mem_coe.1 hk, mem_filter.2 ⟨hf, fun h7 ↦ h6 (mem_coe.2 h7)⟩⟩)

open Classical in
/-- A subset that contains nearly all points of an invariant set is invariant. -/
theorem Invariant.of_subset {K S P : Finset G} {η ε : ℝ} (h : Invariant K η S) (hPS : P ⊆ S)
    (hη : η < 1) (hP : (1 - η) * #S ≤ #P) (hε : 2 * η ≤ ε * (1 - η)) (h0 : 0 ≤ ε) :
    Invariant K ε P := by
  have hS0 : (0 : ℝ) < #S := Nat.cast_pos.2 h.1.card_pos
  have hP0 : (0 : ℝ) < #P := lt_of_lt_of_le (mul_pos (by linarith) hS0) hP
  refine invariant_of_card_le (card_pos.1 (Nat.cast_pos.1 hP0)) fun k hk B hB ↦ ?_
  have h1 : (#{f ∈ B | k * f ∉ S} : ℝ) ≤ η * #S := h.card_le hk fun f hf ↦
    ⟨hPS (hB f (mem_filter.1 hf).1).1, (mem_filter.1 hf).2⟩
  have h2 : #{f ∈ B | k * f ∈ S} ≤ #(S \ P) := by
    refine card_le_card_of_injOn (fun f ↦ k * f) (fun f hf ↦ ?_) fun a _ b _ h ↦ mul_left_cancel h
    have h3 := mem_filter.1 (mem_coe.1 hf)
    exact mem_coe.2 (mem_sdiff.2 ⟨h3.2, (hB f h3.1).2⟩)
  have h3 : #{f ∈ B | k * f ∈ S} + #{f ∈ B | k * f ∉ S} = #B :=
    card_filter_add_card_filter_not _
  have h4 : #(S \ P) + #P = #S := card_sdiff_add_card_eq_card hPS
  have h2' : (#{f ∈ B | k * f ∈ S} : ℝ) ≤ #(S \ P) := Nat.cast_le.2 h2
  have h3' : (#{f ∈ B | k * f ∈ S} : ℝ) + #{f ∈ B | k * f ∉ S} = #B := by exact_mod_cast h3
  have h4' : (#(S \ P) : ℝ) + #P = #S := by exact_mod_cast h4
  have h5 := mul_le_mul_of_nonneg_left hP h0
  have h6 := mul_le_mul_of_nonneg_right hε hS0.le
  linarith

/-! ### Cofinal families -/

open Classical in
theorem cofinal_invariant (h : Cofinal (Set.univ : Set (Finset G))) (K : Finset G) {δ : ℝ}
    (hδ : 0 < δ) : Cofinal {F | Invariant K δ F} := by
  intro K' δ' hδ'
  obtain ⟨F, -, hF⟩ := h (K ∪ K') (min δ δ') (lt_min hδ hδ')
  exact ⟨F, hF.mono subset_union_left (min_le_left _ _),
    hF.mono subset_union_right (min_le_right _ _)⟩

open Classical in
/-- If a cofinal family is coloured with finitely many colours, one colour is cofinal. -/
theorem Cofinal.exists_colour {𝓕 : Set (Finset G)} (h : Cofinal 𝓕) {β : Type*} [Finite β]
    (col : Finset G → β) : ∃ b, Cofinal {F | F ∈ 𝓕 ∧ col F = b} := by
  by_contra hcon
  have h1 : ∀ b, ∃ (K : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ F, F ∈ 𝓕 → col F = b → ¬Invariant K δ F := by
    intro b
    by_contra h2
    refine hcon ⟨b, fun K δ hδ ↦ ?_⟩
    by_contra h3
    exact h2 ⟨K, δ, hδ, fun F hF hb hI ↦ h3 ⟨F, ⟨hF, hb⟩, hI⟩⟩
  choose K δ hδ hbad using h1
  have : Nonempty β := ⟨col ∅⟩
  have : Fintype β := Fintype.ofFinite β
  obtain ⟨b₀, hb₀⟩ := Finite.exists_min δ
  obtain ⟨F, hF, hI⟩ := h (univ.biUnion K) (δ b₀) (hδ b₀)
  exact hbad (col F) F hF rfl
    (hI.mono (subset_biUnion_of_mem K (mem_univ (col F))) (hb₀ (col F)))

/-! ### Tilings by finitely many shapes -/

/-- `Q` is a set of pairs (shape, translation) with shapes in `𝓣` that gives disjoint subsets
of `F`. -/
def Tiling (𝓣 : Finset (Finset G)) (F : Finset G) (Q : Finset (Finset G × G)) : Prop :=
  (∀ p ∈ Q, p.1 ∈ 𝓣 ∧ tile p.1 p.2 ⊆ F) ∧
    (Q : Set (Finset G × G)).PairwiseDisjoint fun p ↦ tile p.1 p.2

open Classical in
/-- The number of tiles of the shape `T`. -/
noncomputable def numTiles (Q : Finset (Finset G × G)) (T : Finset G) : ℕ :=
  #{p ∈ Q | p.1 = T}

theorem Tiling.disjoint {𝓣 : Finset (Finset G)} {F : Finset G} {Q : Finset (Finset G × G)}
    (h : Tiling 𝓣 F Q) {p q : Finset G × G} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) :
    Disjoint (tile p.1 p.2) (tile q.1 q.2) :=
  h.2 (mem_coe.2 hp) (mem_coe.2 hq) hpq

theorem Tiling.numTiles_le {𝓣 : Finset (Finset G)} {F : Finset G} {Q : Finset (Finset G × G)}
    (h : Tiling 𝓣 F Q) (h𝓣 : ∀ T ∈ 𝓣, T.Nonempty) (T : Finset G) : numTiles Q T ≤ #F := by
  classical
  have h1 : ∀ p ∈ Q, ∃ g, g ∈ tile p.1 p.2 := by
    intro p hp
    obtain ⟨t, ht⟩ := h𝓣 _ (h.1 p hp).1
    exact ⟨_, mul_mem_tile ht p.2⟩
  choose! x hx using h1
  have h2 : #Q ≤ #F := by
    refine card_le_card_of_injOn x (fun p hp ↦ ?_) fun p hp q hq hpq ↦ ?_
    · exact mem_coe.2 ((h.1 p (mem_coe.1 hp)).2 (hx p (mem_coe.1 hp)))
    · by_contra hne
      have h3 := hx q (mem_coe.1 hq)
      rw [← hpq] at h3
      exact Finset.disjoint_left.1 (h.disjoint (mem_coe.1 hp) (mem_coe.1 hq) hne)
        (hx p (mem_coe.1 hp)) h3
  exact (card_filter_le _ _).trans h2

theorem Tiling.numTiles_eq_zero {𝓣 : Finset (Finset G)} {F : Finset G}
    {Q : Finset (Finset G × G)} (h : Tiling 𝓣 F Q) {T : Finset G} (hT : T ∉ 𝓣) :
    numTiles Q T = 0 := by
  classical
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun p hp ↦ hT ?_)
  have h1 := mem_filter.1 hp
  have h2 := (h.1 p h1.1).1
  rwa [h1.2] at h2

open Classical in
/-- The first use of the quasi-tiling theorem: finitely many invariant shapes tile every
sufficiently invariant set up to the share `ε / 6`. -/
theorem exists_tilings (h : Cofinal (Set.univ : Set (Finset G))) (K : Finset G) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (𝓣 : Finset (Finset G)) (K₁ : Finset G) (δ₁ : ℝ), 0 < δ₁ ∧ (∀ T ∈ 𝓣, Invariant K ε T) ∧
      ∀ F, Invariant K₁ δ₁ F →
        ∃ Q, Tiling 𝓣 F Q ∧ (1 - ε / 6) * #F ≤ ∑ p ∈ Q, (#p.1 : ℝ) := by
  have h2 : 0 < ε / 6 := by linarith
  obtain ⟨𝓢, K₁, δ₁, h𝓢, hδ₁, hQ⟩ :=
    exists_quasitiling (cofinal_invariant h K h2) h2 (by linarith)
  refine ⟨𝓢.biUnion fun S ↦ {T ∈ S.powerset | (1 - ε / 6) * #S ≤ #T}, K₁, δ₁, hδ₁, ?_, ?_⟩
  · intro T hT
    obtain ⟨S, hS, h3⟩ := mem_biUnion.1 hT
    obtain ⟨h4, h5⟩ := mem_filter.1 h3
    have h6 : Invariant K (ε / 6) S := h𝓢 (mem_coe.2 hS)
    have h7 := mul_le_mul_of_nonneg_left h1 h0.le
    exact h6.of_subset (mem_powerset.1 h4) (by linarith) h5 (by linarith) h0.le
  · intro F hF
    obtain ⟨𝓟, hd, hP, hsum⟩ := hQ F hF
    have h3 : ∀ P ∈ 𝓟, ∃ p : Finset G × G,
        p.1 ∈ 𝓢.biUnion (fun S ↦ {T ∈ S.powerset | (1 - ε / 6) * #S ≤ #T}) ∧
        tile p.1 p.2 = P := by
      intro P hP'
      obtain ⟨-, S, hS, c, h4, h5⟩ := hP P hP'
      have h6 : tile P c⁻¹ ⊆ S := by
        intro g hg
        have h7 := mem_tile.1 (h4 (mem_tile.1 hg))
        rwa [inv_inv, mul_inv_cancel_right] at h7
      have h7 : (1 - ε / 6) * #S ≤ #(tile P c⁻¹) := by rwa [card_tile]
      have h8 : tile (tile P c⁻¹) c = P := by rw [tile_tile, inv_mul_cancel, tile_one]
      exact ⟨(tile P c⁻¹, c),
        mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_powerset.2 h6, h7⟩⟩, h8⟩
    choose! f hf using h3
    have hinj : Set.InjOn f 𝓟 := by
      intro P h4 P' h5 h6
      have h7 := (hf P (mem_coe.1 h4)).2
      rw [h6, (hf P' (mem_coe.1 h5)).2] at h7
      exact h7.symm
    refine ⟨𝓟.image f, ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨P, h4, rfl⟩ := mem_image.1 hp
      refine ⟨(hf P h4).1, ?_⟩
      rw [(hf P h4).2]
      exact (hP P h4).1
    · intro p hp q hq hpq
      obtain ⟨P, h4, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨P', h5, rfl⟩ := mem_image.1 (mem_coe.1 hq)
      have h6 : Disjoint P P' :=
        hd (mem_coe.2 h4) (mem_coe.2 h5) fun h7 ↦ hpq (congrArg f h7)
      have h7 : Disjoint (tile (f P).1 (f P).2) (tile (f P').1 (f P').2) := by
        rwa [(hf P h4).2, (hf P' h5).2]
      exact h7
    · rw [sum_image hinj]
      refine hsum.trans_eq (sum_congr rfl fun P h4 ↦ ?_)
      have h5 := card_tile (f P).1 (f P).2
      rw [(hf P h4).2] at h5
      exact congrArg Nat.cast h5

/-! ### Tiles that survive in a large part of a translate -/

open Classical in
/-- If `S` is tiled and `P` is any set, the tiles of `S c` that lie in `P` give a tiling of `P`.
Every missing point of `S c` destroys at most one tile. -/
theorem Tiling.restrict {𝓣 : Finset (Finset G)} {S : Finset G} {Q : Finset (Finset G × G)}
    (h : Tiling 𝓣 S Q) (P : Finset G) (c : G) :
    ∃ R, Tiling 𝓣 P R ∧ ∀ T, numTiles Q T ≤ numTiles R T + #(tile S c \ P) := by
  have hinj : Function.Injective fun p : Finset G × G ↦ (p.1, p.2 * c) := by
    intro p q h
    have h1 : (p.1, p.2 * c) = (q.1, q.2 * c) := h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext h2 (mul_right_cancel h3)
  have hback : ∀ (p : Finset G × G) (g : G), g ∈ tile p.1 (p.2 * c) → g * c⁻¹ ∈ tile p.1 p.2 := by
    intro p g hg
    have h1 := mem_tile.1 hg
    rw [mul_inv_rev, ← mul_assoc] at h1
    exact mem_tile.2 h1
  have hdis : ∀ p ∈ Q, ∀ q ∈ Q, ∀ g, g ∈ tile p.1 (p.2 * c) → g ∈ tile q.1 (q.2 * c) → p = q := by
    intro p hp q hq g h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (h.disjoint hp hq hne) (hback p g h1) (hback q g h2)
  refine ⟨{p ∈ Q | tile p.1 (p.2 * c) ⊆ P}.image fun p ↦ (p.1, p.2 * c), ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact ⟨(h.1 p h1).1, h2⟩
  · intro r hr r' hr' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hr)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hr')
    have h1 : Disjoint (tile p.1 (p.2 * c)) (tile q.1 (q.2 * c)) := by
      refine Finset.disjoint_left.2 fun g h2 h3 ↦ hne ?_
      rw [hdis p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 g h2 h3]
    exact h1
  · intro T
    have h1 : ∀ p ∈ {p ∈ Q | p.1 = T ∧ ¬tile p.1 (p.2 * c) ⊆ P},
        ∃ g, g ∈ tile p.1 (p.2 * c) ∧ g ∉ P := fun p hp ↦
      Finset.not_subset.1 (mem_filter.1 hp).2.2
    choose! x hx using h1
    have h2 : #{p ∈ Q | p.1 = T ∧ ¬tile p.1 (p.2 * c) ⊆ P} ≤ #(tile S c \ P) := by
      refine card_le_card_of_injOn x (fun p hp ↦ ?_) fun p hp q hq hpq ↦ ?_
      · have h3 := hx p (mem_coe.1 hp)
        have h4 := (h.1 p (mem_filter.1 (mem_coe.1 hp)).1).2 (hback p _ h3.1)
        exact mem_coe.2 (mem_sdiff.2 ⟨mem_tile.2 h4, h3.2⟩)
      · have h3 := (hx q (mem_coe.1 hq)).1
        rw [← hpq] at h3
        exact hdis p (mem_filter.1 (mem_coe.1 hp)).1 q (mem_filter.1 (mem_coe.1 hq)).1 (x p)
          (hx p (mem_coe.1 hp)).1 h3
    have h3 : #{p ∈ Q | p.1 = T ∧ tile p.1 (p.2 * c) ⊆ P} ≤
        numTiles ({p ∈ Q | tile p.1 (p.2 * c) ⊆ P}.image fun p ↦ (p.1, p.2 * c)) T := by
      refine card_le_card_of_injOn (fun p ↦ (p.1, p.2 * c)) (fun p hp ↦ ?_) hinj.injOn
      obtain ⟨h4, h5, h6⟩ := mem_filter.1 (mem_coe.1 hp)
      exact mem_coe.2 (mem_filter.2 ⟨mem_image.2 ⟨p, mem_filter.2 ⟨h4, h6⟩, rfl⟩, h5⟩)
    have h4 : numTiles Q T ≤ #{p ∈ Q | p.1 = T ∧ tile p.1 (p.2 * c) ⊆ P} +
        #{p ∈ Q | p.1 = T ∧ ¬tile p.1 (p.2 * c) ⊆ P} := by
      refine (card_le_card fun p hp ↦ ?_).trans (card_union_le _ _)
      obtain ⟨h5, h6⟩ := mem_filter.1 hp
      by_cases h7 : tile p.1 (p.2 * c) ⊆ P
      · exact mem_union.2 (Or.inl (mem_filter.2 ⟨h5, h6, h7⟩))
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨h5, h6, h7⟩))
    exact h4.trans (Nat.add_le_add h3 h2)

open Classical in
/-- Tilings of disjoint subsets of `F` give together a tiling of `F`. -/
theorem tiling_biUnion {𝓣 : Finset (Finset G)} (h𝓣 : ∀ T ∈ 𝓣, T.Nonempty) {F : Finset G}
    {𝓟 : Finset (Finset G)} (hd : (𝓟 : Set (Finset G)).PairwiseDisjoint id)
    (hPF : ∀ P ∈ 𝓟, P ⊆ F) {R : Finset G → Finset (Finset G × G)}
    (hR : ∀ P ∈ 𝓟, Tiling 𝓣 P (R P)) :
    Tiling 𝓣 F (𝓟.biUnion R) ∧ ∀ T, numTiles (𝓟.biUnion R) T = ∑ P ∈ 𝓟, numTiles (R P) T := by
  have hdis : ∀ P ∈ 𝓟, ∀ P' ∈ 𝓟, P ≠ P' → ∀ p ∈ R P, ∀ q ∈ R P',
      Disjoint (tile p.1 p.2) (tile q.1 q.2) := by
    intro P hP P' hP' hne p hp q hq
    have h1 : Disjoint P P' := hd (mem_coe.2 hP) (mem_coe.2 hP') hne
    exact disjoint_of_subset_left ((hR P hP).1 p hp).2
      (disjoint_of_subset_right ((hR P' hP').1 q hq).2 h1)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨P, hP, h1⟩ := mem_biUnion.1 hp
    exact ⟨((hR P hP).1 p h1).1, ((hR P hP).1 p h1).2.trans (hPF P hP)⟩
  · intro p hp q hq hne
    obtain ⟨P, hP, h1⟩ := mem_biUnion.1 (mem_coe.1 hp)
    obtain ⟨P', hP', h2⟩ := mem_biUnion.1 (mem_coe.1 hq)
    by_cases h3 : P = P'
    · rw [← h3] at h2
      exact (hR P hP).disjoint h1 h2 hne
    · exact hdis P hP P' hP' h3 p h1 q h2
  · intro T
    have h1 : (𝓟 : Set (Finset G)).PairwiseDisjoint fun P ↦ {p ∈ R P | p.1 = T} := by
      intro P hP P' hP' hne
      have h2 : Disjoint {p ∈ R P | p.1 = T} {p ∈ R P' | p.1 = T} := by
        refine Finset.disjoint_left.2 fun p h3 h4 ↦ ?_
        have h5 := (mem_filter.1 h3).1
        obtain ⟨t, ht⟩ := h𝓣 _ ((hR P (mem_coe.1 hP)).1 p h5).1
        exact Finset.disjoint_left.1
          (hdis P (mem_coe.1 hP) P' (mem_coe.1 hP') hne p h5 p (mem_filter.1 h4).1)
          (mul_mem_tile ht p.2) (mul_mem_tile ht p.2)
      exact h2
    unfold numTiles
    rw [filter_biUnion, card_biUnion h1]

open Classical in
/-- The second use of the quasi-tiling theorem: if the sets of a cofinal family have at least the
relative numbers of tiles `v T - ζ`, then every sufficiently invariant set has nearly so many. -/
theorem exists_many_tiles {𝓣 : Finset (Finset G)} (h𝓣 : ∀ T ∈ 𝓣, T.Nonempty)
    {𝓕 : Set (Finset G)} (h : Cofinal 𝓕) {Q : Finset G → Finset (Finset G × G)}
    (hQ : ∀ S ∈ 𝓕, Tiling 𝓣 S (Q S)) {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1 / 2) (v : Finset G → ℝ)
    (hv : ∀ S ∈ 𝓕, ∀ T, (v T - ζ) * #S ≤ numTiles (Q S) T) :
    ∃ (K : Finset G) (δ : ℝ), 0 < δ ∧ ∀ F, Invariant K δ F → ∃ R, Tiling 𝓣 F R ∧
      ∀ T, 2 * ζ ≤ v T → (v T - 2 * ζ) * ((1 - ζ) * #F) ≤ numTiles R T := by
  obtain ⟨𝓢, K, δ, h𝓢, hδ, hq⟩ := exists_quasitiling h h0 h1
  refine ⟨K, δ, hδ, fun F hF ↦ ?_⟩
  obtain ⟨𝓟, hd, hP, hsum⟩ := hq F hF
  have h2 : ∀ P ∈ 𝓟, ∃ R, Tiling 𝓣 P R ∧
      ∀ T, 2 * ζ ≤ v T → (v T - 2 * ζ) * #P ≤ numTiles R T := by
    intro P hP'
    obtain ⟨-, S, hS, c, h3, h4⟩ := hP P hP'
    have hS' : S ∈ 𝓕 := h𝓢 (mem_coe.2 hS)
    obtain ⟨R, hR, hR'⟩ := (hQ S hS').restrict P c
    refine ⟨R, hR, fun T hT ↦ ?_⟩
    have h5 : #(tile S c \ P) + #P = #S :=
      (card_sdiff_add_card_eq_card h3).trans (card_tile S c)
    have h6 : (#(tile S c \ P) : ℝ) + #P = #S := by exact_mod_cast h5
    have h7 : (numTiles (Q S) T : ℝ) ≤ numTiles R T + #(tile S c \ P) := by
      exact_mod_cast hR' T
    have h8 := hv S hS' T
    have h9 : (0 : ℝ) ≤ #(tile S c \ P) := Nat.cast_nonneg _
    have h10 : (v T - 2 * ζ) * #P ≤ (v T - 2 * ζ) * #S :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  choose! R hR hR' using h2
  obtain ⟨h3, h4⟩ := tiling_biUnion h𝓣 hd (fun P h ↦ (hP P h).1) hR
  refine ⟨𝓟.biUnion R, h3, fun T hT ↦ ?_⟩
  rw [h4 T, Nat.cast_sum]
  calc (v T - 2 * ζ) * ((1 - ζ) * #F) ≤ (v T - 2 * ζ) * ∑ P ∈ 𝓟, (#P : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = ∑ P ∈ 𝓟, (v T - 2 * ζ) * (#P : ℝ) := mul_sum _ _ _
    _ ≤ ∑ P ∈ 𝓟, (numTiles (R P) T : ℝ) := sum_le_sum fun P h ↦ hR' P h T hT

/-! ### Relative numbers of tiles -/

open Classical in
/-- In a cofinal family of tiled sets there is a cofinal family of sets with nearly the same
relative numbers of tiles: they are rounded down to multiples of `ζ`, which leaves finitely many
possibilities. -/
theorem exists_frequencies {𝓣 : Finset (Finset G)} (h𝓣 : ∀ T ∈ 𝓣, T.Nonempty)
    {𝓕 : Set (Finset G)} (h : Cofinal 𝓕) {Q : Finset G → Finset (Finset G × G)}
    (hQ : ∀ S ∈ 𝓕, Tiling 𝓣 S (Q S)) (hne : ∀ S ∈ 𝓕, S.Nonempty) {ζ : ℝ} (h0 : 0 < ζ) :
    ∃ (𝓕' : Set (Finset G)) (v : Finset G → ℝ), 𝓕' ⊆ 𝓕 ∧ Cofinal 𝓕' ∧ ∀ S ∈ 𝓕', ∀ T,
      v T * #S ≤ numTiles (Q S) T ∧ (numTiles (Q S) T : ℝ) ≤ (v T + ζ) * #S := by
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊1 / ζ⌋₊ := ⟨_, rfl⟩
  obtain ⟨col, hcol⟩ : ∃ col : Finset G → 𝓣 → Fin (N + 1),
      ∀ S T, (col S T : ℕ) = min ⌊(numTiles (Q S) T : ℝ) / (ζ * #S)⌋₊ N :=
    ⟨fun S T ↦ ⟨min ⌊(numTiles (Q S) T : ℝ) / (ζ * #S)⌋₊ N, by omega⟩, fun _ _ ↦ rfl⟩
  obtain ⟨b, hb⟩ := h.exists_colour col
  obtain ⟨v, hv, hv0⟩ : ∃ v : Finset G → ℝ,
      (∀ T, ∀ hT : T ∈ 𝓣, v T = ζ * ((b ⟨T, hT⟩ : ℕ) : ℝ)) ∧ ∀ T, T ∉ 𝓣 → v T = 0 :=
    ⟨fun T ↦ if hT : T ∈ 𝓣 then ζ * ((b ⟨T, hT⟩ : ℕ) : ℝ) else 0,
      fun T hT ↦ dif_pos hT, fun T hT ↦ dif_neg hT⟩
  refine ⟨{S | S ∈ 𝓕 ∧ col S = b}, v, fun S hS ↦ hS.1, hb, ?_⟩
  rintro S ⟨hS, hSb⟩ T
  have hS0 : (0 : ℝ) < #S := Nat.cast_pos.2 (hne S hS).card_pos
  have hs : 0 < ζ * #S := mul_pos h0 hS0
  by_cases hT : T ∈ 𝓣
  · have h1 : (numTiles (Q S) T : ℝ) ≤ #S := Nat.cast_le.2 ((hQ S hS).numTiles_le h𝓣 T)
    have h2 : (numTiles (Q S) T : ℝ) / (ζ * #S) ≤ 1 / ζ := by
      rw [div_le_div_iff₀ hs h0]
      have h3 := mul_le_mul_of_nonneg_right h1 h0.le
      linarith
    have h3 : ⌊(numTiles (Q S) T : ℝ) / (ζ * #S)⌋₊ ≤ N := by
      rw [hN]
      exact Nat.floor_le_floor h2
    have h4 : min ⌊(numTiles (Q S) T : ℝ) / (ζ * #S)⌋₊ N = (b ⟨T, hT⟩ : ℕ) :=
      (hcol S ⟨T, hT⟩).symm.trans (congrArg Fin.val (congrFun hSb ⟨T, hT⟩))
    rw [min_eq_left h3] at h4
    have h5 := (le_div_iff₀ hs).1
      (Nat.floor_le (div_nonneg (Nat.cast_nonneg (numTiles (Q S) T)) hs.le))
    have h6 := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one ((numTiles (Q S) T : ℝ) / (ζ * #S)))
    rw [h4] at h5 h6
    rw [hv T hT]
    constructor <;> linarith
  · rw [hv0 T hT, (hQ S hS).numTiles_eq_zero hT, Nat.cast_zero, zero_mul, zero_add]
    exact ⟨le_rfl, hs.le⟩

open Classical in
/-- The tiles of rare shapes cover few points. -/
theorem Tiling.sum_rare_le {𝓣 : Finset (Finset G)} {F : Finset G} {Q : Finset (Finset G × G)}
    (h : Tiling 𝓣 F Q) {v : Finset G → ℝ} {ζ θ : ℝ}
    (hv : ∀ T, (numTiles Q T : ℝ) ≤ (v T + ζ) * #F) (hζ : ζ ≤ θ) (h0 : 0 ≤ θ) :
    ∑ p ∈ Q with ¬θ ≤ v p.1, (#p.1 : ℝ) ≤ 2 * θ * #F * ∑ T ∈ 𝓣, (#T : ℝ) := by
  have h1 : ∀ p ∈ {p ∈ Q | ¬θ ≤ v p.1}, p.1 ∈ 𝓣 := fun p hp ↦ (h.1 p (mem_filter.1 hp).1).1
  have h2 : ∑ T ∈ 𝓣, ∑ p ∈ {p ∈ Q | ¬θ ≤ v p.1} with p.1 = T, (#p.1 : ℝ) =
      ∑ p ∈ Q with ¬θ ≤ v p.1, (#p.1 : ℝ) := sum_fiberwise_of_maps_to h1 _
  rw [← h2, mul_sum]
  refine sum_le_sum fun T _ ↦ ?_
  have hF : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ #T := Nat.cast_nonneg _
  by_cases hT : θ ≤ v T
  · have h3 : ∑ p ∈ {p ∈ Q | ¬θ ≤ v p.1} with p.1 = T, (#p.1 : ℝ) = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      obtain ⟨h4, h5⟩ := mem_filter.1 hp
      rw [← h5] at hT
      exact absurd hT (mem_filter.1 h4).2
    rw [h3]
    positivity
  · have h3 : #{p ∈ {p ∈ Q | ¬θ ≤ v p.1} | p.1 = T} ≤ numTiles Q T :=
      card_le_card fun p hp ↦ mem_filter.2
        ⟨(mem_filter.1 (mem_filter.1 hp).1).1, (mem_filter.1 hp).2⟩
    have h4 : (#{p ∈ {p ∈ Q | ¬θ ≤ v p.1} | p.1 = T} : ℝ) ≤ 2 * θ * #F :=
      calc (#{p ∈ {p ∈ Q | ¬θ ≤ v p.1} | p.1 = T} : ℝ) ≤ numTiles Q T := Nat.cast_le.2 h3
        _ ≤ (v T + ζ) * #F := hv T
        _ ≤ 2 * θ * #F := mul_le_mul_of_nonneg_right (by linarith [not_le.1 hT]) hF
    calc ∑ p ∈ {p ∈ Q | ¬θ ≤ v p.1} with p.1 = T, (#p.1 : ℝ)
        = ∑ p ∈ {p ∈ Q | ¬θ ≤ v p.1} with p.1 = T, (#T : ℝ) :=
          sum_congr rfl fun p hp ↦ by rw [(mem_filter.1 hp).2]
      _ = #{p ∈ {p ∈ Q | ¬θ ≤ v p.1} | p.1 = T} * (#T : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * θ * #F * #T := mul_le_mul_of_nonneg_right h4 hT0

/-! ### Packing copies of a patch -/

/-- If every colour occurs in `B` at least as often as in `α`, then `α` can be mapped injectively
into `B` with the colours preserved. -/
theorem exists_colour_injection {α β γ : Type*} [Fintype α] [DecidableEq γ] (B : Finset β)
    (a : α → γ) (b : β → γ) (h : ∀ t, #{x : α | a x = t} ≤ #{y ∈ B | b y = t}) :
    ∃ f : α → β, Function.Injective f ∧ ∀ x, f x ∈ B ∧ b (f x) = a x := by
  have h1 : ∀ t, Nonempty (({x : α | a x = t} : Finset α) ↪ ({y ∈ B | b y = t} : Finset β)) :=
    fun t ↦ Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact h t)
  have hm : ∀ t x, a x = t → x ∈ ({x : α | a x = t} : Finset α) :=
    fun t x hx ↦ mem_filter.2 ⟨mem_univ x, hx⟩
  obtain ⟨e⟩ : Nonempty (∀ t, ({x : α | a x = t} : Finset α) ↪ ({y ∈ B | b y = t} : Finset β)) :=
    ⟨fun t ↦ (h1 t).some⟩
  have hf : ∀ t x (hx : a x = t),
      (e (a x) ⟨x, hm _ x rfl⟩ : β) = e t ⟨x, hm t x hx⟩ := by
    rintro _ x rfl
    rfl
  have hb : ∀ x, (e (a x) ⟨x, hm _ x rfl⟩ : β) ∈ B ∧ b (e (a x) ⟨x, hm _ x rfl⟩) = a x :=
    fun x ↦ mem_filter.1 (e (a x) ⟨x, hm _ x rfl⟩).2
  refine ⟨fun x ↦ e (a x) ⟨x, hm _ x rfl⟩, fun x y hxy ↦ ?_, hb⟩
  have h2 : a y = a x := (hb y).2.symm.trans ((congrArg b hxy.symm).trans (hb x).2)
  have h3 : (e (a x) ⟨x, hm _ x rfl⟩ : β) = e (a x) ⟨y, hm _ y h2⟩ := Eq.trans hxy (hf (a x) y h2)
  exact congrArg Subtype.val ((e (a x)).injective (Subtype.ext h3))

open Classical in
/-- If `F` has enough tiles of every shape, `n` disjoint copies of the patch `V` fit into `F`. -/
theorem Tiling.exists_copies {𝓣 : Finset (Finset G)} {F : Finset G} {R : Finset (Finset G × G)}
    (hR : Tiling 𝓣 F R) {m n : ℕ} (V : Fin m → Finset G)
    (h : ∀ T, n * #{i | V i = T} ≤ numTiles R T) :
    ∃ c : Fin n → Fin m → G, (∀ a i, tile (V i) (c a i) ⊆ F) ∧
      Pairwise fun p q : Fin n × Fin m ↦
        Disjoint (tile (V p.2) (c p.1 p.2)) (tile (V q.2) (c q.1 q.2)) := by
  have h1 : ∀ T, #{x : Fin n × Fin m | V x.2 = T} ≤ #{y ∈ R | y.1 = T} := by
    intro T
    have h2 : #{x : Fin n × Fin m | V x.2 = T} ≤
        #((univ : Finset (Fin n)) ×ˢ ({i | V i = T} : Finset (Fin m))) :=
      card_le_card fun x hx ↦ mem_product.2
        ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩⟩
    rw [card_product, card_univ, Fintype.card_fin] at h2
    exact h2.trans (h T)
  obtain ⟨f, hf, hfR⟩ := exists_colour_injection R (fun x : Fin n × Fin m ↦ V x.2) Prod.fst h1
  have h3 : ∀ x, (f x).1 = V x.2 := fun x ↦ (hfR x).2
  refine ⟨fun a i ↦ (f (a, i)).2, fun a i ↦ ?_, fun p q hpq ↦ ?_⟩
  · have h4 := (hR.1 _ (hfR (a, i)).1).2
    rwa [h3] at h4
  · have h4 := hR.disjoint (hfR p).1 (hfR q).1 (hf.ne hpq)
    rwa [h3 p, h3 q] at h4

omit [Group G] in
open Classical in
/-- The tiles of a set of pairs, as a family. -/
theorem exists_family (A : Finset (Finset G × G)) :
    ∃ V : Fin #A → Finset G, (∀ i, ∃ p ∈ A, p.1 = V i) ∧
      ∑ i, (#(V i) : ℝ) = ∑ p ∈ A, (#p.1 : ℝ) ∧ ∀ T, #{i | V i = T} ≤ numTiles A T := by
  refine ⟨fun i ↦ (A.equivFin.symm i).1.1, fun i ↦ ⟨_, (A.equivFin.symm i).2, rfl⟩, ?_,
    fun T ↦ ?_⟩
  · exact (A.equivFin.symm.sum_comp fun p : A ↦ (#p.1.1 : ℝ)).trans
      (sum_coe_sort A fun p ↦ (#p.1 : ℝ))
  · refine card_le_card_of_injOn (fun i ↦ (A.equivFin.symm i).1) (fun i hi ↦ ?_)
      fun i _ j _ hij ↦ A.equivFin.symm.injective (Subtype.ext hij)
    exact mem_coe.2 (mem_filter.2 ⟨(A.equivFin.symm i).2, (mem_filter.1 (mem_coe.1 hi)).2⟩)

/-! ### The numbers -/

theorem exists_small_share {ε D : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hD : 0 ≤ D) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 2 * θ * D ≤ ε / 6 := by
  have h2 : 0 < 12 * (D + 1) := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ε / (12 * (D + 1)) := ⟨_, rfl⟩
  have h3 : θ * (12 * (D + 1)) = ε := by
    rw [hθ]
    exact div_mul_cancel₀ ε h2.ne'
  have h4 : 0 < θ := by
    rw [hθ]
    exact div_pos h0 h2
  have h5 := mul_nonneg h4.le hD
  exact ⟨θ, h4, by linarith, by linarith⟩

/-- The copies need fewer tiles of a frequent shape than there are. -/
theorem copies_mul_le {ε θ ζ v f f₀ x y n : ℝ} (h0 : 0 < ε) (hθ0 : 0 < θ)
    (hθ : θ ≤ 1) (hζ : ζ = θ * ε / 20) (hv : θ ≤ v) (hf : 0 ≤ f) (hn : 0 ≤ n)
    (hnf : n * f₀ ≤ (1 - ε / 3) * f) (hx : x ≤ (v + ζ) * f₀)
    (hy : (v - 2 * ζ) * ((1 - ζ) * f) ≤ y) : n * x ≤ y := by
  have hζ0 : 0 ≤ ζ := by
    rw [hζ]
    positivity
  have hv0 : 0 ≤ v := hθ0.le.trans hv
  have h1 : ζ * v = θ * (ε * v) / 20 := by
    rw [hζ]
    ring
  have h2 : θ * (ε * v) ≤ 1 * (ε * v) := mul_le_mul_of_nonneg_right hθ (mul_nonneg h0.le hv0)
  have h3 : θ * ε ≤ v * ε := mul_le_mul_of_nonneg_right hv h0.le
  have h4 := mul_nonneg h0.le hζ0
  have h5 := mul_nonneg hζ0 hζ0
  have h6 := mul_nonneg h0.le hv0
  have h7 : (v + ζ) * (1 - ε / 3) ≤ (v - 2 * ζ) * (1 - ζ) := by linarith
  have h8 := mul_le_mul_of_nonneg_right h7 hf
  have h9 := mul_le_mul_of_nonneg_left hx hn
  have h10 := mul_le_mul_of_nonneg_left hnf (add_nonneg hv0 hζ0)
  linarith

/-- The copies fill the set. -/
theorem le_copies_mul {ε f f₀ s n : ℝ} (h1 : ε ≤ 1) (hf : 0 ≤ f) (hn : 0 ≤ n)
    (hs : (1 - ε / 3) * f₀ ≤ s) (hnf : (1 - ε / 3) * f < (n + 1) * f₀) (hf₀ : f₀ ≤ ε / 3 * f) :
    (1 - ε) * f ≤ n * s := by
  have h2 := mul_le_mul_of_nonneg_left hs hn
  have h3 : (1 - 2 * ε / 3) * f ≤ n * f₀ := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - ε / 3)
  have h5 := mul_nonneg (mul_self_nonneg ε) hf
  linarith

/-! ### The theorem -/

open Classical in
theorem exists_fills_of_le_one [Infinite G] (h : Cofinal (Set.univ : Set (Finset G)))
    (K : Finset G) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (m : ℕ) (V : Fin m → Finset G), 0 < m ∧ (∀ i, Invariant K ε (V i)) ∧ Fills V ε := by
  obtain ⟨𝓣, K₁, δ₁, hδ₁, hT, hQ⟩ := exists_tilings h K h0 h1
  choose! Q hQ hsum using hQ
  have h𝓣 : ∀ T ∈ 𝓣, T.Nonempty := fun T h ↦ (hT T h).1
  obtain ⟨θ, hθ0, hθ1, hθD⟩ := exists_small_share h0 h1
    (sum_nonneg fun T _ ↦ Nat.cast_nonneg (#T) : (0 : ℝ) ≤ ∑ T ∈ 𝓣, (#T : ℝ))
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = θ * ε / 20 := ⟨_, rfl⟩
  have hθε : 0 < θ * ε := mul_pos hθ0 h0
  have hθε1 : θ * ε ≤ θ * 1 := mul_le_mul_of_nonneg_left h1 hθ0.le
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨𝓕, v, hsub, hcof, hv⟩ := exists_frequencies h𝓣 (cofinal_invariant h K₁ hδ₁)
    (fun S hS ↦ hQ S hS) (fun S hS ↦ hS.1) hζ0
  -- the patch: the tiles of one set, without the rare shapes
  obtain ⟨F₀, hF₀, -⟩ := hcof ∅ 1 one_pos
  have hI : Invariant K₁ δ₁ F₀ := hsub hF₀
  have hF₀0 : (0 : ℝ) < #F₀ := Nat.cast_pos.2 hI.1.card_pos
  have hA : (1 - ε / 3) * #F₀ ≤ ∑ p ∈ Q F₀ with θ ≤ v p.1, (#p.1 : ℝ) := by
    have h2 := (hQ F₀ hI).sum_rare_le (fun T ↦ (hv F₀ hF₀ T).2) (by linarith) hθ0.le
    have h3 := mul_le_mul_of_nonneg_right hθD hF₀0.le
    have h4 := hsum F₀ hI
    have h5 : (∑ p ∈ Q F₀ with θ ≤ v p.1, (#p.1 : ℝ)) + ∑ p ∈ Q F₀ with ¬θ ≤ v p.1, (#p.1 : ℝ) =
        ∑ p ∈ Q F₀, (#p.1 : ℝ) := sum_filter_add_sum_filter_not _ _ _
    linarith
  have hA0 : ({p ∈ Q F₀ | θ ≤ v p.1}).Nonempty :=
    nonempty_of_sum_ne_zero (lt_of_lt_of_le (mul_pos (by linarith) hF₀0) hA).ne'
  obtain ⟨V, hV, hVsum, hVcard⟩ := exists_family {p ∈ Q F₀ | θ ≤ v p.1}
  refine ⟨_, V, hA0.card_pos, fun i ↦ ?_, ?_⟩
  · obtain ⟨p, hp, h2⟩ := hV i
    rw [← h2]
    exact hT _ ((hQ F₀ hI).1 p (mem_filter.1 hp).1).1
  -- every sufficiently invariant set has as many tiles
  obtain ⟨K₂, δ₂, hδ₂, hR⟩ := exists_many_tiles h𝓣 hcof (fun S hS ↦ hQ S (hsub hS)) hζ0
    (by linarith) v fun S hS T ↦ by
      have h2 := (hv S hS T).1
      have h3 := mul_nonneg hζ0.le (Nat.cast_nonneg (α := ℝ) #S)
      linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * #F₀ / ε)
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G N
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  refine ⟨K₂ ∪ s, min δ₂ (1 / (N + 1)), lt_min hδ₂ (one_div_pos.2 hN0), fun F hF ↦ ?_⟩
  have hNF := (hF.mono subset_union_right (min_le_right _ _)).card_le_card (by
    rw [hs, mul_one_div, div_lt_one hN0]
    exact lt_add_one _)
  rw [hs] at hNF
  have hF₀F := (div_le_iff₀ h0).1 (hN.trans (Nat.cast_le.2 hNF))
  have hF0 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  obtain ⟨R, hR1, hR2⟩ := hR F (hF.mono subset_union_left (min_le_left _ _))
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊(1 - ε / 3) * #F / #F₀⌋₊ := ⟨_, rfl⟩
  have hn1 : n * (#F₀ : ℝ) ≤ (1 - ε / 3) * #F := by
    rw [hn]
    exact (le_div_iff₀ hF₀0).1
      (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hF0) hF₀0.le))
  have hn2 : (1 - ε / 3) * #F < (n + 1) * (#F₀ : ℝ) := by
    rw [hn]
    exact (div_lt_iff₀ hF₀0).1 (Nat.lt_floor_add_one _)
  obtain ⟨c, hc, hd⟩ := hR1.exists_copies (n := n) V fun T ↦ by
    refine (Nat.mul_le_mul_left n (hVcard T)).trans ?_
    by_cases h2 : θ ≤ v T
    · have h3 : numTiles {p ∈ Q F₀ | θ ≤ v p.1} T ≤ numTiles (Q F₀) T :=
        card_le_card fun p hp ↦ mem_filter.2
          ⟨(mem_filter.1 (mem_filter.1 hp).1).1, (mem_filter.1 hp).2⟩
      refine (Nat.mul_le_mul_left n h3).trans ?_
      have h4 : (n : ℝ) * numTiles (Q F₀) T ≤ numTiles R T :=
        copies_mul_le h0 hθ0 hθ1 hζ h2 hF0 (Nat.cast_nonneg n) hn1 (hv F₀ hF₀ T).2
          (hR2 T (by linarith))
      exact_mod_cast h4
    · have h3 : numTiles {p ∈ Q F₀ | θ ≤ v p.1} T = 0 := by
        refine card_eq_zero.2 (eq_empty_of_forall_notMem fun p hp ↦ h2 ?_)
        obtain ⟨h4, h5⟩ := mem_filter.1 hp
        rw [← h5]
        exact (mem_filter.1 h4).2
      rw [h3, mul_zero]
      exact Nat.zero_le _
  refine ⟨n, c, hc, hd, ?_⟩
  rw [hVsum]
  exact le_copies_mul h1 hF0 (Nat.cast_nonneg n) hA hn2 (by linarith)

/-- **A patch that fills.**  In an infinite amenable group there is, for all `K` and `ε`, a finite
family of `(K, ε)`-invariant sets such that disjoint copies of it fill every sufficiently invariant
finite set up to the share `ε`. -/
theorem exists_fills [Infinite G] (h : Cofinal (Set.univ : Set (Finset G))) (K : Finset G)
    {ε : ℝ} (h0 : 0 < ε) :
    ∃ (m : ℕ) (V : Fin m → Finset G), 0 < m ∧ (∀ i, Invariant K ε (V i)) ∧ Fills V ε := by
  obtain ⟨m, V, hm, hV, K', δ, hδ, hF⟩ :=
    exists_fills_of_le_one h K (lt_min h0 one_pos) (min_le_right ε 1)
  refine ⟨m, V, hm, fun i ↦ (hV i).mono (Finset.Subset.refl K) (min_le_left ε 1), K', δ, hδ,
    fun F h1 ↦ ?_⟩
  obtain ⟨n, c, h2, h3, h4⟩ := hF F h1
  refine ⟨n, c, h2, h3, (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans h4⟩
  linarith [min_le_left ε 1]

end NoQuantitativeDye
