import Mathlib
import GroupApproximation.Aspherical.Reflection

/-!
# The lifts of the mirrors

`Reflection.lean` asks for the lifts of the mirrors to a covering space `Z` of `W`, and that lifts that
meet in pairs have a weakly contractible intersection (`IsLift`).  Here the lifts are the path
components of the preimages of the mirrors, and the hypothesis is reduced to `W`.

* `isLift_components`: the hypotheses for subsets `G j` of `Z`.
* `isLift_of_order`: the case that the mirrors are ordered, and only comparable mirrors meet.
* `isLift_of_mirrors`: the hypotheses for the mirrors `F j` in `W`.  With a weakly contractible
  covering space `Z` it is enough that
  - if some mirrors have a common point, then a map of a sphere to their intersection extends to the
    ball if it does so in `W` (`Incompressible`; for path connected aspherical intersections this
    says that the fundamental group of the intersection injects into that of `W`);
  - if the mirrors in `s` meet in pairs, then there is one of them, `i`, such that for `i ∈ t ⊆ s` the
    mirrors in `t` have a common point, and each path in `F i` between two such points can be moved
    into the intersection.
-/

namespace GroupApproximation.Aspherical

open Set Metric Topology Filter
open scoped unitInterval

/-! ## Path components as lifts -/

section Components

variable {Z J : Type*} [TopologicalSpace Z]

/-- the path components of the sets `G j` -/
def Lift (G : J → Set Z) : Type _ :=
  {b : J × Set Z // ∃ z ∈ G b.1, b.2 = pathComponentIn (G b.1) z}

/-- the mirror of a lift -/
def Lift.index {G : J → Set Z} (b : Lift G) : J := b.1.1

/-- the points of a lift -/
def Lift.carrier {G : J → Set Z} (b : Lift G) : Set Z := b.1.2

theorem Lift.carrier_eq {G : J → Set Z} {b : Lift G} {x : Z} (hx : x ∈ b.carrier) :
    b.carrier = pathComponentIn (G b.index) x := by
  obtain ⟨z, _, h⟩ := b.2
  have h1 : b.carrier = pathComponentIn (G b.index) z := h
  rw [h1] at hx ⊢
  exact (pathComponentIn_congr hx).symm

theorem Lift.carrier_subset {G : J → Set Z} (b : Lift G) : b.carrier ⊆ G b.index := by
  obtain ⟨z, _, h⟩ := b.2
  have h1 : b.carrier = pathComponentIn (G b.index) z := h
  rw [h1]
  exact pathComponentIn_subset

theorem Lift.colour_eq (G : J → Set Z) (j : J) :
    colour (Lift.index : Lift G → J) Lift.carrier j = G j := by
  ext x
  constructor
  · rintro ⟨b, hb, hx⟩
    rw [← hb]
    exact b.carrier_subset hx
  · exact fun hx => ⟨⟨(j, pathComponentIn (G j) x), x, hx, rfl⟩, rfl, mem_pathComponentIn_self hx⟩

theorem Lift.index_surjective {G : J → Set Z} (hG : ∀ j, (G j).Nonempty) :
    Function.Surjective (Lift.index : Lift G → J) := fun j => by
  obtain ⟨x, hx⟩ := hG j
  exact ⟨⟨(j, pathComponentIn (G j) x), x, hx, rfl⟩, rfl⟩

/-- **Path components as lifts.**  The hypotheses: `Z` is weakly contractible, the sets `G j` are
locally path connected, the path components of their intersections are weakly contractible, and if the
`G j` with `j ∈ s` meet in pairs, then there is an `i ∈ s` such that each path component of `G i` meets
the intersection of the `G j` with `j ∈ t` in a path connected set, for `i ∈ t ⊆ s`. -/
theorem isLift_components {G : J → Set Z} (hZ : WeaklyContractible (univ : Set Z))
    (hloc : ∀ j, ∀ z ∈ G j, ∀ᶠ z' in 𝓝 z, z' ∈ G j → JoinedIn (G j) z z')
    (hcomp : ∀ s : Finset J, s.Nonempty → ∀ z ∈ ⋂ j ∈ s, G j,
      WeaklyContractible (pathComponentIn (⋂ j ∈ s, G j) z))
    (htop : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty) →
      ∃ i ∈ s, ∀ t ⊆ s, i ∈ t → ∀ z ∈ G i,
        IsPathConnected (pathComponentIn (G i) z ∩ ⋂ j ∈ t, G j)) :
    IsLift (Lift.index : Lift G → J) Lift.carrier where
  eq_of_mem a b x hab ha hb := by
    have h1 : a.1.2 = b.1.2 := by
      have h2 := Lift.carrier_eq ha
      have h3 := Lift.carrier_eq hb
      rw [hab] at h2
      exact h2.trans h3.symm
    exact Subtype.ext (Prod.ext hab h1)
  nhds b x hx := by
    have hx' : x ∈ G b.index := b.carrier_subset hx
    filter_upwards [hloc b.index x hx'] with x' h1 h2
    rw [Lift.colour_eq] at h2
    rw [Lift.carrier_eq hx]
    exact h1 h2
  contractible τ hτ := by
    classical
    rcases τ.eq_empty_or_nonempty with hτ0 | hτ0
    · have h1 : (⋂ b ∈ τ, Lift.carrier b) = (univ : Set Z) := by
        rw [hτ0]
        exact eq_univ_of_forall fun z => mem_iInter₂.2 fun b hb => absurd hb (Finset.notMem_empty b)
      rw [h1]
      exact hZ
    -- two lifts in `τ` meet
    have hmeet : ∀ a ∈ τ, ∀ b ∈ τ, (Lift.carrier a ∩ Lift.carrier b).Nonempty := by
      intro a ha b hb
      by_cases hab : a = b
      · obtain ⟨z, hz, h⟩ := a.2
        have h1 : a.carrier = pathComponentIn (G a.index) z := h
        refine ⟨z, ?_⟩
        rw [← hab, inter_self, h1]
        exact mem_pathComponentIn_self hz
      · exact (hτ a ha b hb hab).2
    obtain ⟨s, hs⟩ : ∃ s : Finset J, s = τ.image Lift.index := ⟨_, rfl⟩
    have hsne : s.Nonempty := by
      rw [hs]
      exact hτ0.image _
    obtain ⟨i, hi, hit⟩ := htop s hsne fun j hj k hk => by
      rw [hs] at hj hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
      exact (hmeet a ha b hb).mono (inter_subset_inter a.carrier_subset b.carrier_subset)
    have hi' := hi
    rw [hs] at hi'
    obtain ⟨b₀, hb₀, hbi⟩ := Finset.mem_image.1 hi'
    -- the intersection of the lifts is the part of `b₀` in the intersection of the mirrors
    have hpc : ∀ t ⊆ s, i ∈ t → IsPathConnected (b₀.carrier ∩ ⋂ j ∈ t, G j) := by
      intro t ht hi0
      obtain ⟨z, hz, h⟩ := b₀.2
      have h1 : b₀.carrier = pathComponentIn (G b₀.index) z := h
      have hz' : z ∈ G b₀.index := hz
      rw [h1, hbi]
      rw [hbi] at hz'
      exact hit t ht hi0 z hz'
    have h1 : (⋂ b ∈ τ, Lift.carrier b) = b₀.carrier ∩ ⋂ j ∈ s, G j := by
      ext z
      constructor
      · intro hz
        refine ⟨mem_iInter₂.1 hz b₀ hb₀, mem_iInter₂.2 fun j hj => ?_⟩
        rw [hs] at hj
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
        exact b.carrier_subset (mem_iInter₂.1 hz b hb)
      · rintro ⟨hz0, hz1⟩
        refine mem_iInter₂.2 fun b hb => ?_
        have hbs : b.index ∈ s := by
          rw [hs]
          exact Finset.mem_image_of_mem _ hb
        obtain ⟨w, hw0, hw⟩ := hmeet b₀ hb₀ b hb
        have h2 : ({i, b.index} : Finset J) ⊆ s := by
          intro j hj
          rcases Finset.mem_insert.1 hj with h3 | h3
          · rwa [h3]
          · rwa [Finset.mem_singleton.1 h3]
        have h3 := hpc {i, b.index} h2 (Finset.mem_insert_self _ _)
        have h4 : w ∈ b₀.carrier ∩ ⋂ j ∈ ({i, b.index} : Finset J), G j := by
          refine ⟨hw0, mem_iInter₂.2 fun j hj => ?_⟩
          rcases Finset.mem_insert.1 hj with h5 | h5
          · rw [h5, ← hbi]
            exact b₀.carrier_subset hw0
          · rw [Finset.mem_singleton.1 h5]
            exact b.carrier_subset hw
        have h5 : z ∈ b₀.carrier ∩ ⋂ j ∈ ({i, b.index} : Finset J), G j :=
          ⟨hz0, mem_iInter₂.2 fun j hj => mem_iInter₂.1 hz1 j (h2 hj)⟩
        rw [Lift.carrier_eq hw]
        show JoinedIn (G b.index) w z
        exact (h3.joinedIn w h4 z h5).mono fun y hy =>
          mem_iInter₂.1 hy.2 b.index (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h2 := hpc s (Finset.Subset.refl s) hi
    obtain ⟨z, hz⟩ := h2.nonempty
    have h3 : b₀.carrier ∩ ⋂ j ∈ s, G j = pathComponentIn (⋂ j ∈ s, G j) z := by
      refine Subset.antisymm (h2.subset_pathComponentIn hz inter_subset_right) fun y hy => ⟨?_, ?_⟩
      · rw [Lift.carrier_eq hz.1]
        have hy' : JoinedIn (⋂ j ∈ s, G j) z y := hy
        show JoinedIn (G b₀.index) z y
        refine hy'.mono fun x hx => ?_
        rw [hbi]
        exact mem_iInter₂.1 hx i hi
      · exact pathComponentIn_subset hy
    rw [h1, h3]
    exact hcomp s hsne z hz.2

/-- **Ordered mirrors.**  Suppose that `J` is ordered, that only comparable `G j` meet, and that each
component of `G j` meets the intersection of the `G i` with `i ∈ s` in a weakly contractible set, if
`s` is a chain of elements `≤ j`.  Then the path components are lifts as we want them. -/
theorem isLift_of_order [PartialOrder J] {G : J → Set Z} (hZ : WeaklyContractible (univ : Set Z))
    (hloc : ∀ j, ∀ z ∈ G j, ∀ᶠ z' in 𝓝 z, z' ∈ G j → JoinedIn (G j) z z')
    (hord : ∀ i j, (G i ∩ G j).Nonempty → i ≤ j ∨ j ≤ i)
    (hlift : ∀ (j : J) (s : Finset J), (∀ i ∈ s, i ≤ j) → (∀ i ∈ s, ∀ i' ∈ s, i ≤ i' ∨ i' ≤ i) →
      ∀ x ∈ G j, WeaklyContractible {z | z ∈ connectedComponentIn (G j) x ∧ ∀ i ∈ s, z ∈ G i}) :
    IsLift (Lift.index : Lift G → J) Lift.carrier := by
  -- the components are path components
  have hcc : ∀ j, ∀ x ∈ G j, connectedComponentIn (G j) x = pathComponentIn (G j) x := by
    intro j x hx
    have h1 := (hlift j ∅ (fun i hi => absurd hi (Finset.notMem_empty i))
      (fun i hi => absurd hi (Finset.notMem_empty i)) x hx).isPathConnected
    have h2 : {z | z ∈ connectedComponentIn (G j) x ∧ ∀ i ∈ (∅ : Finset J), z ∈ G i} =
        connectedComponentIn (G j) x := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
    rw [h2] at h1
    refine Subset.antisymm (h1.subset_pathComponentIn (mem_connectedComponentIn hx)
      (connectedComponentIn_subset _ _)) ?_
    exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hx) pathComponentIn_subset
  -- a finite set of mirrors that meet in pairs has a largest element
  have hmax : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty) →
      ∃ i ∈ s, ∀ j ∈ s, j ≤ i := by
    intro s hs hmeet
    obtain ⟨i, hi⟩ := s.exists_maximal hs
    refine ⟨i, hi.1, fun j hj => ?_⟩
    rcases hord i j (hmeet i hi.1 j hj) with h | h
    · exact hi.2 hj h
    · exact h
  have hwc : ∀ s : Finset J, (∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty) → ∀ i, (∀ j ∈ s, j ≤ i) →
      ∀ z ∈ G i, WeaklyContractible (pathComponentIn (G i) z ∩ ⋂ j ∈ s, G j) := by
    intro s hmeet i hi z hz
    have h1 : pathComponentIn (G i) z ∩ ⋂ j ∈ s, G j =
        {y | y ∈ connectedComponentIn (G i) z ∧ ∀ j ∈ s, y ∈ G j} := by
      rw [hcc i z hz]
      ext y
      exact ⟨fun hy => ⟨hy.1, mem_iInter₂.1 hy.2⟩, fun hy => ⟨hy.1, mem_iInter₂.2 hy.2⟩⟩
    rw [h1]
    exact hlift i s hi (fun j hj k hk => hord j k (hmeet j hj k hk)) z hz
  refine isLift_components hZ hloc (fun s hs z hz => ?_) fun s hs hmeet => ?_
  · have hzs := mem_iInter₂.1 hz
    have hmeet : ∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty := fun i hi j hj => ⟨z, hzs i hi, hzs j hj⟩
    obtain ⟨i, hi, hij⟩ := hmax s hs hmeet
    have h1 := hwc s hmeet i hij z (hzs i hi)
    have h2 : pathComponentIn (⋂ j ∈ s, G j) z = pathComponentIn (G i) z ∩ ⋂ j ∈ s, G j := by
      refine Subset.antisymm (fun y hy => ⟨?_, pathComponentIn_subset hy⟩)
        (h1.isPathConnected.subset_pathComponentIn ⟨mem_pathComponentIn_self (hzs i hi), hz⟩
          inter_subset_right)
      exact pathComponentIn_mono (fun x hx => mem_iInter₂.1 hx i hi) hy
    rw [h2]
    exact h1
  · obtain ⟨i, hi, hij⟩ := hmax s hs hmeet
    exact ⟨i, hi, fun t ht _ z hz => (hwc t (fun j hj k hk => hmeet j (ht hj) k (ht hk)) i
      (fun j hj => hij j (ht hj)) z hz).isPathConnected⟩

end Components

/-! ## Extension of maps of spheres -/

/-- A map of a sphere to `A` extends to a map of the ball to `A` if it extends to a map to the whole
space.  The empty sphere and the sphere of two points are allowed: if the space is path connected, then
`A` is path connected, and so not empty. -/
def Incompressible {W : Type*} [TopologicalSpace W] (A : Set W) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → W), ContinuousOn f (sphere 0 1) →
    MapsTo f (sphere 0 1) A →
      (∃ g : (ι → ℝ) → W, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1)) →
        ∃ g : (ι → ℝ) → W, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) A ∧
          EqOn g f (sphere 0 1)

/-- the retraction of `ℝ ^ ι` to the cube -/
theorem exists_retraction_closedBall (ι : Type) [Fintype ι] :
    ∃ ρ : (ι → ℝ) → (ι → ℝ), Continuous ρ ∧ (∀ z, ρ z ∈ closedBall (0 : ι → ℝ) 1) ∧
      ∀ z ∈ closedBall (0 : ι → ℝ) 1, ρ z = z := by
  refine ⟨fun z i => max (-1) (min 1 (z i)), continuous_pi fun i =>
    continuous_const.max (continuous_const.min
      (continuous_apply i : Continuous fun a : ι → ℝ => a i)), fun z => ?_, fun z hz => ?_⟩
  · refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun i => abs_le.2 ⟨?_, ?_⟩)
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  · funext i
    obtain ⟨h1, h2⟩ := abs_le.1 ((norm_le_iff_abs zero_le_one).1 (mem_closedBall_zero_iff.1 hz) i)
    show max (-1) (min 1 (z i)) = z i
    rw [min_eq_right h2, max_eq_right h1]

/-- A path connected set has the extension property for the spheres of dimension at most zero. -/
theorem IsPathConnected.exists_extension {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPathConnected A) {ι : Type} [Fintype ι] (hι : Fintype.card ι ≤ 1) (f : (ι → ℝ) → X)
    (hf : MapsTo f (sphere 0 1) A) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) A ∧
      EqOn g f (sphere 0 1) := by
  obtain ⟨x, hx⟩ := hA.nonempty
  rcases isEmpty_or_nonempty ι with hι0 | hι0
  · refine ⟨fun _ => x, continuousOn_const, fun _ _ => hx, fun z hz => ?_⟩
    have h1 : z = 0 := Subsingleton.elim _ _
    have h2 := mem_sphere_zero_iff_norm.1 hz
    rw [h1, norm_zero] at h2
    exact absurd h2 zero_ne_one
  obtain ⟨i⟩ := hι0
  have hsub : ∀ k : ι, k = i := fun k => Fintype.card_le_one_iff.1 hι k i
  have hs : ∀ e : ℝ, |e| = 1 → (fun _ => e : ι → ℝ) ∈ sphere (0 : ι → ℝ) 1 := by
    intro e he
    refine mem_sphere_zero_iff_norm.2 (le_antisymm ?_ ?_)
    · exact (norm_le_iff_abs zero_le_one).2 fun _ => he.le
    · exact (le_norm_iff_abs zero_lt_one).2 ⟨i, he.ge⟩
  obtain ⟨γ, hγ⟩ := hA.joinedIn _ (hf (hs (-1) (by norm_num))) _ (hf (hs 1 (by norm_num)))
  refine ⟨fun z => γ (projIcc 0 1 zero_le_one ((z i + 1) / 2)), ?_, fun z _ => hγ _, fun z hz => ?_⟩
  · have h1 : Continuous fun z : ι → ℝ => (z i + 1) / 2 :=
      ((continuous_apply i : Continuous fun a : ι → ℝ => a i).add continuous_const).div_const 2
    have h2 : Continuous fun e : ℝ => projIcc (0 : ℝ) 1 zero_le_one e := continuous_projIcc
    exact (γ.continuous.comp (h2.comp h1)).continuousOn
  · have h1 : |z i| = 1 := by
      have h2 := mem_sphere_zero_iff_norm.1 hz
      refine le_antisymm ((norm_le_iff_abs zero_le_one).1 h2.le i) ?_
      obtain ⟨k, hk⟩ := (le_norm_iff_abs zero_lt_one).1 h2.ge
      rwa [hsub k] at hk
    show γ (projIcc 0 1 zero_le_one ((z i + 1) / 2)) = f z
    rcases (abs_eq zero_le_one).1 h1 with h2 | h2
    · have h3 : z = fun _ => (1 : ℝ) := funext fun k => by rw [hsub k, h2]
      have h4 : projIcc (0 : ℝ) 1 zero_le_one ((z i + 1) / 2) = 1 :=
        projIcc_of_right_le zero_le_one (by linarith)
      rw [h4, h3]
      exact γ.target
    · have h3 : z = fun _ => (-1 : ℝ) := funext fun k => by rw [hsub k, h2]
      have h4 : projIcc (0 : ℝ) 1 zero_le_one ((z i + 1) / 2) = 0 :=
        projIcc_of_le_left zero_le_one (by linarith)
      rw [h4, h3]
      exact γ.source

/-! ## The hypotheses in the base -/

section Base

variable {W Z J : Type*} [TopologicalSpace W] [TopologicalSpace Z] {p : Z → W}

/-- The path components of the preimage of an incompressible set in a weakly contractible covering
space are weakly contractible. -/
theorem weaklyContractible_component (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hZ : WeaklyContractible (univ : Set Z)) {A : Set W} (hA : Incompressible A) {z : Z}
    (hz : p z ∈ A) : WeaklyContractible (pathComponentIn (p ⁻¹' A) z) := by
  have hK : IsPathConnected (pathComponentIn (p ⁻¹' A) z) := isPathConnected_pathComponentIn hz
  refine ⟨hK.nonempty, fun ι _ f hf hfs => ?_⟩
  rcases le_or_gt (Fintype.card ι) 1 with hι | hι
  · exact IsPathConnected.exists_extension hK hι f hfs
  -- extend in `Z`, then in `A`, then lift
  obtain ⟨g₀, hg₀, _, hg₀f⟩ := hZ.2 ι f hf fun _ _ => mem_univ _
  obtain ⟨g₁, hg₁, hg₁A, hg₁f⟩ := hA ι (p ∘ f) (hp.continuous.comp_continuousOn hf)
    (fun u hu => show f u ∈ p ⁻¹' A from pathComponentIn_subset (hfs hu))
    ⟨p ∘ g₀, hp.continuous.comp_continuousOn hg₀, fun u hu => congrArg p (hg₀f hu)⟩
  obtain ⟨ρ, hρ, hρb, hρe⟩ := exists_retraction_closedBall ι
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have ha : (fun _ => 1 : ι → ℝ) ∈ sphere (0 : ι → ℝ) 1 := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [pi_norm_const, norm_one]
  have ha1 : p (f fun _ => 1) = g₁ (ρ fun _ => 1) := by
    rw [hρe _ (sphere_subset_closedBall ha)]
    exact (hg₁f ha).symm
  obtain ⟨k, hk, hka, hkg⟩ := (hp.liftsCubes hps).lift ι (fun u => g₁ (ρ u))
    (hg₁.comp_continuous hρ hρb) (fun _ => 1) (f fun _ => 1) ha1
  have hkf : EqOn k f (sphere 0 1) := by
    refine hp.eqOn_of_comp_eqOn (isPreconnected_sphere ?_ 0 1) hk.continuousOn hf
      (fun u hu => ?_) ha hka
    · rw [rank_fun']
      exact_mod_cast hι
    · show p (k u) = p (f u)
      rw [hkg u, hρe u (sphere_subset_closedBall hu)]
      exact hg₁f hu
  refine ⟨k, hk.continuousOn, ?_, hkf⟩
  have h1 : IsPathConnected (k '' closedBall (0 : ι → ℝ) 1) :=
    ((convex_closedBall (0 : ι → ℝ) 1).isPathConnected
      ⟨0, mem_closedBall_self zero_le_one⟩).image hk
  have h2 : k '' closedBall (0 : ι → ℝ) 1 ⊆ p ⁻¹' A := by
    rintro _ ⟨u, hu, rfl⟩
    show p (k u) ∈ A
    rw [hkg u]
    exact hg₁A (hρb u)
  have h3 := h1.subset_pathComponentIn (mem_image_of_mem k (sphere_subset_closedBall ha)) h2
  rw [hka, pathComponentIn_congr (hfs ha)] at h3
  exact fun u hu => h3 (mem_image_of_mem k hu)

/-- Near points of `A` can be joined by short paths in `A`. -/
def LocallyJoined (A : Set W) : Prop :=
  ∀ w ∈ A, ∀ U ∈ 𝓝 w, ∃ V ∈ 𝓝 w, ∀ w' ∈ V, w' ∈ A → JoinedIn (A ∩ U) w w'

/-- The preimage under a covering map of a set in which near points can be joined. -/
theorem LocallyJoined.eventually_preimage (hp : IsCoveringMap p) {A : Set W} (hA : LocallyJoined A)
    {z : Z} (hz : p z ∈ A) : ∀ᶠ z' in 𝓝 z, z' ∈ p ⁻¹' A → JoinedIn (p ⁻¹' A) z z' := by
  obtain ⟨e, hze, he⟩ := hp.isLocalHomeomorph z
  have hpe : ∀ y, p y = e y := fun y => congrFun he y
  have hz1 : p z ∈ e.target := by
    rw [hpe]
    exact e.map_source hze
  obtain ⟨V, hV, hVA⟩ := hA (p z) hz e.target (e.open_target.mem_nhds hz1)
  filter_upwards [e.open_source.mem_nhds hze, hp.continuous.continuousAt.preimage_mem_nhds hV]
    with z' h2 h3 h4
  have h7 := (hVA (p z') h3 h4).map_continuousOn (f := e.symm)
    (e.continuousOn_symm.mono inter_subset_right)
  have h8 : e.symm (p z) = z := by
    rw [hpe]
    exact e.left_inv hze
  have h9 : e.symm (p z') = z' := by
    rw [hpe]
    exact e.left_inv h2
  rw [h8, h9] at h7
  refine h7.mono ?_
  rintro _ ⟨y, ⟨hy, hye⟩, rfl⟩
  show p (e.symm y) ∈ A
  rw [hpe, e.right_inv hye]
  exact hy

/-- The lift of a path in `A`. -/
theorem exists_lift_path (hp : IsCoveringMap p) {x y : W} (γ : Path x y) {z : Z} (hz : p z = x) :
    ∃ Γ : Path z ((hp.liftPath γ z (γ.source.trans hz.symm)) 1), ∀ u, p (Γ u) = γ u :=
  ⟨⟨hp.liftPath γ z (γ.source.trans hz.symm), hp.liftPath_zero _ _ _, rfl⟩, fun u =>
    congrFun (hp.liftPath_lifts γ z (γ.source.trans hz.symm)) u⟩

/-- **The hypotheses on the lifts follow from hypotheses in the base.** -/
theorem isLift_of_mirrors (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hZ : WeaklyContractible (univ : Set Z)) {F : J → Set W}
    (hloc : ∀ j, LocallyJoined (F j)) (hpath : ∀ j, IsPathConnected (F j))
    (hinc : ∀ s : Finset J, s.Nonempty → (⋂ j ∈ s, F j).Nonempty → Incompressible (⋂ j ∈ s, F j))
    (htop : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) →
      ∃ i ∈ s, ∀ t ⊆ s, i ∈ t → (⋂ j ∈ t, F j).Nonempty ∧
        ∀ x ∈ ⋂ j ∈ t, F j, ∀ y ∈ ⋂ j ∈ t, F j, ∀ γ : Path x y, (∀ u, γ u ∈ F i) →
          ∃ γ' : Path x y, (∀ u, γ' u ∈ ⋂ j ∈ t, F j) ∧ γ.Homotopic γ') :
    IsLift (Lift.index : Lift (fun j => p ⁻¹' F j) → J) Lift.carrier := by
  have hpre : ∀ t : Finset J, (⋂ j ∈ t, p ⁻¹' F j) = p ⁻¹' ⋂ j ∈ t, F j := by
    intro t
    simp only [preimage_iInter]
  refine isLift_components hZ (fun j z hz => ?_) (fun s hs z hz => ?_) fun s hs hmeet => ?_
  · exact (hloc j).eventually_preimage hp hz
  · rw [hpre] at hz ⊢
    exact weaklyContractible_component hp hps hZ (hinc s hs ⟨p z, hz⟩) hz
  · obtain ⟨i, hi, hit⟩ := htop s hs fun j hj k hk => by
      obtain ⟨z, hz1, hz2⟩ := hmeet j hj k hk
      exact ⟨p z, hz1, hz2⟩
    refine ⟨i, hi, fun t ht hi0 z hz => ?_⟩
    obtain ⟨⟨w, hw⟩, hmove⟩ := hit t ht hi0
    rw [hpre]
    have hsub : p ⁻¹' (⋂ j ∈ t, F j) ⊆ p ⁻¹' F i := fun y hy => mem_iInter₂.1 hy i hi0
    -- a point of the component over the intersection
    obtain ⟨γ, hγ⟩ := (hpath i).joinedIn (p z) hz w (mem_iInter₂.1 hw i hi0)
    obtain ⟨Γ, hΓ⟩ := exists_lift_path hp γ rfl
    obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = (hp.liftPath γ z (γ.source.trans rfl)) 1 := ⟨_, rfl⟩
    have hpz₁ : p z₁ = w := by
      have h1 := hΓ 1
      rw [Γ.target, γ.target] at h1
      rw [hz₁]
      exact h1
    have hz₁C : JoinedIn (p ⁻¹' F i) z z₁ := by
      rw [hz₁]
      exact ⟨Γ, fun u => by
        show p (Γ u) ∈ F i
        rw [hΓ u]
        exact hγ u⟩
    refine ⟨z₁, ⟨hz₁C, ?_⟩, fun {z₂} hz₂ => ?_⟩
    · show p z₁ ∈ ⋂ j ∈ t, F j
      rw [hpz₁]
      exact hw
    -- a path from `z₁` to `z₂` in the preimage of the intersection
    obtain ⟨Δ, hΔ⟩ : JoinedIn (p ⁻¹' F i) z₁ z₂ := hz₁C.symm.trans hz₂.1
    have hz₁A : p z₁ ∈ ⋂ j ∈ t, F j := by
      rw [hpz₁]
      exact hw
    obtain ⟨δ, hδ, hhom⟩ := hmove (p z₁) hz₁A (p z₂) hz₂.2 (Δ.map hp.continuous) fun u => hΔ u
    have h1 : hp.liftPath (Δ.map hp.continuous) z₁ (Δ.map hp.continuous).source =
        (Δ : C(I, Z)) :=
      ((hp.eq_liftPath_iff' (Δ.map hp.continuous).source).2 ⟨rfl, Δ.source⟩).symm
    have h2 := hp.liftPath_apply_one_eq_of_homotopicRel hhom z₁ (Δ.map hp.continuous).source δ.source
    obtain ⟨Λ, hΛ⟩ := exists_lift_path hp δ rfl
    have h3 : (hp.liftPath δ z₁ (δ.source.trans rfl)) 1 = z₂ := by
      have h4 := congrArg (fun G : C(I, Z) => G 1) h1
      exact h2.symm.trans (h4.trans Δ.target)
    have hΛA : range Λ ⊆ p ⁻¹' ⋂ j ∈ t, F j := by
      rintro _ ⟨u, rfl⟩
      show p (Λ u) ∈ ⋂ j ∈ t, F j
      rw [hΛ u]
      exact hδ u
    haveI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1 : Convex ℝ (Icc (0 : ℝ) 1)).isPathConnected
        ⟨0, left_mem_Icc.2 zero_le_one⟩)
    have h4 : range Λ ⊆ pathComponentIn (p ⁻¹' F i) z := by
      have h5 := (isPathConnected_range Λ.continuous).subset_pathComponentIn
        ⟨0, Λ.source⟩ (hΛA.trans hsub)
      have h6 : z₁ ∈ pathComponentIn (p ⁻¹' F i) z := hz₁C
      rwa [pathComponentIn_congr h6] at h5
    have h5 : JoinedIn (pathComponentIn (p ⁻¹' F i) z ∩ p ⁻¹' ⋂ j ∈ t, F j) z₁
        ((hp.liftPath δ z₁ (δ.source.trans rfl)) 1) :=
      ⟨Λ, fun u => ⟨h4 (mem_range_self u), hΛA (mem_range_self u)⟩⟩
    rwa [h3] at h5

/-- **Davis' reflection theorem, with the hypotheses in the base.**  Let `W` have a weakly contractible
covering space, and let finitely many mirrors be given as in `isLift_of_mirrors`.  Then the reflected
space is path connected, and its homotopy groups in degrees at least two vanish. -/
theorem aspherical_reflected [Finite J] (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hZ : WeaklyContractible (univ : Set Z)) {F : J → Set W}
    (hloc : ∀ j, LocallyJoined (F j)) (hpath : ∀ j, IsPathConnected (F j))
    (hinc : ∀ s : Finset J, s.Nonempty → (⋂ j ∈ s, F j).Nonempty → Incompressible (⋂ j ∈ s, F j))
    (htop : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) →
      ∃ i ∈ s, ∀ t ⊆ s, i ∈ t → (⋂ j ∈ t, F j).Nonempty ∧
        ∀ x ∈ ⋂ j ∈ t, F j, ∀ y ∈ ⋂ j ∈ t, F j, ∀ γ : Path x y, (∀ u, γ u ∈ F i) →
          ∃ γ' : Path x y, (∀ u, γ' u ∈ ⋂ j ∈ t, F j) ∧ γ.Homotopic γ') :
    PathConnectedSpace (Reflected F) ∧
      ∀ k : ℕ, 2 ≤ k → ∀ m : Reflected F, Subsingleton (HomotopyGroup.Pi k (Reflected F) m) := by
  have h := isLift_of_mirrors hp hps hZ hloc hpath hinc htop
  have hr : Function.Surjective (Lift.index : Lift (fun j => p ⁻¹' F j) → J) :=
    Lift.index_surjective fun j => (hpath j).nonempty.preimage hps
  have hE : ∀ j, p ⁻¹' F j = colour (Lift.index : Lift (fun j => p ⁻¹' F j) → J) Lift.carrier j :=
    fun j => (Lift.colour_eq (fun j => p ⁻¹' F j) j).symm
  exact ⟨pathConnectedSpace_reflected hp hps hr hE h,
    fun _ hk m => subsingleton_homotopyGroup_reflected hp hps hr hE h hk m⟩

end Base

end GroupApproximation.Aspherical
