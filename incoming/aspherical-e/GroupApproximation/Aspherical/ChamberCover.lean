import GroupApproximation.Aspherical.Bridge
import GroupApproximation.Aspherical.ChamberHomology
import GroupApproximation.Aspherical.ChamberLoops
import GroupApproximation.Aspherical.ClsPullback
import GroupApproximation.Aspherical.LoopHomology

/-!
# The universal covering after the exchange of a piece

Let `p : E → W` be a covering with group `N`, where `E` is simply connected and has no homology in
positive degrees.  Let `φ : N → Q` be onto with an acyclic kernel, and `c : W → Cls Q` the map that
belongs to it.  Take a piece out of `W` and glue in another one; this gives a space `Y`.  Let
`c' : Y → Cls Q` be a map that agrees with `c` on the common part (`exists_exchange` in the file
`Exchange` gives one).

`exchange_cover`: the covering `Pull c'` of `Y`, with group `Q`, is again simply connected and
without homology in positive degrees, if

* over the old piece the covering `Pull c` consists of disjoint copies of a space `B` without
  homology in positive degrees,
* over the new piece the covering `Pull c'` consists of disjoint copies of a simply connected space
  `B'` without homology in positive degrees,
* the loops of the old piece generate the kernel of `φ` as a normal subgroup of `N`,
* the common part is path connected in `E`, and so is its part in `B'`.

The space `Pull c` has no homology because it is the quotient of `E` by the kernel of `φ`.  From
there to `Pull c'` the homology is carried over by `isZero_homology_exchange`, and the loops by
`simplyConnectedSpace_exchange`.

* `IsPiece` says what "disjoint copies of `B`" means, and `isPiece_of_orbits` gives it for a
  covering of a piece with a group `M` that is embedded in `Q`.
* `Pull.transfer`: over the common part the two coverings are the same.
* `closure_ker_eq_top`: the condition on the kernel of `φ`, in the form that is used.
-/

namespace GroupApproximation.Aspherical

open CategoryTheory.Limits Set Topology
open GroupApproximation.HopfDegreeOne
open GroupApproximation.HopfDegreeOne.Detect (StepFun Cls proj isQuotientCoveringMap_proj)
open scoped unitInterval

noncomputable section

/-! ## 1. Paths in the translates of a sheet -/

section Sheet

variable {Q Z : Type} [Group Q] [TopologicalSpace Z] [MulAction Q Z] [ContinuousConstSMul Q Z]
  {C S P : Set Z}

/-- A path in `S` that begins in a translate of `C` stays in it. -/
theorem IsSheet.path_mem (h : IsSheet Q C S) {a b : Z} (γ : Path a b) (hγ : ∀ t, γ t ∈ S) {q : Q}
    (ha : a ∈ moved C q) (t : I) : γ t ∈ moved C q := by
  have hopen : ∀ q' : Q, IsOpen {t : I | γ t ∈ moved C q'} := fun q' ↦
    (h.isOpen_moved q').preimage γ.continuous
  have hclosed : IsClosed {t : I | γ t ∈ moved C q} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨q', hq'⟩ := (h.mem_iff (γ s)).1 (hγ s)
    refine Filter.mem_of_superset ((hopen q').mem_nhds hq') fun s' hs' hs'' ↦ hs ?_
    have e : moved C q = moved C q' := h.moved_eq hs'' hs'
    change γ s ∈ moved C q
    rw [e]
    exact hq'
  have h0 : (0 : I) ∈ {t : I | γ t ∈ moved C q} := by
    change γ 0 ∈ moved C q
    rwa [γ.source]
  have h1 : {t : I | γ t ∈ moved C q} = univ := IsClopen.eq_univ ⟨hclosed, hopen q⟩ ⟨0, h0⟩
  have h2 : t ∈ {t : I | γ t ∈ moved C q} := by
    rw [h1]
    exact mem_univ t
  exact h2

/-- A translate is homeomorphic to `C`. -/
def movedHomeo (C : Set Z) (q : Q) : moved C q ≃ₜ C where
  toFun z := ⟨q • (z : Z), z.2⟩
  invFun w := ⟨q⁻¹ • (w : Z), smul_inv_smul_mem q w⟩
  left_inv z := Subtype.ext (inv_smul_smul q (z : Z))
  right_inv w := Subtype.ext (smul_inv_smul q (w : Z))
  continuous_toFun := ((continuous_const_smul q).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul q⁻¹).comp continuous_subtype_val).subtype_mk _

/-- If `C` is simply connected, then all loops in `S` contract. -/
theorem IsSheet.homotopic_refl (hC : SimplyConnectedSpace C) (h : IsSheet Q C S) {z : Z}
    (p : Path z z) (hp : ∀ t, p t ∈ S) : p.Homotopic (Path.refl z) := by
  have hz : z ∈ S := by
    have h1 := hp 0
    rwa [p.source] at h1
  obtain ⟨q, hq⟩ := (h.mem_iff z).1 hz
  have h1 : ∀ t, p t ∈ moved C q := h.path_mem p hp hq
  haveI : SimplyConnectedSpace (moved C q) :=
    (movedHomeo C q).toHomotopyEquiv.simplyConnectedSpace
  have h2 : (within p h1).Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  have h3 : ((within p h1).map continuous_subtype_val).Homotopic
      ((Path.refl _).map continuous_subtype_val) :=
    h2.map (⟨Subtype.val, continuous_subtype_val⟩ : C(moved C q, Z))
  have e1 : (within p h1).map continuous_subtype_val = p := Path.ext (funext fun _ ↦ rfl)
  have e2 : (Path.refl (⟨z, hq⟩ : moved C q)).map continuous_subtype_val = Path.refl z :=
    Path.ext (funext fun _ ↦ rfl)
  rw [e1, e2] at h3
  exact h3

/-- Every point of `S` can be joined in `S` to a point of `P`, if `P` is invariant and meets `C`. -/
theorem IsSheet.exists_joinedIn (h : IsSheet Q C S) (hC : IsPathConnected C)
    (hP : ∀ (q : Q) (z : Z), z ∈ P → q • z ∈ P) (hne : (C ∩ P).Nonempty) {z : Z} (hz : z ∈ S) :
    ∃ a ∈ P, JoinedIn S a z := by
  obtain ⟨q, hq⟩ := (h.mem_iff z).1 hz
  obtain ⟨a, haC, haP⟩ := hne
  have h1 : JoinedIn ((fun w : Z ↦ q⁻¹ • w) '' C) (q⁻¹ • a) (q⁻¹ • q • z) :=
    (hC.joinedIn a haC (q • z) hq).map (continuous_const_smul q⁻¹)
  have h2 : (fun w : Z ↦ q⁻¹ • w) '' C ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact h.moved_subset q (smul_inv_smul_mem q ⟨w, hw⟩)
  refine ⟨q⁻¹ • a, hP _ _ haP, ?_⟩
  have h3 := h1.mono h2
  rwa [inv_smul_smul] at h3

/-- Two points of `P` that can be joined in `S` can be joined in `P ∩ S`, if `P` is invariant and
`C ∩ P` is path connected. -/
theorem IsSheet.joinedIn_inter (h : IsSheet Q C S)
    (hP : ∀ (q : Q) (z : Z), z ∈ P → q • z ∈ P) (hCP : IsPathConnected (C ∩ P)) {a b : Z}
    (ha : a ∈ P) (hb : b ∈ P) (hab : JoinedIn S a b) : JoinedIn (P ∩ S) a b := by
  obtain ⟨γ, hγ⟩ := hab
  have haS : a ∈ S := by
    have h1 := hγ 0
    rwa [γ.source] at h1
  obtain ⟨q, hq⟩ := (h.mem_iff a).1 haS
  have hq' : q • b ∈ C := by
    have h1 : γ 1 ∈ moved C q := h.path_mem γ hγ hq 1
    rw [γ.target] at h1
    exact h1
  have h1 : JoinedIn ((fun w : Z ↦ q⁻¹ • w) '' (C ∩ P)) (q⁻¹ • q • a) (q⁻¹ • q • b) :=
    (hCP.joinedIn (q • a) ⟨hq, hP q a ha⟩ (q • b) ⟨hq', hP q b hb⟩).map
      (continuous_const_smul q⁻¹)
  have h2 : (fun w : Z ↦ q⁻¹ • w) '' (C ∩ P) ⊆ P ∩ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hP _ _ hw.2, h.moved_subset q (smul_inv_smul_mem q ⟨w, hw.1⟩)⟩
  have h3 := h1.mono h2
  rwa [inv_smul_smul, inv_smul_smul] at h3

end Sheet

/-! ## 2. The covering over a piece -/

section Piece

variable {Y Q B : Type} [TopologicalSpace Y] [Group Q] [TopologicalSpace B] {c : C(Y, Cls Q)}
  {O : Set Y} {P : B → Y} {Φ : C(B, StepFun Q)}

/-- **Over `O` the covering `Pull c` consists of disjoint copies of `B`.**  The space `B` lies over
`O` by a local homeomorphism `P`, and in `Pull c` by the pair `(P, Φ)`. -/
structure IsPiece (c : C(Y, Cls Q)) (O : Set Y) (P : B → Y) (Φ : C(B, StepFun Q)) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph P
  range_eq : range P = O
  over_eq : ∀ b, c (P b) = proj (Φ b)
  injective : ∀ b b', P b = P b' → Φ b = Φ b' → b = b'
  /-- If `q` moves one point of the copy into the copy, then it moves all of them into the copy. -/
  translate : ∀ (q : Q) (b b' : B), P b' = P b → Φ b' = q • Φ b →
    ∀ b₁, ∃ b₂, P b₂ = P b₁ ∧ Φ b₂ = q • Φ b₁

/-- The copy of `B` in the covering. -/
def IsPiece.copy (h : IsPiece c O P Φ) : Set (Pull c) := range (Pull.lift P Φ h.over_eq)

theorem IsPiece.isOpenEmbedding (h : IsPiece c O P Φ) :
    IsOpenEmbedding (Pull.lift P Φ h.over_eq) := by
  have hcont : Continuous (Pull.lift P Φ h.over_eq) :=
    Pull.continuous_mk h.isLocalHomeomorph.continuous Φ.continuous h.over_eq
  have h1 : IsLocalHomeomorph ((Pull.down : Pull c → Y) ∘ Pull.lift P Φ h.over_eq) :=
    h.isLocalHomeomorph
  exact (h1.of_comp Pull.isQuotientCoveringMap_down.isCoveringMap.isLocalHomeomorph
    hcont).isOpenEmbedding_of_injective fun b b' hb ↦
      h.injective b b' (congrArg Pull.down hb) (congrArg Pull.up hb)

/-- The copy is homeomorphic to `B`. -/
def IsPiece.homeo (h : IsPiece c O P Φ) : B ≃ₜ h.copy :=
  h.isOpenEmbedding.isEmbedding.toHomeomorph

theorem IsPiece.isSheet (h : IsPiece c O P Φ) :
    IsSheet Q h.copy ((Pull.down : Pull c → Y) ⁻¹' O) where
  isOpen := h.isOpenEmbedding.isOpen_range
  mem_iff z := by
    constructor
    · intro hz
      have hz' : z.down ∈ range P := by
        rw [h.range_eq]
        exact hz
      obtain ⟨b, hb⟩ := hz'
      have h1 : proj (Φ b) = proj z.up := by rw [← h.over_eq, hb, z.over_eq]
      obtain ⟨q, hq⟩ := isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 h1
      have hq' : q • z.up = Φ b := hq
      exact ⟨q, b, Pull.ext hb hq'.symm⟩
    · rintro ⟨q, b, hb⟩
      have h1 : P b = z.down := congrArg Pull.down hb
      change z.down ∈ O
      rw [← h1, ← h.range_eq]
      exact mem_range_self b
  same := by
    rintro q _ ⟨b, rfl⟩ ⟨b', hb'⟩ _ ⟨b₁, rfl⟩
    obtain ⟨b₂, h1, h2⟩ := h.translate q b b' (congrArg Pull.down hb') (congrArg Pull.up hb') b₁
    exact ⟨b₂, Pull.ext h1 h2⟩

theorem IsPiece.isZero_homology (h : IsPiece c O P Φ)
    (hB : ∀ i : ℕ, 0 < i → IsZero (Homology i B)) {i : ℕ} (hi : 0 < i) :
    IsZero (Homology i ((Pull.down : Pull c → Y) ⁻¹' O)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  exact h.isSheet.isZero_homology (isZero_homology_of_homeomorph h.homeo.symm (hB _ hi))

/-- **A covering of a piece with a group that is embedded in `Q`.**  Let `P : B' → Y` be a map whose
fibres are the orbits of a group `M`, and which is a local homeomorphism over the open set `O`.  Let
`Φ : B' → StepFun Q` lie over `c`, compatible with an injective homomorphism `μ : M → Q`.  Then the
part of `B'` over `O` is a piece. -/
theorem isPiece_of_orbits {B' M : Type} [TopologicalSpace B'] [Group M] [MulAction M B']
    {P : B' → Y} (hP : Continuous P) (hO : IsOpen O) (hloc : IsLocalHomeomorphOn P (P ⁻¹' O))
    (hOP : O ⊆ range P) (hsmul : ∀ (m : M) (b : B'), P (m • b) = P b)
    (horb : ∀ b b', P b = P b' → ∃ m : M, m • b' = b) {μ : M →* Q} (hμ : Function.Injective μ)
    {Φ : C(B', StepFun Q)} (hΦ : ∀ (m : M) (b : B'), Φ (m • b) = μ m • Φ b)
    (hc : ∀ b, c (P b) = proj (Φ b)) :
    IsPiece c O (fun b : P ⁻¹' O ↦ P b) (Φ.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  refine ⟨?_, ?_, fun b ↦ hc b, ?_, ?_⟩
  · exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hloc.comp
      (hO.preimage hP).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun b _ ↦ b.2)
  · ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact b.2
    · intro hy
      obtain ⟨b, rfl⟩ := hOP hy
      exact ⟨⟨b, hy⟩, rfl⟩
  · intro b b' h1 h2
    have h2' : Φ b = Φ b' := h2
    obtain ⟨m, hm⟩ := horb b b' h1
    have h3 : μ m • Φ b' = (1 : Q) • Φ b' := by rw [← hΦ, hm, h2', one_smul]
    have h4 : μ m = 1 := IsCancelSMul.right_cancel _ _ _ h3
    have h5 : m = 1 := hμ (h4.trans (map_one μ).symm)
    rw [h5, one_smul] at hm
    exact Subtype.ext hm.symm
  · intro q b b' h1 h2 b₁
    have h2' : Φ b' = q • Φ b := h2
    obtain ⟨m, hm⟩ := horb b' b h1
    have h3 : μ m • Φ b = q • Φ b := by rw [← hΦ, hm, h2']
    have h4 : μ m = q := IsCancelSMul.right_cancel _ _ _ h3
    have h5 : P (m • (b₁ : B')) ∈ O := by
      rw [hsmul]
      exact b₁.2
    refine ⟨⟨m • (b₁ : B'), h5⟩, hsmul m b₁, ?_⟩
    change Φ (m • (b₁ : B')) = q • Φ b₁
    rw [hΦ, h4]

/-- The inclusion of `A` in `Y` is a local homeomorphism over the interior points of `A`. -/
theorem isLocalHomeomorphOn_val {A : Set Y} (hO : IsOpen O) (hOA : O ⊆ A) :
    IsLocalHomeomorphOn (Subtype.val : A → Y) (Subtype.val ⁻¹' O) := by
  refine isLocalHomeomorphOn_iff_isOpenEmbedding_restrict.2 fun x hx ↦
    ⟨Subtype.val ⁻¹' O, (hO.preimage continuous_subtype_val).mem_nhds hx,
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  rw [range_restrict, Subtype.image_preimage_coe, inter_eq_right.2 hOA]
  exact hO

/-- The same for a covering `p' : B' → A` with group `M` of a set `A` that contains `O`. -/
theorem isPiece_of_covering {B' M : Type} [TopologicalSpace B'] [Group M] [MulAction M B']
    {A : Set Y} {p' : B' → A} (hp' : IsQuotientCoveringMap p' M) (hO : IsOpen O) (hOA : O ⊆ A)
    {μ : M →* Q} (hμ : Function.Injective μ) {Φ : C(B', StepFun Q)}
    (hΦ : ∀ (m : M) (b : B'), Φ (m • b) = μ m • Φ b) (hc : ∀ b, c (p' b) = proj (Φ b)) :
    IsPiece c O (fun b : (fun b : B' ↦ (p' b : Y)) ⁻¹' O ↦ (p' b : Y))
      (Φ.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  refine isPiece_of_orbits (P := fun b : B' ↦ (p' b : Y))
    (continuous_subtype_val.comp hp'.isCoveringMap.continuous) hO
    ((isLocalHomeomorphOn_val hO hOA).comp
      hp'.isCoveringMap.isLocalHomeomorph.isLocalHomeomorphOn fun b hb ↦ hb)
    (fun y hy ↦ ?_) (fun m b ↦ congrArg Subtype.val (hp'.map_smul m)) (fun b b' h ↦ ?_) hμ hΦ hc
  · obtain ⟨b, hb⟩ := hp'.surjective ⟨y, hOA hy⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · obtain ⟨m, hm⟩ := hp'.apply_eq_iff_mem_orbit.1 (Subtype.ext h)
    exact ⟨m, hm⟩

end Piece

/-! ## 3. The common part -/

namespace Pull

variable {W Y Q : Type} [TopologicalSpace W] [TopologicalSpace Y] [Group Q] {c : C(W, Cls Q)}
  {c' : C(Y, Cls Q)} {W₁ : Set W} {Y₁ : Set Y}

theorem over_transfer (h : Y₁ ≃ₜ W₁) (hc : ∀ y : Y₁, c' y = c (h y))
    (z : (down : Pull c' → Y) ⁻¹' Y₁) : c (h ⟨z.1.down, z.2⟩) = proj z.1.up :=
  (hc ⟨z.1.down, z.2⟩).symm.trans z.1.over_eq

theorem over_transfer_symm (h : Y₁ ≃ₜ W₁) (hc : ∀ y : Y₁, c' y = c (h y))
    (z : (down : Pull c → W) ⁻¹' W₁) : c' (h.symm ⟨z.1.down, z.2⟩) = proj z.1.up := by
  rw [hc, h.apply_symm_apply]
  exact z.1.over_eq

/-- **Over the common part the two coverings are the same.** -/
def transfer (h : Y₁ ≃ₜ W₁) (hc : ∀ y : Y₁, c' y = c (h y)) :
    (down : Pull c' → Y) ⁻¹' Y₁ ≃ₜ (down : Pull c → W) ⁻¹' W₁ where
  toFun z := ⟨mk (h ⟨z.1.down, z.2⟩) z.1.up (over_transfer h hc z), (h ⟨z.1.down, z.2⟩).2⟩
  invFun z := ⟨mk (h.symm ⟨z.1.down, z.2⟩) z.1.up (over_transfer_symm h hc z),
    (h.symm ⟨z.1.down, z.2⟩).2⟩
  left_inv z := Subtype.ext (ext (congrArg Subtype.val (h.symm_apply_apply ⟨z.1.down, z.2⟩)) rfl)
  right_inv z := Subtype.ext (ext (congrArg Subtype.val (h.apply_symm_apply ⟨z.1.down, z.2⟩)) rfl)
  continuous_toFun := (continuous_mk (continuous_subtype_val.comp (h.continuous.comp
    ((continuous_down.comp continuous_subtype_val).subtype_mk fun z ↦ z.2)))
      (continuous_up.comp continuous_subtype_val) (over_transfer h hc)).subtype_mk _
  continuous_invFun := (continuous_mk (continuous_subtype_val.comp (h.symm.continuous.comp
    ((continuous_down.comp continuous_subtype_val).subtype_mk fun z ↦ z.2)))
      (continuous_up.comp continuous_subtype_val) (over_transfer_symm h hc)).subtype_mk _

/-- The common part, as an open part of `Pull c`. -/
theorem isOpenEmbedding_transfer (hW₁ : IsOpen W₁) (h : Y₁ ≃ₜ W₁)
    (hc : ∀ y : Y₁, c' y = c (h y)) :
    IsOpenEmbedding fun z : (down : Pull c' → Y) ⁻¹' Y₁ ↦ (transfer h hc z : Pull c) :=
  (hW₁.preimage continuous_down).isOpenEmbedding_subtypeVal.comp (transfer h hc).isOpenEmbedding

theorem range_transfer (h : Y₁ ≃ₜ W₁) (hc : ∀ y : Y₁, c' y = c (h y)) :
    (range fun z : (down : Pull c' → Y) ⁻¹' Y₁ ↦ (transfer h hc z : Pull c)) = down ⁻¹' W₁ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact (transfer h hc x).2
  · intro hz
    exact ⟨(transfer h hc).symm ⟨z, hz⟩,
      congrArg Subtype.val ((transfer h hc).apply_symm_apply ⟨z, hz⟩)⟩

end Pull

/-! ## 4. The kernel is generated by the loops of the old piece -/

/-- Let the kernel of `φ` be the normal closure in `N` of a set `R`, and let every `r` in `R` belong
to a loop in `O`: some path in `E` from a point `e` to `r • e` lies over `O`.  Then the kernel is
generated, as a group, by all its elements that belong to loops in `O`. -/
theorem closure_ker_eq_top {E W N Q : Type} [TopologicalSpace E] [TopologicalSpace W] [Group N]
    [Group Q] [MulAction N E] {p : E → W} (hp : IsQuotientCoveringMap p N) {φ : N →* Q} {O : Set W}
    {R : Set N} (hR : φ.ker = Subgroup.normalClosure R)
    (hpath : ∀ r ∈ R, ∃ (e : E) (γ : Path e (r • e)), ∀ t, p (γ t) ∈ O) :
    Subgroup.closure {k : φ.ker | ∃ (e : E) (γ : Path e (k • e)), ∀ t, p (γ t) ∈ O} = ⊤ := by
  haveI := hp.toContinuousConstSMul
  have key : Subgroup.normalClosure R ≤ (Subgroup.closure
      {k : φ.ker | ∃ (e : E) (γ : Path e (k • e)), ∀ t, p (γ t) ∈ O}).map φ.ker.subtype := by
    change Subgroup.closure (Group.conjugatesOfSet R) ≤ _
    refine (Subgroup.closure_le _).2 fun x hx ↦ ?_
    obtain ⟨r, hr, hrx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨n, hn⟩ := isConj_iff.1 hrx
    have h0 : r ∈ φ.ker := by
      rw [hR]
      exact Subgroup.subset_normalClosure hr
    have hk : n * r * n⁻¹ ∈ φ.ker := φ.normal_ker.conj_mem r h0 n
    obtain ⟨e, γ, hγ⟩ := hpath r hr
    have h1 : (n * r * n⁻¹) • n • e = n • r • e := by
      rw [smul_smul, smul_smul, inv_mul_cancel_right]
    refine ⟨⟨n * r * n⁻¹, hk⟩, Subgroup.subset_closure ⟨n • e,
      (γ.map (continuous_const_smul n)).cast rfl h1, fun t ↦ ?_⟩, hn⟩
    change p (n • γ t) ∈ O
    rw [hp.map_smul]
    exact hγ t
  refine (Subgroup.eq_top_iff' _).2 fun k ↦ ?_
  have h2 : (k : N) ∈ Subgroup.normalClosure R := by
    rw [← hR]
    exact k.2
  obtain ⟨k', hk', e⟩ := key h2
  have e' : k' = k := Subtype.ext e
  rw [← e']
  exact hk'

/-! ## 5. The theorem -/

/-- **The universal covering after the exchange.**  See the head of this file.  The spaces `W` and
`Y` have the open parts `W₁` and `Y₁` in common, by `h`; the open set `W₂` is the old piece and `Y₂`
the new one. -/
theorem exchange_cover {E W Y N Q B B' : Type} [TopologicalSpace E] [TopologicalSpace W]
    [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace B'] [Group N] [Group Q]
    [MulAction N E] {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}
    {c' : C(Y, Cls Q)}
    -- the covering of `W`
    (hp : IsQuotientCoveringMap p N) [SimplyConnectedSpace E]
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (hφ : Function.Surjective φ)
    (hker : IsAcyclicRep (Rep.trivial ℤ φ.ker ℤ))
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    -- the common part
    {W₁ W₂ : Set W} {Y₁ Y₂ : Set Y} (hW₁ : IsOpen W₁) (hY₁ : IsOpen Y₁) (hW : W₁ ∪ W₂ = univ)
    (hY : Y₁ ∪ Y₂ = univ) (h : Y₁ ≃ₜ W₁) (hcc : ∀ y : Y₁, c' y = c (h y))
    (hinter : ∀ y : Y₁, (h y : W) ∈ W₂ ↔ (y : Y) ∈ Y₂) (hconn : IsPathConnected (p ⁻¹' W₁))
    -- the old piece
    {P : B → W} {Φ : C(B, StepFun Q)} (hP : IsPiece c W₂ P Φ)
    (hB : ∀ i : ℕ, 0 < i → IsZero (Homology i B)) {R : Set N}
    (hR : φ.ker = Subgroup.normalClosure R)
    (hpath : ∀ r ∈ R, ∃ (e : E) (γ : Path e (r • e)), ∀ t, p (γ t) ∈ W₂)
    -- the new piece
    {P' : B' → Y} {Φ' : C(B', StepFun Q)} (hP' : IsPiece c' Y₂ P' Φ') [SimplyConnectedSpace B']
    (hB' : ∀ i : ℕ, 0 < i → IsZero (Homology i B')) (hconn' : IsPathConnected (P' ⁻¹' Y₁)) :
    SimplyConnectedSpace (Pull c') ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i (Pull c')) := by
  have hq := Pull.isQuotientCoveringMap_lift hp hφ hF hc
  have hS := hP.isSheet
  have hS' := hP'.isSheet
  have hj := Pull.isOpenEmbedding_transfer hW₁ h hcc
  have hj' : IsOpenEmbedding (Subtype.val : (Pull.down : Pull c' → Y) ⁻¹' Y₁ → Pull c') :=
    (hY₁.preimage Pull.continuous_down).isOpenEmbedding_subtypeVal
  have hcov : (range fun z : (Pull.down : Pull c' → Y) ⁻¹' Y₁ ↦
      (Pull.transfer h hcc z : Pull c)) ∪ Pull.down ⁻¹' W₂ = univ := by
    rw [Pull.range_transfer, ← preimage_union, hW, preimage_univ]
  have hcov' : range (Subtype.val : (Pull.down : Pull c' → Y) ⁻¹' Y₁ → Pull c') ∪
      Pull.down ⁻¹' Y₂ = univ := by
    rw [Subtype.range_coe, ← preimage_union, hY, preimage_univ]
  have hL : (fun z : (Pull.down : Pull c' → Y) ⁻¹' Y₁ ↦ (Pull.transfer h hcc z : Pull c)) ⁻¹'
      (Pull.down ⁻¹' W₂) = Subtype.val ⁻¹' ((Pull.down : Pull c' → Y) ⁻¹' Y₂) :=
    Set.ext fun z ↦ hinter ⟨z.1.down, z.2⟩
  have hinv : ∀ (q : Q) (z : Pull c'), z ∈ (Pull.down : Pull c' → Y) ⁻¹' Y₁ →
      q • z ∈ (Pull.down : Pull c' → Y) ⁻¹' Y₁ := fun _ _ hz ↦ hz
  -- the common part is path connected
  haveI hX : PathConnectedSpace ((Pull.down : Pull c' → Y) ⁻¹' Y₁) := by
    have h1 : IsPathConnected ((Pull.down : Pull c → W) ⁻¹' W₁) := by
      have h2 : Pull.lift p F hc '' (Pull.lift p F hc ⁻¹' (Pull.down ⁻¹' W₁)) =
          Pull.down ⁻¹' W₁ := image_preimage_eq _ hq.surjective
      rw [← h2]
      exact hconn.image hq.continuous
    haveI := isPathConnected_iff_pathConnectedSpace.1 h1
    exact (Pull.transfer h hcc).symm.surjective.pathConnectedSpace
      (Pull.transfer h hcc).symm.continuous
  -- the copy of the new piece
  haveI hC' : SimplyConnectedSpace hP'.copy := hP'.homeo.symm.toHomotopyEquiv.simplyConnectedSpace
  have hCP : IsPathConnected (hP'.copy ∩ (Pull.down : Pull c' → Y) ⁻¹' Y₁) := by
    have h2 : Pull.lift P' Φ' hP'.over_eq '' (Pull.lift P' Φ' hP'.over_eq ⁻¹' (Pull.down ⁻¹' Y₁)) =
        hP'.copy ∩ Pull.down ⁻¹' Y₁ := image_preimage_eq_range_inter
    rw [← h2]
    exact hconn'.image hP'.isOpenEmbedding.continuous
  have hsc : SimplyConnectedSpace (Pull c') :=
    simplyConnectedSpace_exchange hj hj' hS.isOpen_total hS'.isOpen_total hcov hcov' hL
      (fun G _ T hT ↦ hol_eq_one_of_generated hq (S := Pull.down ⁻¹' W₂)
        (closure_ker_eq_top hp hR hpath) hT)
      (fun z l hl ↦ hS'.homotopic_refl hC' l hl)
      (fun z hz ↦ by
        obtain ⟨a, ha, haz⟩ := hS'.exists_joinedIn (isPathConnected_iff_pathConnectedSpace.2
          inferInstance) hinv hCP.nonempty hz
        exact ⟨⟨a, ha⟩, haz⟩)
      fun x y hxy ↦ by
        rw [Subtype.range_coe]
        exact hS'.joinedIn_inter hinv hCP x.2 y.2 hxy
  refine ⟨hsc, fun i hi ↦ ?_⟩
  have hZ : ∀ i : ℕ, 0 < i → IsZero (Homology i (Pull c)) := fun i hi ↦
    isZero_homology_quotient hq inferInstance hE hker i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rcases n with _ | n
  · exact isZero_homology_one fun e l ↦ SimplyConnectedSpace.paths_homotopic l (Path.refl e)
  · exact isZero_homology_exchange hj hj' hS.isOpen_total hS'.isOpen_total hcov hcov' hL hZ
      (fun i hi ↦ hP.isZero_homology hB hi) (fun i hi ↦ hP'.isZero_homology hB' hi) n.succ_pos

end

end GroupApproximation.Aspherical
