import GroupApproximation.Cobordism.Index

/-!
# Framed bordisms

The presheaf `Bord n` on `Γ × Δⁿ` of framed `n`-dimensional bordisms. The definition is the one of
Calaque and Scheimbauer (arXiv:1509.08906), in the version with cut points instead of intervals
(their Section 6.2.3). The idea is Lurie's (arXiv:0905.0465), but the condition at the cut points is the one of
Calaque and Scheimbauer, which asks for more; they compare the two in their Section 6.3. The families over
affine simplices are as in Galatius, Madsen, Tillmann and Weiss.

An `l`-simplex over `(⟨m⟩, [k₀], …, [kₙ₋₁])` consists of
* a family `M` of `n`-manifolds without boundary over the affine `l`-simplex, embedded in
  `ℝ^∞ × ℝⁿ × simplex`, proper over `ℝⁿ × simplex`, and submersive over the simplex,
* a decomposition of `M` into `m` open and closed parts,
* a framing of the vertical tangent bundle of `M`,
* `kᵢ + 1` cut points in the direction `i`, smooth in the parameter,
such that over a cut point of the direction `i` the map from `M` to the coordinates `i, …, n - 1` is a
submersion.

Only the part between the first and the last cut point matters up to homotopy. This version is equivalent to
the one with intervals: Calaque and Scheimbauer state it, and there is a proof on paper in
`research/artifacts/cobordism-cut-points-and-intervals-2026-12-17.md`.
It is not a theorem in these files.
-/

set_option autoImplicit false

open CategoryTheory Opposite
open scoped ContDiff Topology

noncomputable section

namespace GroupApproximation.Cobordism

/-! ## Affine simplices -/

/-- The affine simplex: real barycentric coordinates with sum one, negative ones allowed. -/
abbrev AffSimplex (l : ℕ) : Type := {s : Fin (l + 1) → ℝ // ∑ i, s i = 1}

/-- The linear map that sends the vertex `i` to the vertex `θ i`. -/
def sumAlong {l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) (s : Fin (l' + 1) → ℝ) : Fin (l + 1) → ℝ :=
  fun j => ∑ i, if θ i = j then s i else 0

lemma contDiff_sumAlong {l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) :
    ContDiff ℝ ∞ (sumAlong θ) := by
  refine contDiff_pi.2 fun j => ?_
  change ContDiff ℝ ∞ fun s : Fin (l' + 1) → ℝ => ∑ i, if θ i = j then s i else 0
  refine ContDiff.sum fun i _ => ?_
  by_cases h : θ i = j
  · simp only [if_pos h]
    exact contDiff_apply ℝ ℝ i
  · simp only [if_neg h]
    exact contDiff_const

lemma sum_sumAlong {l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) (s : Fin (l' + 1) → ℝ) :
    ∑ j, sumAlong θ s j = ∑ i, s i := by
  change ∑ j, ∑ i, (if θ i = j then s i else 0) = ∑ i, s i
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

lemma sumAlong_id {l : ℕ} (s : Fin (l + 1) → ℝ) : sumAlong id s = s := by
  funext j
  change ∑ i, (if i = j then s i else 0) = s j
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

lemma sumAlong_sumAlong {l l' l'' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1))
    (θ' : Fin (l'' + 1) → Fin (l' + 1)) (s : Fin (l'' + 1) → ℝ) :
    sumAlong θ (sumAlong θ' s) = sumAlong (θ ∘ θ') s := by
  funext j
  change ∑ i, (if θ i = j then ∑ k, (if θ' k = i then s k else 0) else 0) =
    ∑ k, if θ (θ' k) = j then s k else 0
  have h : ∀ i, (if θ i = j then ∑ k, (if θ' k = i then s k else 0) else 0) =
      ∑ k, if θ' k = i then (if θ i = j then s k else 0) else 0 := by
    intro i
    by_cases hi : θ i = j
    · simp [hi]
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The affine map of simplices given on vertices by `θ`. -/
def push {l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) (s : AffSimplex l') : AffSimplex l :=
  ⟨sumAlong θ s.1, (sum_sumAlong θ s.1).trans s.2⟩

lemma continuous_push {l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) : Continuous (push θ) :=
  ((contDiff_sumAlong θ).continuous.comp continuous_subtype_val).subtype_mk _

lemma push_id {l : ℕ} (s : AffSimplex l) : push id s = s :=
  Subtype.ext (sumAlong_id s.1)

lemma push_push {l l' l'' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) (θ' : Fin (l'' + 1) → Fin (l' + 1))
    (s : AffSimplex l'') : push θ (push θ' s) = push (θ ∘ θ') s :=
  Subtype.ext (sumAlong_sumAlong θ θ' s.1)

instance (l : ℕ) : LocallyCompactSpace (AffSimplex l) := by
  have h : IsClosed {s : Fin (l + 1) → ℝ | ∑ i, s i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact (Topology.IsClosedEmbedding.subtypeVal h).locallyCompactSpace

/-! ## The ambient space -/

/-- Points of `ℝ^∞ × ℝⁿ × simplex`. -/
abbrev Pt (n l : ℕ) : Type := (ℕ → ℝ) × (Fin n → ℝ) × AffSimplex l

/-- The change of parameters on the ambient space. -/
def movePt {n l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) (p : Pt n l') : Pt n l :=
  (p.1, p.2.1, push θ p.2.2)

lemma continuous_movePt {n l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) :
    Continuous (movePt (n := n) θ) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_push θ).comp (continuous_snd.comp continuous_snd)))

lemma movePt_id {n l : ℕ} (p : Pt n l) : movePt id p = p :=
  Prod.ext rfl (Prod.ext rfl (push_id p.2.2))

lemma movePt_movePt {n l l' l'' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1))
    (θ' : Fin (l'' + 1) → Fin (l' + 1)) (p : Pt n l'') :
    movePt θ (movePt θ' p) = movePt (θ ∘ θ') p :=
  Prod.ext rfl (Prod.ext rfl (push_push θ θ' p.2.2))

/-- The finite-dimensional space `ℝᴺ × ℝⁿ × ℝ^(l+1)` in which charts are written. -/
abbrev Loc (N n l : ℕ) : Type := (Fin N → ℝ) × (Fin n → ℝ) × (Fin (l + 1) → ℝ)

/-- The first `N` coordinates of a point, and all the others. -/
def loc (N : ℕ) {n l : ℕ} (p : Pt n l) : Loc N n l :=
  (fun r => p.1 r, p.2.1, p.2.2.1)

/-- The first `N` coordinates of a vertical vector, and its part in `ℝⁿ`. -/
def locVec (N : ℕ) {n : ℕ} (w : (ℕ → ℝ) × (Fin n → ℝ)) : (Fin N → ℝ) × (Fin n → ℝ) :=
  (fun r => w.1 r, w.2)

/-- The change of parameters in charts. -/
def moveLoc {N n l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) (z : Loc N n l') : Loc N n l :=
  (z.1, z.2.1, sumAlong θ z.2.2)

lemma contDiff_moveLoc {N n l l' : ℕ} (θ : Fin (l' + 1) → Fin (l + 1)) :
    ContDiff ℝ ∞ (moveLoc (N := N) (n := n) θ) :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_sumAlong θ).comp (contDiff_snd.comp contDiff_snd)))

/-- The derivative of `F` along the fibre, that is, with fixed parameter. -/
def vertDeriv {N n l : ℕ} (F : Loc N n l → Fin N → ℝ) (z : Loc N n l) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) :=
  fderiv ℝ (fun y : (Fin N → ℝ) × (Fin n → ℝ) => F (y.1, y.2, z.2.2)) (z.1, z.2.1)

/-! ## Smoothness

A subset of the ambient space with labels in `Fin m` is a function `col` with values in
`Option (Fin m)`; the value `none` means that the point is not in the subset. -/

/-- Near `p` the subset given by `col` is a smooth family of `n`-manifolds in `ℝᴺ × ℝⁿ`, the labels are
constant, and `frame` is a smooth framing of the vertical tangent spaces. -/
structure SmoothAt {n m l : ℕ} (col : Pt n l → Option (Fin m))
    (frame : Pt n l → Fin n → (ℕ → ℝ) × (Fin n → ℝ)) (N : ℕ) (p : Pt n l) : Prop where
  /-- only the first `N` of the coordinates of `ℝ^∞` are used -/
  flat : ∀ r, N ≤ r → p.1 r = 0 ∧ ∀ a, (frame p a).1 r = 0
  /-- `F = 0` is a regular equation of the subset, and `G` extends the framing -/
  chart : ∃ (F : Loc N n l → Fin N → ℝ) (G : Loc N n l → Fin n → (Fin N → ℝ) × (Fin n → ℝ)),
    ContDiffAt ℝ ∞ F (loc N p) ∧ ContDiffAt ℝ ∞ G (loc N p) ∧
    (∀ᶠ q in 𝓝 p, (col q ≠ none ↔ (∀ r, N ≤ r → q.1 r = 0) ∧ F (loc N q) = 0) ∧
      (col q ≠ none → col q = col p ∧ ∀ a, locVec N (frame q a) = G (loc N q) a)) ∧
    Function.Surjective (vertDeriv F (loc N p)) ∧
    LinearIndependent ℝ (G (loc N p)) ∧
    ∀ a, vertDeriv F (loc N p) (G (loc N p) a) = 0

/-! ## Bordisms -/

/-- An `l`-simplex of the space of framed bordisms over `(⟨m⟩, [k₀], …, [kₙ₋₁])`. -/
@[ext]
structure Cell (n m : ℕ) (k : Fin n → ℕ) (l : ℕ) where
  /-- the manifold with its decomposition into `m` parts -/
  col : Pt n l → Option (Fin m)
  /-- the framing, set to zero outside of the manifold -/
  frame : Pt n l → Fin n → (ℕ → ℝ) × (Fin n → ℝ)
  frame_off : ∀ p, col p = none → frame p = 0
  /-- the cut points -/
  cut : ∀ i, Fin (k i + 1) → AffSimplex l → ℝ
  cut_mono : ∀ i s, Monotone fun j => cut i j s
  cut_smooth : ∀ i j, ∃ f : (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ ∀ s, cut i j s = f s.1
  /-- the manifold is proper over `ℝⁿ × simplex` -/
  proper : ∀ K : Set ((Fin n → ℝ) × AffSimplex l), IsCompact K →
    IsCompact {p : Pt n l | col p ≠ none ∧ p.2 ∈ K}
  smooth : ∃ N, ∀ p, col p ≠ none → SmoothAt col frame N p
  /-- over a cut point of the direction `i` the map to the coordinates `i, …, n - 1` is a submersion -/
  transverse : ∀ i j p, col p ≠ none → p.2.1 i = cut i j p.2.2 →
    ∀ y : Fin n → ℝ, ∃ c : Fin n → ℝ, ∀ b, i ≤ b → ∑ a, c a * (frame p a).2 b = y b

/-! ## Reindexing -/

lemma bind_of_none {m m' : ℕ} {o : Option (Fin m)} (h : o = none) (φ : Fin m → Option (Fin m')) :
    o.bind φ = none := by
  subst h
  rfl

lemma ne_none_of_bind {m m' : ℕ} {o : Option (Fin m)} {φ : Fin m → Option (Fin m')}
    (h : o.bind φ ≠ none) : o ≠ none :=
  fun h' => h (bind_of_none h' φ)

lemma bind_some_eq {m : ℕ} (o : Option (Fin m)) : o.bind some = o := by
  cases o <;> rfl

lemma bind_bind_eq {m m' m'' : ℕ} (o : Option (Fin m)) (φ : Fin m → Option (Fin m'))
    (φ' : Fin m' → Option (Fin m'')) : (o.bind φ).bind φ' = o.bind fun i => (φ i).bind φ' := by
  cases o <;> rfl

section Pull

variable {n m m' l l' : ℕ}

/-- The pulled back manifold: the parameter is changed by `θ` and the parts are relabelled by `φ`; parts
that go to the base point are left out. -/
def pullCol (φ : Fin m → Option (Fin m')) (θ : Fin (l' + 1) → Fin (l + 1))
    (col : Pt n l → Option (Fin m)) (p : Pt n l') : Option (Fin m') :=
  (col (movePt θ p)).bind φ

/-- The pulled back framing. -/
def pullFrame (φ : Fin m → Option (Fin m')) (θ : Fin (l' + 1) → Fin (l + 1))
    (col : Pt n l → Option (Fin m)) (frame : Pt n l → Fin n → (ℕ → ℝ) × (Fin n → ℝ))
    (p : Pt n l') : Fin n → (ℕ → ℝ) × (Fin n → ℝ) :=
  if pullCol φ θ col p = none then 0 else frame (movePt θ p)

lemma SmoothAt.pull {φ : Fin m → Option (Fin m')} {θ : Fin (l' + 1) → Fin (l + 1)}
    {col : Pt n l → Option (Fin m)} {frame : Pt n l → Fin n → (ℕ → ℝ) × (Fin n → ℝ)} {N : ℕ}
    {p : Pt n l'} (h : SmoothAt col frame N (movePt θ p)) (hp : pullCol φ θ col p ≠ none) :
    SmoothAt (pullCol φ θ col) (pullFrame φ θ col frame) N p := by
  have hframe : ∀ q, pullCol φ θ col q ≠ none →
      pullFrame φ θ col frame q = frame (movePt θ q) := fun q hq => if_neg hq
  refine ⟨fun r hr => ⟨(h.flat r hr).1, fun a => ?_⟩, ?_⟩
  · rw [hframe p hp]
    exact (h.flat r hr).2 a
  · obtain ⟨F, G, hF, hG, hev, hsurj, hli, hker⟩ := h.chart
    have hF' : ContDiffAt ℝ ∞ F (moveLoc θ (loc N p)) := hF
    have hG' : ContDiffAt ℝ ∞ G (moveLoc θ (loc N p)) := hG
    refine ⟨fun z => F (moveLoc θ z), fun z => G (moveLoc θ z),
      ContDiffAt.comp (loc N p) hF' (contDiff_moveLoc θ).contDiffAt,
      ContDiffAt.comp (loc N p) hG' (contDiff_moveLoc θ).contDiffAt, ?_, hsurj, hli, hker⟩
    refine (((continuous_movePt θ).tendsto p).eventually hev).mono fun q hq => ⟨⟨?_, ?_⟩, ?_⟩
    · intro hc
      exact hq.1.1 (ne_none_of_bind hc)
    · intro hz
      have e : col (movePt θ q) = col (movePt θ p) := (hq.2 (hq.1.2 hz)).1
      have e' : pullCol φ θ col q = pullCol φ θ col p := congrArg (fun o => Option.bind o φ) e
      rw [e']
      exact hp
    · intro hc
      have e := hq.2 (ne_none_of_bind hc)
      refine ⟨congrArg (fun o => Option.bind o φ) e.1, fun a => ?_⟩
      rw [hframe q hc]
      exact e.2 a

end Pull

namespace Cell

variable {n m m' m'' l l' l'' : ℕ} {k k' k'' : Fin n → ℕ}

/-- Each union of parts of a bordism is a closed subset of the ambient space. -/
lemma isClosed_part (c : Cell n m k l) (φ : Fin m → Option (Fin m')) :
    IsClosed {q : Pt n l | (c.col q).bind φ ≠ none} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  have hq' : (c.col q).bind φ = none := by
    by_contra h'
    exact hq h'
  by_cases h : c.col q = none
  · obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q.2
    have h1 : {p : Pt n l | c.col p ≠ none ∧ p.2 ∈ K}ᶜ ∈ 𝓝 q :=
      (c.proper K hK).isClosed.isOpen_compl.mem_nhds fun hh => hh.1 h
    have h2 : Prod.snd ⁻¹' K ∈ 𝓝 q := continuous_snd.continuousAt.preimage_mem_nhds hKq
    filter_upwards [h1, h2] with p hp1 hp2
    intro hp
    exact hp1 ⟨ne_none_of_bind hp, hp2⟩
  · obtain ⟨N, hN⟩ := c.smooth
    obtain ⟨F, G, -, -, hev, -⟩ := (hN q h).chart
    filter_upwards [hev] with p hp
    intro hpn
    have e : c.col p = c.col q := (hp.2 (ne_none_of_bind hpn)).1
    exact hpn ((congrArg (fun o => Option.bind o φ) e).trans hq')

/-- Reindexing of a bordism: `φ` relabels the parts, `g` chooses cut points, `θ` changes the parameter. -/
def pull (c : Cell n m k l) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (θ : Fin (l' + 1) → Fin (l + 1)) :
    Cell n m' k' l' where
  col := pullCol φ θ c.col
  frame := pullFrame φ θ c.col c.frame
  frame_off _ h := if_pos h
  cut i j s := c.cut i (g i j) (push θ s)
  cut_mono i s := (c.cut_mono i (push θ s)).comp (g i).monotone
  cut_smooth i j := by
    obtain ⟨f, hf, hfc⟩ := c.cut_smooth i (g i j)
    exact ⟨fun s => f (sumAlong θ s), hf.comp (contDiff_sumAlong θ), fun s => hfc (push θ s)⟩
  proper K hK := by
    have hK' : IsCompact ((fun z : (Fin n → ℝ) × AffSimplex l' => (z.1, push θ z.2)) '' K) :=
      hK.image (continuous_fst.prodMk ((continuous_push θ).comp continuous_snd))
    refine (((c.proper _ hK').image continuous_fst).prod hK).of_isClosed_subset ?_ ?_
    · exact ((c.isClosed_part φ).preimage (continuous_movePt θ)).inter
        (hK.isClosed.preimage continuous_snd)
    · rintro p ⟨hp, hpK⟩
      exact ⟨⟨movePt θ p, ⟨ne_none_of_bind hp, ⟨p.2, hpK, rfl⟩⟩, rfl⟩, hpK⟩
  smooth := by
    obtain ⟨N, hN⟩ := c.smooth
    exact ⟨N, fun p hp => (hN (movePt θ p) (ne_none_of_bind hp)).pull hp⟩
  transverse i j p hp hx y := by
    obtain ⟨a, ha⟩ := c.transverse i (g i j) (movePt θ p) (ne_none_of_bind hp) hx y
    have e : pullFrame φ θ c.col c.frame p = c.frame (movePt θ p) := if_neg hp
    refine ⟨a, fun b hb => ?_⟩
    rw [e]
    exact ha b hb

lemma pull_congr (c : Cell n m k l) {φ φ' : Fin m → Option (Fin m')}
    {g g' : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} {θ θ' : Fin (l' + 1) → Fin (l + 1)}
    (hφ : φ = φ') (hg : g = g') (hθ : θ = θ') : c.pull φ g θ = c.pull φ' g' θ' := by
  subst hφ hg hθ
  rfl

lemma pull_id (c : Cell n m k l) : c.pull some (fun _ => OrderHom.id) id = c := by
  have hcol : ∀ p, pullCol some id c.col p = c.col p := fun p =>
    (bind_some_eq _).trans (congrArg c.col (movePt_id p))
  refine Cell.ext (funext hcol) (funext fun p => ?_) (funext fun i => funext fun j => funext fun s => ?_)
  · change (if pullCol some id c.col p = none then 0 else c.frame (movePt id p)) = c.frame p
    by_cases h : c.col p = none
    · rw [if_pos ((hcol p).trans h), c.frame_off p h]
    · rw [if_neg fun e => h ((hcol p).symm.trans e), movePt_id]
  · exact congrArg (c.cut i j) (push_id s)

lemma pull_pull (c : Cell n m k l) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (θ : Fin (l' + 1) → Fin (l + 1))
    (φ' : Fin m' → Option (Fin m'')) (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1))
    (θ' : Fin (l'' + 1) → Fin (l' + 1)) :
    (c.pull φ g θ).pull φ' g' θ' =
      c.pull (fun i => (φ i).bind φ') (fun i => (g i).comp (g' i)) (θ ∘ θ') := by
  have hcol : ∀ p, pullCol φ' θ' (pullCol φ θ c.col) p =
      pullCol (fun i => (φ i).bind φ') (θ ∘ θ') c.col p := fun p =>
    (bind_bind_eq _ φ φ').trans
      (congrArg (fun q => (c.col q).bind fun i => (φ i).bind φ') (movePt_movePt θ θ' p))
  refine Cell.ext (funext hcol) (funext fun p => ?_) (funext fun i => funext fun j => funext fun s => ?_)
  · change (if pullCol φ' θ' (pullCol φ θ c.col) p = none then 0 else
        if pullCol φ θ c.col (movePt θ' p) = none then 0 else c.frame (movePt θ (movePt θ' p))) =
      if pullCol (fun i => (φ i).bind φ') (θ ∘ θ') c.col p = none then 0 else
        c.frame (movePt (θ ∘ θ') p)
    by_cases h : pullCol φ' θ' (pullCol φ θ c.col) p = none
    · rw [if_pos h, if_pos ((hcol p).symm.trans h)]
    · rw [if_neg h, if_neg (ne_none_of_bind h), if_neg fun e => h ((hcol p).trans e), movePt_movePt]
  · exact congrArg (c.cut i (g i (g' i j))) (push_push θ θ' s)

end Cell

/-! ## The presheaf of bordisms -/

/-- The space of framed bordisms over a multi-index. -/
def bordSpace (n : ℕ) (I : Idx n) : SSet.{0} where
  obj L := Cell n I.1.card (fun i => (I.2 i).unop.len) L.unop.len
  map θ := ↾fun c => c.pull some (fun _ => OrderHom.id) θ.unop.toOrderHom
  map_id _ := ConcreteCategory.hom_ext _ _ fun c => c.pull_id
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun c =>
    (c.pull_pull some (fun _ => OrderHom.id) θ.unop.toOrderHom some (fun _ => OrderHom.id)
      θ'.unop.toOrderHom).symm

/-- The simplicial presheaf of framed `n`-dimensional bordisms on `Γ × Δⁿ`. -/
def Bord (n : ℕ) : Idx n ⥤ SSet.{0} where
  obj I := bordSpace n I
  map f :=
    { app := fun _ => ↾fun c => c.pull f.1 (fun i => (f.2 i).unop.toOrderHom) id
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun c =>
        (c.pull_pull some (fun _ => OrderHom.id) θ.unop.toOrderHom f.1
            (fun i => (f.2 i).unop.toOrderHom) id).trans
          ((c.pull_congr (funext fun i => (bind_some_eq (f.1 i)).symm) rfl rfl).trans
            (c.pull_pull f.1 (fun i => (f.2 i).unop.toOrderHom) id some (fun _ => OrderHom.id)
              θ.unop.toOrderHom).symm) }
  map_id _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun c => c.pull_id
  map_comp f f' := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun c =>
    (c.pull_pull f.1 (fun i => (f.2 i).unop.toOrderHom) id f'.1
      (fun i => (f'.2 i).unop.toOrderHom) id).symm

/-! ## The point -/

section Point

variable (n l : ℕ)

open Classical in
/-- The manifold `{0} × ℝⁿ × simplex`, in one part. -/
def pointCol (p : Pt n l) : Option (Fin 1) :=
  if p.1 = 0 then some 0 else none

open Classical in
/-- The coordinate framing of `{0} × ℝⁿ × simplex`. -/
def pointFrame (p : Pt n l) : Fin n → (ℕ → ℝ) × (Fin n → ℝ) :=
  if p.1 = 0 then fun a => (0, Pi.single a 1) else 0

variable {n l}

lemma pointCol_eq {p : Pt n l} (h : p.1 = 0) : pointCol n l p = some 0 := if_pos h

lemma pointFrame_eq {p : Pt n l} (h : p.1 = 0) :
    pointFrame n l p = fun a => (0, Pi.single a 1) := if_pos h

lemma pointCol_ne_none_iff (p : Pt n l) : pointCol n l p ≠ none ↔ p.1 = 0 := by
  constructor
  · intro h
    by_contra h'
    exact h (if_neg h')
  · intro h
    rw [pointCol_eq h]
    exact Option.some_ne_none _

lemma pointFrame_off (p : Pt n l) (h : pointCol n l p = none) : pointFrame n l p = 0 :=
  if_neg fun h' => (pointCol_ne_none_iff p).2 h' h

/-- The standard framed point: the manifold `{0} × ℝⁿ × simplex` with the coordinate framing, all cut
points at zero. It is defined over every multi-index with one part. -/
def pointCell (n : ℕ) (k : Fin n → ℕ) (l : ℕ) : Cell n 1 k l where
  col := pointCol n l
  frame := pointFrame n l
  frame_off := pointFrame_off
  cut _ _ _ := 0
  cut_mono _ _ := monotone_const
  cut_smooth _ _ := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
  proper K hK := by
    have e : {p : Pt n l | pointCol n l p ≠ none ∧ p.2 ∈ K} = ({0} : Set (ℕ → ℝ)) ×ˢ K :=
      Set.ext fun p => and_congr (pointCol_ne_none_iff p) Iff.rfl
    rw [e]
    exact isCompact_singleton.prod hK
  smooth := by
    refine ⟨0, fun p hp => ?_⟩
    have hp0 : p.1 = 0 := (pointCol_ne_none_iff p).1 hp
    refine ⟨fun r _ => ⟨congrFun hp0 r, fun a => ?_⟩, ?_⟩
    · rw [pointFrame_eq hp0]
      rfl
    · refine ⟨fun _ => 0, fun _ a => (0, Pi.single a 1), contDiffAt_const, contDiffAt_const,
        Filter.Eventually.of_forall fun q => ⟨⟨fun hq => ⟨fun r _ => ?_, rfl⟩, fun hq => ?_⟩,
          fun hq => ⟨?_, fun a => ?_⟩⟩, fun y => ⟨0, Subsingleton.elim _ _⟩, ?_,
        fun a => Subsingleton.elim _ _⟩
      · exact congrFun ((pointCol_ne_none_iff q).1 hq) r
      · exact (pointCol_ne_none_iff q).2 (funext fun r => hq.1 r (Nat.zero_le r))
      · rw [pointCol_eq ((pointCol_ne_none_iff q).1 hq), pointCol_eq hp0]
      · rw [pointFrame_eq ((pointCol_ne_none_iff q).1 hq)]
        exact Prod.ext (Subsingleton.elim _ _) rfl
      · refine LinearIndependent.of_comp (LinearMap.snd ℝ (Fin 0 → ℝ) (Fin n → ℝ)) ?_
        exact Pi.linearIndependent_single_one (Fin n) ℝ
  transverse _ _ p hp _ y := by
    refine ⟨y, fun b _ => ?_⟩
    rw [pointFrame_eq ((pointCol_ne_none_iff p).1 hp)]
    simp [Pi.single_apply]

/-- Check of the reindexing: every restriction of the point is the point. -/
theorem pull_pointCell {k k' : Fin n → ℕ} {l' : ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (θ : Fin (l' + 1) → Fin (l + 1)) :
    (pointCell n k l).pull some g θ = pointCell n k' l' :=
  Cell.ext (funext fun _ => bind_some_eq _)
    (funext fun p => by
      change (if (pointCol n l (movePt θ p)).bind some = none then 0 else pointFrame n l (movePt θ p)) =
        pointFrame n l' p
      by_cases h : p.1 = 0
      · have h' : (movePt θ p).1 = 0 := h
        rw [if_neg, pointFrame_eq h, pointFrame_eq h']
        rw [bind_some_eq, pointCol_eq h']
        exact Option.some_ne_none _
      · have h1 : pointCol n l (movePt θ p) = none := if_neg h
        have h2 : pointCol n l' p = none := if_neg h
        rw [if_pos ((bind_some_eq _).trans h1), pointFrame_off p h2]) rfl

end Point

end GroupApproximation.Cobordism
