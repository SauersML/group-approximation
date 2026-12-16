import Mathlib

/-!
# Near actions and their growth: definitions and the question

A *near permutation* of a set `X` is a bijection between two cofinite subsets of `X`; two of them
are identified if they coincide on a cofinite subset. The near permutations form a group. A *near
action* of a group `Γ` on `X` is a homomorphism from `Γ` to this group. So each relation of `Γ` may
fail at finitely many points of `X`.

All definitions follow Y. Cornulier, *Near actions*, arXiv:1901.05065v1:

* `NearPerm X`, the near symmetric group `𝔖*(X)` (1.C), and `NearAction Γ X` (1.D, 4.A.1);
* `IsNearSchreierGraph`, near Schreier graphs (1.I, 4.E), and `IsFiniteType` (1.11, 4.E.1);
* `IsKeyFobCompletion`, a connected graph made by adding finitely many edges (4.E);
* `AsympLE`, the relation `f ≼ g`, and `IsGrowthFunction`, the growth of a near action (8.B).

**Question 8.B.1** (p. 105). "Consider a finitely generated group Γ and a near G-set X of finite
type. Is the growth of the near G-set X asymptotically bounded above by the growth of Γ?" (Here `G`
and `Γ` are printed for the same group.) This is `Question8B1`.

**Proposition 8.B.2** (p. 105) contains the sentence: "If Γ has growth ≼ exp(n^α) for some
0 < α ≤ 1, so does every near Schreier graph of Γ." This is `Sentence8B2`.

Both are statements about all finitely generated groups. The other files treat them for one group,
Grigorchuk's group `grigorchukGroup`, which is defined at the end of this file.
-/

open Filter

namespace NearGrowth

/-! ## Near permutations -/

/-- A bijection from a cofinite subset of `X` onto a cofinite subset of `X`. -/
structure CofiniteBijection (X : Type*) extends PartialEquiv X X where
  /-- The domain has a finite complement. -/
  finite_source_compl : sourceᶜ.Finite
  /-- The image has a finite complement. -/
  finite_target_compl : targetᶜ.Finite

namespace CofiniteBijection

variable {X : Type*}

instance : CoeFun (CofiniteBijection X) (fun _ ↦ X → X) := ⟨fun f ↦ f.toPartialEquiv⟩

theorem eventually_mem_source (f : CofiniteBijection X) : ∀ᶠ x in cofinite, x ∈ f.source :=
  eventually_cofinite.2 f.finite_source_compl

/-- The preimage of a cofinite set is cofinite. -/
theorem tendsto (f : CofiniteBijection X) : Tendsto f cofinite cofinite := by
  intro A hA
  rw [mem_cofinite] at hA
  rw [mem_map, mem_cofinite]
  refine ((hA.image f.toPartialEquiv.symm).union f.finite_source_compl).subset fun x hx ↦ ?_
  by_cases h : x ∈ f.source
  · exact Or.inl ⟨f x, hx, f.toPartialEquiv.left_inv h⟩
  · exact Or.inr h

/-- The two bijections coincide on a cofinite subset: for all but finitely many `x`, both are
defined at `x` and have the same value. -/
def Near (f g : CofiniteBijection X) : Prop :=
  ∀ᶠ x in cofinite, x ∈ f.source ∧ x ∈ g.source ∧ f x = g x

/-- To coincide on a cofinite subset is an equivalence relation. -/
instance setoid (X : Type*) : Setoid (CofiniteBijection X) where
  r := Near
  iseqv :=
    { refl := fun f ↦ f.eventually_mem_source.mono fun _ h ↦ ⟨h, h, rfl⟩
      symm := fun h ↦ Eventually.mono h fun _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩
      trans := fun h h' ↦ (Eventually.and h h').mono fun _ h ↦
        ⟨h.1.1, h.2.2.1, h.1.2.2.trans h.2.2.2⟩ }

/-- The identity. -/
def one (X : Type*) : CofiniteBijection X where
  toPartialEquiv := PartialEquiv.refl X
  finite_source_compl := by simp
  finite_target_compl := by simp

/-- The inverse bijection. -/
def symm (f : CofiniteBijection X) : CofiniteBijection X where
  toPartialEquiv := f.toPartialEquiv.symm
  finite_source_compl := f.finite_target_compl
  finite_target_compl := f.finite_source_compl

/-- The composition `f ∘ g`, defined where `g x` is defined and lies in the domain of `f`. -/
def comp (f g : CofiniteBijection X) : CofiniteBijection X where
  toPartialEquiv := g.toPartialEquiv.trans f.toPartialEquiv
  finite_source_compl := by
    rw [PartialEquiv.trans_source]
    exact eventually_cofinite.1
      (g.eventually_mem_source.and (g.tendsto.eventually f.eventually_mem_source))
  finite_target_compl := by
    rw [PartialEquiv.trans_target]
    exact eventually_cofinite.1 (f.symm.eventually_mem_source.and
      (f.symm.tendsto.eventually g.symm.eventually_mem_source))

theorem mem_comp_source {f g : CofiniteBijection X} {x : X} :
    x ∈ (comp f g).source ↔ x ∈ g.source ∧ g x ∈ f.source := by
  change x ∈ (g.toPartialEquiv.trans f.toPartialEquiv).source ↔ _
  rw [PartialEquiv.trans_source]
  exact Iff.rfl

theorem comp_apply (f g : CofiniteBijection X) (x : X) : comp f g x = f (g x) := rfl

theorem Near.comp {f f' g g' : CofiniteBijection X} (hf : Near f f') (hg : Near g g') :
    Near (CofiniteBijection.comp f g) (CofiniteBijection.comp f' g') := by
  filter_upwards [hg, g.tendsto.eventually hf] with x h h'
  refine ⟨mem_comp_source.2 ⟨h.1, h'.1⟩, mem_comp_source.2 ⟨h.2.1, h.2.2 ▸ h'.2.1⟩, ?_⟩
  rw [comp_apply, comp_apply, ← h.2.2]
  exact h'.2.2

theorem Near.symm_symm {f g : CofiniteBijection X} (h : Near f g) : Near f.symm g.symm := by
  filter_upwards [f.symm.eventually_mem_source, f.symm.tendsto.eventually h] with y hy h'
  have e : f (f.symm y) = y := f.toPartialEquiv.right_inv hy
  have e' : g (f.symm y) = y := h'.2.2.symm.trans e
  have hy' : g (f.symm y) ∈ g.target := g.toPartialEquiv.map_source h'.2.1
  rw [e'] at hy'
  exact ⟨hy, hy', (g.toPartialEquiv.left_inv h'.2.1).symm.trans
    (congrArg g.toPartialEquiv.symm e')⟩

theorem near_comp_assoc (f g h : CofiniteBijection X) :
    Near (comp (comp f g) h) (comp f (comp g h)) := by
  filter_upwards [(comp (comp f g) h).eventually_mem_source,
    (comp f (comp g h)).eventually_mem_source] with x hx hx'
  exact ⟨hx, hx', rfl⟩

theorem near_one_comp (f : CofiniteBijection X) : Near (comp (one X) f) f := by
  filter_upwards [(comp (one X) f).eventually_mem_source, f.eventually_mem_source] with x hx hx'
  exact ⟨hx, hx', rfl⟩

theorem near_symm_comp (f : CofiniteBijection X) : Near (comp f.symm f) (one X) := by
  filter_upwards [(comp f.symm f).eventually_mem_source, (one X).eventually_mem_source,
    f.eventually_mem_source] with x hx hx' hx''
  exact ⟨hx, hx', f.toPartialEquiv.left_inv hx''⟩

/-- A permutation of `X`, as a bijection between cofinite subsets. -/
def ofPerm (σ : Equiv.Perm X) : CofiniteBijection X where
  toPartialEquiv := σ.toPartialEquiv
  finite_source_compl := by simp
  finite_target_compl := by simp

end CofiniteBijection

/-- The near symmetric group `𝔖*(X)`: bijections between cofinite subsets of `X`, where two of them
are identified if they coincide on a cofinite subset. -/
def NearPerm (X : Type*) : Type _ := Quotient (CofiniteBijection.setoid X)

namespace NearPerm

variable {X : Type*}

/-- The near permutation represented by `f`. -/
def mk (f : CofiniteBijection X) : NearPerm X := Quotient.mk _ f

theorem mk_eq_mk {f g : CofiniteBijection X} : mk f = mk g ↔ f.Near g := Quotient.eq

theorem exists_mk (p : NearPerm X) : ∃ f, mk f = p := Quotient.exists_rep p

instance : One (NearPerm X) := ⟨mk (.one X)⟩

instance : Mul (NearPerm X) :=
  ⟨Quotient.map₂ CofiniteBijection.comp fun _ _ hf _ _ hg ↦ CofiniteBijection.Near.comp hf hg⟩

instance : Inv (NearPerm X) :=
  ⟨Quotient.map CofiniteBijection.symm fun _ _ h ↦ CofiniteBijection.Near.symm_symm h⟩

theorem one_def : (1 : NearPerm X) = mk (.one X) := rfl

theorem mk_mul (f g : CofiniteBijection X) : mk f * mk g = mk (f.comp g) := rfl

theorem mk_inv (f : CofiniteBijection X) : (mk f)⁻¹ = mk f.symm := rfl

/-- Near permutations form a group under composition. -/
instance : Group (NearPerm X) := by
  refine Group.ofLeftAxioms ?_ ?_ ?_
  · intro p q r
    obtain ⟨f, rfl⟩ := exists_mk p
    obtain ⟨g, rfl⟩ := exists_mk q
    obtain ⟨h, rfl⟩ := exists_mk r
    rw [mk_mul, mk_mul, mk_mul, mk_mul, mk_eq_mk]
    exact CofiniteBijection.near_comp_assoc f g h
  · intro p
    obtain ⟨f, rfl⟩ := exists_mk p
    rw [one_def, mk_mul, mk_eq_mk]
    exact CofiniteBijection.near_one_comp f
  · intro p
    obtain ⟨f, rfl⟩ := exists_mk p
    rw [one_def, mk_inv, mk_mul, mk_eq_mk]
    exact CofiniteBijection.near_symm_comp f

end NearPerm

/-! ## Near actions, near Schreier graphs, finite type -/

/-- A near action of the group `Γ` on the set `X` is a homomorphism from `Γ` to the group of near
permutations of `X`. -/
abbrev NearAction (Γ X : Type*) [Group Γ] := Γ →* NearPerm X

/-- The graph with vertex set `X` in which two different points are joined if one of them is mapped
to the other one by a partial bijection `u s` with `s ∈ S`. -/
def schreierGraph {Γ X : Type*} (S : Set Γ) (u : Γ → CofiniteBijection X) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y ↦ ∃ s ∈ S, x ∈ (u s).source ∧ u s x = y

/-- `G` is a near Schreier graph of the near action `α`: for some finite generating set `S` of `Γ`
and some choice of partial bijections `u s` that represent the near permutations `α s`, `s ∈ S`, it
is the graph `schreierGraph S u`. (Section 1.I of the paper chooses partial bijections, as here.
Section 4.E allows slightly more general representatives; this changes only finitely many edges.) -/
def IsNearSchreierGraph {Γ X : Type*} [Group Γ] (α : NearAction Γ X) (G : SimpleGraph X) : Prop :=
  ∃ S : Set Γ, S.Finite ∧ Subgroup.closure S = ⊤ ∧
    ∃ u : Γ → CofiniteBijection X, (∀ s ∈ S, NearPerm.mk (u s) = α s) ∧ G = schreierGraph S u

/-- A near action of a finitely generated group is of finite type if some near Schreier graph has
finitely many connected components. (Then each of them has: `IsFiniteType.finite_component`.) -/
def IsFiniteType {Γ X : Type*} [Group Γ] (α : NearAction Γ X) : Prop :=
  ∃ G, IsNearSchreierGraph α G ∧ Finite G.ConnectedComponent

/-- `H` is a key fob completion of `G`: a connected graph made from `G` by adding finitely many
edges. -/
def IsKeyFobCompletion {X : Type*} (G H : SimpleGraph X) : Prop :=
  G ≤ H ∧ (H.edgeSet \ G.edgeSet).Finite ∧ H.Connected

/-! ## Growth -/

/-- `f ≼ g`: there is a constant `C ≥ 1` with `f n ≤ C g(C n) + C` for all `n`. As the functions are
defined on the natural numbers, `C` is a natural number. -/
def AsympLE (f g : ℕ → ℝ) : Prop := ∃ C : ℕ, 1 ≤ C ∧ ∀ n, f n ≤ C * g (C * n) + C

/-- The growth function of a connected graph with a base vertex `x₀`: the number of vertices at
distance at most `n` from `x₀`. -/
noncomputable def graphGrowth {X : Type*} (H : SimpleGraph X) (x₀ : X) (n : ℕ) : ℝ :=
  ({x | H.dist x₀ x ≤ n} : Set X).ncard

/-- `f` is a growth function of the near action `α`: the growth function of a key fob completion of
a near Schreier graph, with some base vertex. The growth of the near action is the class of `f`; it
does not depend on the choices (`IsGrowthFunction.asympLE`). -/
def IsGrowthFunction {Γ X : Type*} [Group Γ] (α : NearAction Γ X) (f : ℕ → ℝ) : Prop :=
  ∃ G H, IsNearSchreierGraph α G ∧ IsKeyFobCompletion G H ∧ ∃ x₀, f = graphGrowth H x₀

/-- The ball of radius `n` in the group `Γ`: the products of at most `n` elements of `S` and
inverses of elements of `S`. -/
def wordBall {Γ : Type*} [Group Γ] (S : Set Γ) (n : ℕ) : Set Γ :=
  {g | ∃ w : List Γ, w.length ≤ n ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = g}

/-- `g` is a growth function of the group `Γ`: the number of elements of the ball of radius `n`, for
some finite generating set. -/
def IsGroupGrowthFunction (Γ : Type*) [Group Γ] (g : ℕ → ℝ) : Prop :=
  ∃ S : Set Γ, S.Finite ∧ Subgroup.closure S = ⊤ ∧ g = fun n ↦ ((wordBall S n).ncard : ℝ)

/-- For the group `Γ`: the growth of each near action of finite type is asymptotically bounded above
by the growth of `Γ`. -/
def NearActionsGrowAtMostLikeGroup (Γ : Type) [Group Γ] : Prop :=
  ∀ (X : Type) (α : NearAction Γ X), IsFiniteType α →
    ∀ f g, IsGrowthFunction α f → IsGroupGrowthFunction Γ g → AsympLE f g

/-- Question 8.B.1 of the paper, with the answer "yes". -/
def Question8B1 : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ], NearActionsGrowAtMostLikeGroup Γ

/-- The second sentence of Proposition 8.B.2 of the paper. -/
def Sentence8B2 : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ] (β : ℝ), 0 < β → β ≤ 1 →
    (∀ g, IsGroupGrowthFunction Γ g → AsympLE g fun n ↦ Real.exp ((n : ℝ) ^ β)) →
    ∀ (X : Type) (α : NearAction Γ X), IsFiniteType α →
      ∀ f, IsGrowthFunction α f → AsympLE f fun n ↦ Real.exp ((n : ℝ) ^ β)

/-! ## Grigorchuk's group -/

/-- The names of the four generators. -/
inductive Letter
  | a | b | c | d
  deriving DecidableEq, Fintype

namespace Letter

/-- The four generators as maps of the set of infinite sequences of `0` (`false`) and `1` (`true`):

`a (0 w) = 1 w`, `a (1 w) = 0 w`, `b (0 w) = 0 a(w)`, `b (1 w) = 1 c(w)`,
`c (0 w) = 0 a(w)`, `c (1 w) = 1 d(w)`, `d (0 w) = 0 w`, `d (1 w) = 1 b(w)`. -/
def act : Letter → (ℕ → Bool) → ℕ → Bool
  | a, x, 0 => !x 0
  | a, x, n + 1 => x (n + 1)
  | b, x, 0 => x 0
  | b, x, n + 1 => bif x 0 then act c (fun i ↦ x (i + 1)) n else act a (fun i ↦ x (i + 1)) n
  | c, x, 0 => x 0
  | c, x, n + 1 => bif x 0 then act d (fun i ↦ x (i + 1)) n else act a (fun i ↦ x (i + 1)) n
  | d, x, 0 => x 0
  | d, x, n + 1 => bif x 0 then act b (fun i ↦ x (i + 1)) n else x (n + 1)

/-- Each generator is its own inverse. -/
theorem act_act (l : Letter) : Function.Involutive (act l) := by
  have key : ∀ (n : ℕ) (l : Letter) (x : ℕ → Bool), act l (act l x) n = x n := by
    intro n
    induction n with
    | zero => intro l x; cases l <;> simp [act]
    | succ n ih =>
      intro l x
      cases l
      · simp [act]
      all_goals
        cases h : x 0
        · simp [act, h, ih]
        · simp [act, h, ih]
  exact fun x ↦ funext fun n ↦ key n l x

/-- The generators as permutations of the set of infinite sequences. -/
def perm (l : Letter) : Equiv.Perm (ℕ → Bool) := (act_act l).toPerm

end Letter

/-- Grigorchuk's group: the group of permutations of the set of infinite sequences of `0` and `1`
that is generated by `a`, `b`, `c`, `d`. -/
def grigorchukGroup : Subgroup (Equiv.Perm (ℕ → Bool)) :=
  Subgroup.closure (Set.range Letter.perm)

end NearGrowth
