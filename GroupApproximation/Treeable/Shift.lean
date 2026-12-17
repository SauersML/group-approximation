import GroupApproximation.Treeable.Blocks
import GroupApproximation.Treeable.GoesUp
import GroupApproximation.Treeable.GoodAction
import GroupApproximation.Treeable.Relative

/-!
# The Bernoulli shift of `Γ` is not treeable

Let `Γ = Gam N M` with `101 N < M`, and suppose that the bound `BlockBound N` for the free group `A` holds.
Then

* every graph that generates the orbits of the Bernoulli shift of `Γ` has cost at least `3`
  (`three_le_wordCost`), because by `relative_cost` it gives a graph for `A` relative to `J` that costs at
  least `1` less than it;
* the Bernoulli shift of `Γ` is not treeable (`not_isTreeable_shift`): a treeing of it would lift to the
  good action, which maps onto the shift. Treeings have minimal cost, so it would cost less than `3`.

With the good action this gives a treeable group whose Bernoulli shift is not treeable
(`treeableNotStronglyTreeable_of`). That treeings have minimal cost is a theorem of D. Gaboriau, *Coût des
relations d'équivalence et des groupes*, Invent. Math. 139 (2000). The method of the
lower bound for the Bernoulli shift is that of OpenAI, *A group without fixed price* (2026).
-/

set_option autoImplicit false

namespace GroupApproximation.Treeable

open MeasureTheory Monoid TuckerDrob
open scoped ENNReal

/-! ### Graphs along maps of actions and of groups -/

section Maps

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y] {π : X → Y}

theorem allowed_along (hπ : ∀ (g : G) x, π (g • x) = g • π x) (T : Y → G → Prop)
    (w : List (G × Bool)) (x : X) :
    Allowed (fun x g => T (π x) g) w x ↔ Allowed T w (π x) := by
  induction w with
  | nil => exact Iff.rfl
  | cons a w ih =>
    refine and_congr ih ?_
    obtain ⟨g, b⟩ := a
    cases b with
    | true =>
      change T (π (wordVal w • x)) g ↔ T (wordVal w • π x) g
      rw [hπ]
    | false =>
      change T (π (g⁻¹ • wordVal w • x)) g ↔ T (g⁻¹ • wordVal w • π x) g
      rw [hπ, hπ]

/-- The paths of a lifted graph are the paths of the graph. -/
theorem path_along (hπ : ∀ (g : G) x, π (g • x) = g • π x) (T : Y → G → Prop) {x : X}
    {φ : FreeGroup G} : Path (fun x g => T (π x) g) x φ ↔ Path T (π x) φ :=
  exists_congr fun w => and_congr (allowed_along hπ T w x) Iff.rfl

theorem gen_along (hπ : ∀ (g : G) x, π (g • x) = g • π x) (T : Y → G → Prop) {x : X} {g : G} :
    Gen (fun x g => T (π x) g) x g ↔ Gen T (π x) g :=
  exists_congr fun _ => and_congr (path_along hπ T) Iff.rfl

/-- A graph with labels in a subgroup generates only steps of this subgroup. -/
theorem gen_of_range {A Γ Z : Type*} [Group A] [Group Γ] [MulAction A Z] [MulAction Γ Z] {i : A →* Γ}
    (hi : Function.Injective i) (hact : ∀ (a : A) (z : Z), a • z = i a • z) {E : Z → Γ → Prop}
    (hE : ∀ z g, E z g → g ∈ i.range) {z : Z} {a : A} (h : Gen E z (i a)) :
    Gen (fun z a => E z (i a)) z a := by
  have hP : IsSubrel fun (z : Z) (g : Γ) => ∃ b : A, i b = g ∧ Gen (fun z a => E z (i a)) z b :=
    { one := fun z => ⟨1, map_one i, (isSubrel_gen _).one z⟩
      mul := by
        rintro z g h ⟨b, rfl, hb⟩ ⟨c, rfl, hc⟩
        have hc' : Gen (fun z a => E z (i a)) (b • z) c := by
          rw [hact b z]
          exact hc
        exact ⟨c * b, map_mul i c b, (isSubrel_gen _).mul hb hc'⟩
      inv := by
        rintro z h ⟨b, rfl, hb⟩
        have hb' := (isSubrel_gen _).inv hb
        rw [hact b z] at hb'
        exact ⟨b⁻¹, map_inv i b, hb'⟩ }
  obtain ⟨b, hb, hb'⟩ := Gen.le hP (fun z g hg => by
    obtain ⟨b, rfl⟩ := hE z g hg
    exact ⟨b, rfl, Gen.edge hg⟩) h
  rwa [hi hb] at hb'

end Maps

/-! ### The Bernoulli shift as an action -/

/-- The Bernoulli space `[0,1] ^ Γ`. -/
noncomputable abbrev shiftMeasure (Γ : Type) : Measure (Γ → unitInterval) :=
  Measure.infinitePi fun _ : Γ => (volume : Measure unitInterval)

/-- The Bernoulli shift as an action in the sense of Mathlib. -/
@[reducible]
noncomputable def shiftAct (Γ : Type) [Group Γ] : MulAction Γ (Γ → unitInterval) :=
  mulActionOf (bernoulliShift Γ)

attribute [local instance] shiftAct

theorem invariant_shift (Γ : Type) [Group Γ] : Invariant Γ (shiftMeasure Γ) :=
  (bernoulliShift Γ).measurePreserving

/-! ### The generators of `Γ`, and the subgroup `J` -/

/-- The generators of `A` and the elements of `C`, each with its factor. -/
def namesGam (N M : ℕ) : Gens N ⊕ Cyc M → Bool × Gam N M :=
  Sum.elim (fun s => (true, inA N M (FreeGroup.of s))) fun c => (false, inC N M c)

theorem namesGam_mem (N M : ℕ) (n : Gens N ⊕ Cyc M) :
    (namesGam N M n).2 ∈ (PushoutI.of (φ := glue N M) (namesGam N M n).1).range := by
  rcases n with s | c
  · exact ⟨(FreeGroup.of s : FA N), rfl⟩
  · exact ⟨((1, c) : subJ N × Cyc M), rfl⟩

theorem closure_namesGam (N M : ℕ) :
    Subgroup.closure (Set.range fun n => (namesGam N M n).2) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have hA : ∀ a : FA N, inA N M a ∈ Subgroup.closure (Set.range fun n => (namesGam N M n).2) := by
    intro a
    induction a using FreeGroup.induction_on with
    | C1 =>
      rw [map_one]
      exact one_mem _
    | of s => exact Subgroup.subset_closure ⟨Sum.inl s, rfl⟩
    | inv_of s ih =>
      rw [map_inv]
      exact inv_mem ih
    | mul x y hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  exact gam_induction (p := fun g => g ∈ Subgroup.closure (Set.range fun n => (namesGam N M n).2)) hA
    (fun c => Subgroup.subset_closure ⟨Sum.inr c, rfl⟩) (fun _ _ hx hy => mul_mem hx hy) g

/-- The subgroup `J` is infinite. -/
theorem infinite_subJ {N : ℕ} (hN : 0 < N) : Infinite (subJ N) := by
  obtain ⟨b, hb⟩ : ∃ b : subJ N, b = ⟨elB ⟨0, hN⟩ 0, elB_mem ⟨0, hN⟩ 0⟩ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : FA N →* Multiplicative ℤ, f b.1 = Multiplicative.ofAdd 1 := by
    refine ⟨FreeGroup.lift fun _ => Multiplicative.ofAdd 1, ?_⟩
    rw [hb]
    exact FreeGroup.lift_apply_of
  have h1 : ∀ n : ℕ, f (b ^ n).1 = Multiplicative.ofAdd (n : ℤ) := by
    intro n
    rw [Subgroup.coe_pow, map_pow, hf, ← ofAdd_nsmul, nsmul_one]
  refine Infinite.of_injective (fun n : ℕ => b ^ n) fun m n hmn => ?_
  have h2 : f (b ^ m).1 = f (b ^ n).1 := congrArg (fun x : subJ N => f x.1) hmn
  rw [h1, h1] at h2
  exact Nat.cast_injective (Multiplicative.ofAdd.injective h2)

/-! ### The cost of the Bernoulli shift -/

section Bound

variable {N M : ℕ} [NeZero M]

/-- **Graphs of the Bernoulli shift cost at least `3`.** -/
theorem three_le_wordCost (hN : 0 < N) (hb : BlockBound N)
    {E : (Gam N M → unitInterval) → Gam N M → Prop} (hE : ∀ g, Meas fun x => E x g)
    (hEg : ∀ᵐ x ∂shiftMeasure (Gam N M), ∀ g, Gen E x g) :
    3 ≤ wordCost (shiftMeasure (Gam N M)) E := by
  have hμ := invariant_shift (Gam N M)
  have hr := measurableEmbedding_embeddingReal (Gam N M → unitInterval)
  have hinf := infinite_subJ hN
  obtain ⟨F, hFm, hFr, hFg, hFc⟩ := relative_cost (φ := glue N M) hμ hr.measurable hr.injective
    (isFree_bernoulliShift (Gam N M)) (glue_injective N M) (namesGam N M) (namesGam_mem N M)
    (closure_namesGam N M) hE hEg (ε := 1) one_pos
  letI : MulAction (FA N) (Gam N M → unitInterval) := actA N M (Gam N M → unitInterval)
  have hbase : ∀ j : subJ N, inA N M j.1 = PushoutI.base (glue N M) j := fun j =>
    PushoutI.of_apply_eq_base (glue N M) true j
  -- the graph `F` as a graph of `A`
  have h1 : 3 ≤ wordCost (shiftMeasure (Gam N M)) fun x (a : FA N) => F x (inA N M a) := by
    refine hb (Gam N M) (inA N M) inA_injective unitInterval volume (fun _ _ _ => rfl)
      (fun a => hμ (inA N M a)) (fun x (a : FA N) => F x (inA N M a)) (fun a => hFm _) ?_
    filter_upwards [hFg] with x hx k
    have h2 := hx (inA N M (elA k)) ⟨(elA k : FA N), rfl⟩
    refine (gen_of_range (inA_injective (N := N) (M := M)) (fun _ _ => rfl) ?_ h2).mono ?_
    · rintro y g (⟨j, rfl⟩ | h)
      · exact ⟨j.1, hbase j⟩
      · exact hFr y g h
    · rintro y a (⟨j, hj⟩ | h)
      · have h3 : j.1 = a := inA_injective ((hbase j).trans hj)
        refine Or.inl ?_
        change a ∈ subJ N
        rw [← h3]
        exact j.2
      · exact Or.inr h
  have h2 : wordCost (shiftMeasure (Gam N M)) (fun x (a : FA N) => F x (inA N M a)) ≤
      wordCost (shiftMeasure (Gam N M)) F :=
    ENNReal.tsum_comp_le_tsum_of_injective inA_injective fun g => shiftMeasure (Gam N M) {x | F x g}
  have h3 : wordCost (shiftMeasure (Gam N M)) F ≤ wordCost (shiftMeasure (Gam N M)) E := by
    rw [measure_univ] at hFc
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hFc
  exact h1.trans (h2.trans h3)

/-- **The cost of the Bernoulli shift is at least `3`.** -/
theorem three_le_cost_shift (hN : 0 < N) (hb : BlockBound N) :
    3 ≤ cost (bernoulliShift (Gam N M)) := by
  have hμ := invariant_shift (Gam N M)
  have hr := measurableEmbedding_embeddingReal (Gam N M → unitInterval)
  rw [cost]
  refine le_iInf₂ fun K hK => ?_
  have h1 := graphCost_eq_wordCost_orient hμ hr.measurable hr.injective
    (isFree_bernoulliShift (Gam N M)) hK.measurableSet_adj hK.reachable_iff
  rw [h1]
  exact three_le_wordCost hN hb
    (fun g => meas_orient hμ.measurable hr.measurable hK.measurableSet_adj g)
    (gen_orient hμ hr.injective (isFree_bernoulliShift (Gam N M)) hK.reachable_iff)

/-- **The Bernoulli shift is not treeable.** -/
theorem not_isTreeable_shift (hN : 0 < N) (hb : BlockBound N) (hM : 101 * N < M) :
    ¬ IsTreeable (bernoulliShift (Gam N M)) := by
  rintro ⟨K, hK⟩
  have hμ := invariant_shift (Gam N M)
  have hr := measurableEmbedding_embeddingReal (Gam N M → unitInterval)
  have hrW := measurableEmbedding_embeddingReal (Wsp N M)
  obtain ⟨T, hT, -⟩ := exists_wordTreeing_of_treeing hμ hr.measurable hr.injective
    (isFree_bernoulliShift (Gam N M)) hK.measurableSet_adj hK.reachable_iff hK.no_cycle
  obtain ⟨S, hS, hSc⟩ := exists_good_treeing hM
  have hπ : ∀ (g : Gam N M) (w : Wsp N M), (g • w).2 = g • w.2 := fun _ _ => rfl
  have hp := measurePreserving_snd (μ := seqMeasure N) (ν := shiftMeasure (Gam N M))
  have hq := Measure.quasiMeasurePreserving_snd (μ := seqMeasure N) (ν := shiftMeasure (Gam N M))
  -- the lifted treeing has the same cost
  have h1 : wordCost (goodMeasure N M) (fun w g => T w.2 g) = wordCost (shiftMeasure (Gam N M)) T :=
    tsum_congr fun g => hp.measure_preimage (hT.meas g).measurableSet.nullMeasurableSet
  have h2 : wordCost (goodMeasure N M) (fun w g => T w.2 g) ≤ wordCost (goodMeasure N M) S := by
    refine wordCost_le_of_ae invariant_good hrW.measurable hrW.injective ae_free_good
      (fun g => (hT.meas g).comp measurable_snd) hS.meas ?_ ?_ hS.conn
    · exact Filter.Eventually.of_forall fun w φ h => hT.forest w.2 φ ((path_along hπ T).1 h)
    · filter_upwards [hq.ae hT.conn] with w hw g
      exact (gen_along hπ T).2 (hw g)
  have h3 := three_le_wordCost hN hb hT.meas hT.conn
  rw [← h1] at h3
  exact absurd (h3.trans h2) (not_le.2 hSc)

end Bound

/-- A treeable group whose Bernoulli shift is not treeable, from the bound for `N` blocks. -/
theorem treeableNotStronglyTreeable_of {N : ℕ} (hN : 0 < N) (hb : BlockBound N) :
    TreeableNotStronglyTreeable := by
  have hM : 101 * N < 101 * N + 1 := Nat.lt_succ_self _
  exact ⟨Gam N (101 * N + 1), inferInstance, inferInstance, isFinitelyPresented_gam,
    ⟨Wsp N (101 * N + 1), inferInstance, inferInstance, goodMeasure N (101 * N + 1), inferInstance,
      goodAction N (101 * N + 1), goodAction_spec hM⟩,
    isFree_bernoulliShift _, three_le_cost_shift hN hb, not_isTreeable_shift hN hb hM⟩

/-- The group with a treeable free action and a free Bernoulli shift that is not treeable is treeable, and
it is not strongly treeable. -/
theorem TreeableNotStronglyTreeable.notAll (h : TreeableNotStronglyTreeable) :
    NotAllTreeableStronglyTreeable := by
  obtain ⟨Γ, hΓ, hc, hfp, ⟨X, h1, h2, μ, h3, a, ha, ha', -⟩, hfree, -, hB⟩ := h
  exact ⟨Γ, hΓ, hc, hfp, ⟨X, h1, h2, μ, h3, a, ha, ha'⟩, fun h' =>
    hB (h' (Γ → unitInterval) (shiftMeasure Γ) (bernoulliShift Γ) hfree)⟩

end GroupApproximation.Treeable
