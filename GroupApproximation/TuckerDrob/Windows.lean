import GroupApproximation.TuckerDrob.FiniteEntropy
import GroupApproximation.TuckerDrob.Statement

/-!
# Functions of finitely many rounded coordinates

A function on `[0,1]^Γ` is a *window* (`IsWindow`) if it depends on finitely many coordinates only,
each of them rounded to finitely many values. Every measurable set is close to one whose indicator
is a window (`exists_window`). The probabilities of windows are finite sums (`real_labels`), and
they do not change if the finitely many coordinates are renamed (`real_rename`).
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open MeasureTheory
open scoped symmDiff

/-- The product of the Lebesgue measures on `[0,1]^ι`. -/
noncomputable abbrev cube (ι : Type*) : Measure (ι → unitInterval) :=
  Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)

/-! ### Finitely many coordinates -/

theorem measurableSet_labels {ι Q : Type*} [Finite ι] [Finite Q] {q : unitInterval → Q}
    (hq : ∀ t, MeasurableSet (q ⁻¹' {t})) (A : Set (ι → Q)) :
    MeasurableSet {z : ι → unitInterval | (fun i => q (z i)) ∈ A} := by
  have h : {z : ι → unitInterval | (fun i => q (z i)) ∈ A}
      = ⋃ t ∈ A, ⋂ i, (fun z : ι → unitInterval => z i) ⁻¹' (q ⁻¹' {t i}) := by
    ext z
    constructor
    · intro hz
      exact Set.mem_biUnion (show (fun i => q (z i)) ∈ A from hz)
        (Set.mem_iInter.mpr fun i => show q (z i) = q (z i) from rfl)
    · intro hz
      obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp hz
      have h2 : (fun i => q (z i)) = t := funext fun i => Set.mem_iInter.mp hzt i
      change (fun i => q (z i)) ∈ A
      rw [h2]
      exact ht
  rw [h]
  exact MeasurableSet.biUnion (Set.toFinite A).countable fun t _ =>
    MeasurableSet.iInter fun i => (hq (t i)).preimage (measurable_pi_apply i)

theorem isProb_round {Q : Type*} [Fintype Q] {q : unitInterval → Q}
    (hq : ∀ t, MeasurableSet (q ⁻¹' {t})) :
    IsProb fun t => (volume : Measure unitInterval).real (q ⁻¹' {t}) where
  nonneg _ := measureReal_nonneg
  sum_one := by
    have h := sum_measureReal_preimage_singleton (μ := (volume : Measure unitInterval))
      Finset.univ fun t _ => hq t
    rw [Finset.coe_univ, Set.preimage_univ, probReal_univ] at h
    exact h

/-- The probability of an event that depends on finitely many rounded coordinates. -/
theorem real_labels {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] {q : unitInterval → Q}
    (hq : ∀ t, MeasurableSet (q ⁻¹' {t})) (S : (ι → Q) → Prop) [DecidablePred S] :
    (cube ι).real {z | S fun i => q (z i)}
      = ∑ t, wt (fun t => (volume : Measure unitInterval).real (q ⁻¹' {t})) t
          * if S t then 1 else 0 := by
  have h1 : ∀ t : ι → Q, (cube ι).real ((fun (z : ι → unitInterval) i => q (z i)) ⁻¹' {t})
      = wt (fun t => (volume : Measure unitInterval).real (q ⁻¹' {t})) t := by
    intro t
    have h2 : (fun (z : ι → unitInterval) i => q (z i)) ⁻¹' {t}
        = Set.pi ((Finset.univ : Finset ι) : Set ι) fun i => q ⁻¹' {t i} := by
      ext z
      constructor
      · intro hz i _
        exact congrFun (show (fun i => q (z i)) = t from hz) i
      · intro hz
        exact funext fun i => hz i (Finset.mem_coe.mpr (Finset.mem_univ i))
    rw [h2, measureReal_def, Measure.infinitePi_pi _ fun i _ => hq (t i), ENNReal.toReal_prod]
    rfl
  have h3 := sum_measureReal_preimage_singleton (μ := cube ι) (Finset.univ.filter S)
    (f := fun (z : ι → unitInterval) i => q (z i)) fun t _ => measurableSet_labels hq {t}
  have h4 : {z : ι → unitInterval | S fun i => q (z i)}
      = (fun (z : ι → unitInterval) i => q (z i)) ⁻¹' ((Finset.univ.filter S : Finset (ι → Q)) :
        Set (ι → Q)) := by
    ext z
    constructor
    · intro hz
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    · intro hz
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  rw [h4, ← h3, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h1, mul_ite, mul_one, mul_zero]

/-- Continue a function on the finite set `N` by the constant `q₀`. -/
def fill {Γ Q : Type*} [DecidableEq Γ] (N : Finset Γ) (q₀ : Q) (u : N → Q) (h : Γ) : Q :=
  if h' : h ∈ N then u ⟨h, h'⟩ else q₀

theorem fill_of_mem {Γ Q : Type*} [DecidableEq Γ] {N : Finset Γ} (q₀ : Q) (u : N → Q) {h : Γ}
    (h' : h ∈ N) : fill N q₀ u h = u ⟨h, h'⟩ := dif_pos h'

/-- If the finitely many coordinates in `N` are renamed by an injective map `j`, then the
probability of an event does not change. -/
theorem real_rename {N Q : Type*} {κ : Type*} [Finite N] [Finite Q] {q : unitInterval → Q}
    (hq : ∀ t, MeasurableSet (q ⁻¹' {t})) (A : Set (N → Q)) {j : N → κ}
    (hj : Function.Injective j) (T : Set (κ → unitInterval))
    (hT : ∀ z, z ∈ T ↔ (fun i => q (z (j i))) ∈ A) :
    (cube κ).real T = (cube N).real {z | (fun i => q (z i)) ∈ A} := by
  rw [← (measurePreserving_comp hj).measureReal_preimage
    (measurableSet_labels hq A).nullMeasurableSet]
  congr 1
  ext z
  exact hT z

/-! ### Windows -/

/-- The function `L` depends on finitely many coordinates, each rounded to finitely many values. -/
def IsWindow {Γ : Type} {R : Type*} (L : (Γ → unitInterval) → R) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : unitInterval → Q) (W : Finset Γ) (φ : (Γ → Q) → R),
    (∀ t, MeasurableSet (q ⁻¹' {t})) ∧
      (∀ u v : Γ → Q, (∀ h ∈ W, u h = v h) → φ u = φ v) ∧ ∀ z, L z = φ fun h => q (z h)

theorem IsWindow.comp {Γ : Type} {R R' : Type*} {L : (Γ → unitInterval) → R} (hL : IsWindow L)
    (ψ : R → R') : IsWindow fun z => ψ (L z) := by
  obtain ⟨Q, hQ, q, W, φ, hq, hφ, h⟩ := hL
  exact ⟨Q, hQ, q, W, fun u => ψ (φ u), hq, fun u v huv => congrArg ψ (hφ u v huv),
    fun z => congrArg ψ (h z)⟩

/-- Finitely many windows together are a window. -/
theorem isWindow_pi {Γ κ : Type} [Finite κ] {R : Type*} {L : κ → (Γ → unitInterval) → R}
    (hL : ∀ k, IsWindow (L k)) : IsWindow fun z k => L k z := by
  classical
  have := Fintype.ofFinite κ
  unfold IsWindow at hL
  choose Q hQ q W φ hq hφ h using hL
  have hQ' : ∀ k, Finite (Q k) := fun k => by
    have := hQ k
    infer_instance
  refine ⟨∀ k, Q k, Fintype.ofFinite _, fun x k => q k x, Finset.univ.biUnion W,
    fun u k => φ k fun h => u h k, fun t => ?_, fun u v huv => ?_, fun z => ?_⟩
  · have h1 : (fun x k => q k x) ⁻¹' {t} = ⋂ k, q k ⁻¹' {t k} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iInter.mpr fun k => congrFun (show (fun k => q k x) = t from hx) k
      · intro hx
        exact funext fun k => Set.mem_iInter.mp hx k
    rw [h1]
    exact MeasurableSet.iInter fun k => hq k (t k)
  · funext k
    exact hφ k _ _ fun h' hh => congrFun
      (huv h' (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hh⟩)) k
  · funext k
    exact h k z

theorem isWindow_const {Γ : Type} {R : Type*} (r : R) :
    IsWindow fun _ : Γ → unitInterval => r :=
  ⟨Unit, inferInstance, fun _ => (), ∅, fun _ => r, fun t => MeasurableSet.const (() = t),
    fun _ _ _ => rfl, fun _ => rfl⟩

theorem isWindow_coordinate {Γ : Type} (g : Γ) {T : Set unitInterval} (hT : MeasurableSet T) :
    IsWindow fun z : Γ → unitInterval => z g ∈ T := by
  refine ⟨Prop, inferInstance, fun x => x ∈ T, {g}, fun u => u g, fun t => ?_, fun u v huv => ?_,
    fun _ => rfl⟩
  · by_cases ht : t
    · have h : (fun x => x ∈ T) ⁻¹' {t} = T := by
        ext x
        constructor
        · intro hx
          exact Eq.mpr (show (x ∈ T) = t from hx) ht
        · intro hx
          exact propext ⟨fun _ => ht, fun _ => hx⟩
      rw [h]
      exact hT
    · have h : (fun x => x ∈ T) ⁻¹' {t} = Tᶜ := by
        ext x
        constructor
        · intro hx hxT
          exact ht (Eq.mp (show (x ∈ T) = t from hx) hxT)
        · intro hx
          exact propext ⟨fun h' => absurd h' hx, fun h' => absurd h' ht⟩
      rw [h]
      exact hT.compl
  · exact huv g (Finset.mem_singleton_self g)

/-- A set whose indicator is a window is measurable. -/
theorem IsWindow.measurableSet {Γ : Type} {S : Set (Γ → unitInterval)}
    (hS : IsWindow fun z => z ∈ S) : MeasurableSet S := by
  classical
  obtain ⟨Q, hQ, q, W, φ, hq, hφ, h⟩ := hS
  have h1 : S = (fun (z : Γ → unitInterval) (i : W) => z i.1) ⁻¹'
      {z | (fun i => q (z i)) ∈ {u : W → Q | φ (fill W (q 0) u)}} := by
    ext z
    have h2 : φ (fill W (q 0) fun i : W => q (z i.1)) = φ fun h => q (z h) :=
      hφ _ _ fun g hg => fill_of_mem _ _ hg
    change z ∈ S ↔ φ (fill W (q 0) fun i : W => q (z i.1))
    exact Iff.of_eq ((h z).trans h2.symm)
  rw [h1]
  exact (measurableSet_labels hq _).preimage
    (measurable_pi_lambda _ fun i => measurable_pi_apply i.1)

theorem isSetAlgebra_windows (Γ : Type) :
    IsSetAlgebra {S : Set (Γ → unitInterval) | IsWindow fun z => z ∈ S} where
  empty_mem := isWindow_const False
  compl_mem S hS := IsWindow.comp hS Not
  union_mem S T hS hT := by
    have h : IsWindow fun (z : Γ → unitInterval) (b : Bool) => z ∈ cond b S T := by
      refine isWindow_pi fun b => ?_
      cases b
      · exact hT
      · exact hS
    exact h.comp fun u => u true ∨ u false

theorem generateFrom_windows (Γ : Type) :
    (MeasurableSpace.pi : MeasurableSpace (Γ → unitInterval))
      = MeasurableSpace.generateFrom {S | IsWindow fun z => z ∈ S} := by
  refine le_antisymm (iSup_le fun g => ?_)
    (MeasurableSpace.generateFrom_le fun S hS => IsWindow.measurableSet hS)
  rintro S ⟨T, hT, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom (isWindow_coordinate g hT)

/-- Every measurable set is close to a set whose indicator is a window. -/
theorem exists_window {Γ : Type} {B : Set (Γ → unitInterval)} (hB : MeasurableSet B) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ B' : Set (Γ → unitInterval), (IsWindow fun z => z ∈ B') ∧ (cube Γ).real (B ∆ B') < δ := by
  have h := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := cube Γ)
    (isSetAlgebra_windows Γ) (generateFrom_windows Γ)
  obtain ⟨B', hB', hlt⟩ := h.approx B hB (measure_ne_top _ _) δ hδ
  exact ⟨B', hB', ENNReal.toReal_lt_of_lt_ofReal hlt⟩

end GroupApproximation.TuckerDrob
