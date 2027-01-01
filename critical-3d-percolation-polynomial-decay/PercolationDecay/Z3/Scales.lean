/-
Copyright (c) 2026 OpenAI. Released under the Apache 2.0 license (see LICENSE).
Taken from github.com/openai/math at commit a2bbc6fd79,
lean/OAI/Probability/CriticalZ3/Scales.lean, and changed to fit the Lean module
system and Mathlib 4.37.0.
-/
module

public import PercolationDecay.Z3.ConditionalQuality

@[expose] public section

namespace OAI

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory Classical Filter

open scoped ENNReal BigOperators Matrix

open Filter Topology
namespace CriticalScales

noncomputable def contourError : ℝ := (1/100 : ℝ)^7/2

theorem contourError_pos : 0 < contourError := by norm_num [contourError]
theorem contourError_lt_half : contourError < 1/2 := by norm_num [contourError]

theorem contour_power (n : ℕ) :
    (2*contourError)^((n : ℝ)/7) = (1/100 : ℝ)^n := by
  have he : 2*contourError = (1/100 : ℝ)^7 := by unfold contourError; ring
  rw [he,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/100)]
  have hn : (7 : ℝ)*((n : ℝ)/7) = n := by ring
  norm_num only [Nat.cast_ofNat]
  rw [hn,Real.rpow_natCast]

theorem contour_budget :
    (∑' n : ℕ, 2*(n : ℝ)*3^n*(2*contourError)^((n : ℝ)/7)) < 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(3/100 : ℝ)‖ < 1)).mul_left 2
  have he (n : ℕ) : 2*(n : ℝ)*3^n*(2*contourError)^((n : ℝ)/7) =
      2*((n : ℝ)*(3/100 : ℝ)^n) := by
    rw [contour_power]
    have hb : (3/100 : ℝ)^n = 3^n*(1/100 : ℝ)^n := by rw [←mul_pow]; congr 1; ring
    rw [hb]
    ring
  simp_rw [he]
  rw [h.tsum_eq]
  norm_num

theorem error_budgets {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    ∃ δ η : ℝ, δ ∈ Set.Ioo 0 1 ∧ η ∈ Set.Ioo 0 1 ∧ δ+52*η/δ < f := by
  let δ := f/2
  let η := δ*f/208
  have hd0 : 0 < δ := by dsimp [δ]; positivity
  have hd1 : δ < 1 := by dsimp [δ]; linarith
  have he0 : 0 < η := by dsimp [η]; positivity
  have he1 : η < 1 := by dsimp [η]; nlinarith
  refine ⟨δ,η,⟨hd0,hd1⟩,⟨he0,he1⟩,?_⟩
  have heq : 52*η/δ = f/4 := by dsimp [η]; field_simp; ring
  rw [heq]
  dsimp [δ]
  linarith

end CriticalScales

namespace CriticalZ3
open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory Classical
namespace Model
noncomputable def law : (m : Model) → ℝ → Measure m.Config
  | .bond,p => bondLaw p
  | .site,p => siteLaw p

def InfiniteAt : (m : Model) → Vertex → Set m.Config
  | .bond,x => bondInfiniteAt x
  | .site,x => siteInfiniteAt x

def SeedInfinite : (m : Model) → Vertex → ℕ → Set m.Config
  | .bond,c,r => bondSeedInfinite c r
  | .site,c,r => siteSeedInfinite c r

instance law_probability (m : Model) (p : ℝ) : IsProbabilityMeasure (m.law p) := by
  cases m <;> dsimp [law] <;> infer_instance

theorem law_eq_product (m : Model) (p : ℝ) :
    m.law p = ProductCylinder.law (fun _ => parameter p) := by cases m <;> rfl

theorem law_coe_eq_product (m : Model) (q : Set.Icc (0 : ℝ) 1) :
    m.law q = ProductCylinder.law (fun _ => q) := by
  rw [law_eq_product]
  have h : parameter (q : ℝ) = q := Subtype.ext (parameter_coe q.property)
  rw [h]

end Model

namespace Model
def Internal : (m : Model) → Set Vertex → m.Bit → Prop
  | .bond,D,e => e.1 ∈ D ∧ step e.1 e.2 ∈ D
  | .site,D,x => x ∈ D

def UniformOn (m : Model) (p : m.Bit → Set.Icc (0:ℝ) 1)
    (q : Set.Icc (0:ℝ) 1) (D : Set Vertex) : Prop := ∀ e, m.Internal D e → p e = q

end Model

namespace LatticeGraph
variable (G : LatticeGraph)
def ContainsSet (D : Set Vertex) : Prop :=
  (∀ x ∈ D, x ∈ G.vertices) ∧ ∀ e : Bond, e.1 ∈ D → step e.1 e.2 ∈ D → e ∈ G.edges

end LatticeGraph

/-- The two estimates at one fixed scale that the block exploration uses. -/
structure ScaleData (model : Model) where
  p : ℝ
  q : Set.Icc (0 : ℝ) 1
  q_pos : 0 < (q : ℝ)
  q_lt : (q : ℝ) < p
  δ : ℝ
  η : ℝ
  δ_range : δ ∈ Set.Ioo 0 1
  η_range : η ∈ Set.Ioo 0 1
  failure_budget : δ+52*η/δ < CriticalScales.contourError
  R : ℕ
  r : ℕ
  R_pos : 0 < R
  large_r : 100*(R+1) < r
  root : ∀ c f, 1-δ < (ProductCylinder.law (fun _ : model.Bit => q)).real
    (model.SeedReaches c (4*r) (10*r) (QuarterFace c (10*r) f))
  extension : ∀ (G : LatticeGraph) (pp : model.Bit → Set.Icc (0:ℝ) 1) (D : Set Vertex),
    G.ContainsSet D → model.UniformOn pp q D → ∀ o : G.Node, o.1 ∉ D →
    ∀ (B : Box) (T : Set Vertex), (∀ x, (B.expand R).Contains x → x ∈ D) →
    (∀ u, (B.expand R).Contains u → ∃ n ∈ ({2*r,2*r+1,10*r}:Finset ℕ),
      ∃ S : SignedSymmetry, ∃ c : Vertex, ∃ f : FaceIndex, S.vertex c = u ∧
      (∀ x ∈ cube u n, x ∈ D) ∧ S.vertex '' QuarterFace c n f ⊆ T) →
    (ProductCylinder.law pp).real {ω | G.Meets model ω o {x | B.Contains x} ∧
      ¬G.Meets model ω o T} < η
end CriticalZ3

end OAI
