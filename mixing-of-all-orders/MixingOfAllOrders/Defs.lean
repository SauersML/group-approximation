/-
Source: OpenAI, https://github.com/openai/math, commit d8a83e95f2784780115951f4e26343f0de305676,
file lean/OAI/Dynamics/MultipleMixing/Arrays.lean, written for Lean and Mathlib 4.34.1.
Apache License 2.0, see the file LICENSE.
Changed here: this head, the module header and the imports; time is a family of maps indexed by a
group and no longer one map; the laws of time and its continuity are new fields.
-/
module

public import MixingOfAllOrders.Time

@[expose] public section

namespace OAI

noncomputable section

namespace Rokhlin

open MeasureTheory ProbabilityTheory MixingOfAllOrders
universe u v
namespace ArrayObjects

structure StandardSpace where
  α : Type u
  measurableSpace : MeasurableSpace α
  standardBorel : @StandardBorelSpace α measurableSpace
  nonempty : Nonempty α

instance : CoeSort StandardSpace (Type u) := ⟨StandardSpace.α⟩
instance (S : StandardSpace) : MeasurableSpace S := S.measurableSpace
instance (S : StandardSpace) : StandardBorelSpace S := S.standardBorel
instance (S : StandardSpace) : Nonempty S := S.nonempty

abbrev Index (I : Type u) (n : ℕ) := Fin n → I
abbrev Arr (I Y : Type u) (n : ℕ) := Index I n → Y

def amap {I Y Z : Type u} (f : Y → Z) (n : ℕ) : Arr I Y n → Arr I Z n :=
  fun y v => f (y v)

def plane {I Y : Type u} (n : ℕ) (a : Fin (n + 1)) (i : I) :
    Arr I Y (n + 1) → Arr I Y n := fun y v => y (a.insertNth i v)

def planes {I Y : Type u} (n : ℕ) (J : Finset I) :
    Arr I Y (n + 1) → (j : J) → Arr I Y n :=
  fun y j => plane n (Fin.last n) j y

def zeroEquiv (I Y : Type u) [MeasurableSpace Y] : Arr I Y 0 ≃ᵐ Y where
  toFun y := y Fin.elim0
  invFun y := fun _ => y
  left_inv y := by funext v; exact congrArg y (Subsingleton.elim _ _)
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := Measurable.of_eval (fun _ => measurable_id)

@[fun_prop] lemma measurable_amap {I Y Z : Type u}
    [MeasurableSpace Y] [MeasurableSpace Z] {f : Y → Z} (hf : Measurable f) (n : ℕ) :
    Measurable (amap (I := I) f n) :=
  Measurable.of_eval (fun _ => hf.comp (measurable_pi_apply _))

@[fun_prop] lemma measurable_plane {I Y : Type u} [MeasurableSpace Y]
    (n : ℕ) (a : Fin (n + 1)) (i : I) : Measurable (plane (Y := Y) n a i) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

@[fun_prop] lemma measurable_planes {I Y : Type u} [MeasurableSpace Y]
    (n : ℕ) (J : Finset I) : Measurable (planes (Y := Y) n J) :=
  Measurable.of_eval (fun _ => measurable_plane _ _ _)

@[simp] lemma amap_id {I Y : Type u} (n : ℕ) : amap (I := I) (id : Y → Y) n = id := rfl
@[simp] lemma amap_comp {I X Y Z : Type u} (g : Y → Z) (f : X → Y) (n : ℕ) :
    amap (I := I) (g ∘ f) n = amap g n ∘ amap f n := rfl
@[simp] lemma plane_amap {I Y Z : Type u} (f : Y → Z) (n : ℕ)
    (a : Fin (n + 1)) (i : I) :
    plane n a i ∘ amap f (n + 1) = amap f n ∘ plane n a i := rfl

/-- A time that preserves the law of level 0 preserves its image on the space itself. -/
lemma measurePreserving_zero {I Y : Type u} [MeasurableSpace Y] {ν : Measure (Arr I Y 0)}
    {t : Y → Y} (ht : Measurable t) (h : MeasurePreserving (amap t 0) ν ν) :
    MeasurePreserving t (ν.map (zeroEquiv I Y)) (ν.map (zeroEquiv I Y)) :=
  ((zeroEquiv I Y).measurable.measurePreserving ν).of_semiconj h (fun _ => rfl) ht

variable (I : Type u) [Fintype I] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

structure InitialLaws (X : StandardSpace.{u}) (T : Γ → X ≃ᵐ X) where
  law : (n : ℕ) → Measure (Arr I X n)
  probability : ∀ n, IsProbabilityMeasure (law n)
  time_mul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h
  invariant : ∀ g n, MeasurePreserving (amap (T g) n) (law n) (law n)
  continuous_time : ContinuousTime (fun g => ⇑(T g)) ((law 0).map (zeroEquiv I X))
  consistent : ∀ n (a : Fin (n + 1)) i,
    (law (n + 1)).map (plane n a i) = law n
  proper : ∀ n (J : Finset I), J ≠ Finset.univ →
    (law (n + 1)).map (planes n J) = Measure.pi (fun _ : J => law n)

attribute [instance] InitialLaws.probability

structure Object {X : StandardSpace.{u}} {T : Γ → X ≃ᵐ X} (base : InitialLaws I X T) where
  Y : StandardSpace.{u}
  U : StandardSpace.{u}
  timeY : Γ → Y ≃ᵐ Y
  timeU : Γ → U ≃ᵐ U
  timeY_mul : ∀ g h, ⇑(timeY (g * h)) = timeY g ∘ timeY h
  timeU_mul : ∀ g h, ⇑(timeU (g * h)) = timeU g ∘ timeU h
  x : Y → X
  par : Y → U
  measurable_x : Measurable x
  measurable_par : Measurable par
  time_x : ∀ g, x ∘ timeY g = T g ∘ x
  time_par : ∀ g, par ∘ timeY g = timeU g ∘ par
  law : (n : ℕ) → Measure (Arr I Y n)
  probability : ∀ n, IsProbabilityMeasure (law n)
  invariant : ∀ g n, MeasurePreserving (amap (timeY g) n) (law n) (law n)
  continuous_time : ContinuousTime (fun g => ⇑(timeY g)) ((law 0).map (zeroEquiv I Y))
  over_base : ∀ n, (law n).map (amap x n) = base.law n
  consistent : ∀ n (a : Fin (n + 1)) i,
    (law (n + 1)).map (plane n a i) = law n
  proper : ∀ n (J : Finset I), J ≠ Finset.univ →
    (law (n + 1)).map (planes n J) = Measure.pi (fun _ : J => law n)
  conditional : ∀ n (J : Finset I), J ≠ Finset.univ →
    condDistrib (planes n J) (amap par (n + 1)) (law (n + 1))
      =ᵐ[(law (n + 1)).map (amap par (n + 1))]
    fun p => Measure.pi (fun j : J =>
      condDistrib (id : Arr I Y n → Arr I Y n) (amap par n) (law n)
        (plane n (Fin.last n) j p))
  local_independent : IndepFun x par ((law 0).map (zeroEquiv I Y))

attribute [instance] Object.probability

namespace Object
variable {I} {X : StandardSpace.{u}} {T : Γ → X ≃ᵐ X} {base : InitialLaws I X T}

noncomputable def localLaw (M : Object I base) : Measure M.Y :=
  (M.law 0).map (zeroEquiv I M.Y)

structure Extension (M N : Object I base) where
  state : N.Y → M.Y
  parameter : N.U → M.U
  measurable_state : Measurable state
  measurable_parameter : Measurable parameter
  time_state : ∀ g, state ∘ N.timeY g = M.timeY g ∘ state
  time_parameter : ∀ g, parameter ∘ N.timeU g = M.timeU g ∘ parameter
  state_x : M.x ∘ state = N.x
  state_par : M.par ∘ state = parameter ∘ N.par
  laws : ∀ n, (N.law n).map (amap state n) = M.law n

end Object

end ArrayObjects
end Rokhlin
end
end OAI
