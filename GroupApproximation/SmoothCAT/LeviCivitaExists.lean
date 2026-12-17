import GroupApproximation.SmoothCAT.ChartData
import GroupApproximation.SmoothCAT.Statement

/-!
# The Levi-Civita connection exists

Let `g` be a smooth Riemannian metric on `M`. The right side of Koszul's formula (`koszul g X Y Z`)
is linear over functions in `X` and `Z` and satisfies Leibniz' rule in `Y`. So it is
`⟨∇_X Y, Z⟩` for a connection `∇`, and this connection is compatible with the metric and has no
torsion (`exists_leviCivita`).

The way of the proof is that of the file `CovariantDerivative/LeviCivita.lean` of Mathlib (Apache
2.0 license), by Patrick Massot, Michael Rothgang and Heather Macbeth, which is newer than the
version of Mathlib used here. Here everything is written with `g.inner`, without a norm on the
tangent spaces, and the connection satisfies Koszul's formula for all fields that are differentiable
at the point.
-/

open scoped Manifold ContDiff
open Bundle VectorField

-- `TangentSpace` is a definition; the unifier must look through it in the types of linear maps.
set_option backward.isDefEq.respectTransparency false

namespace SmoothCAT

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The derivative of `f` at `x` in the direction `v`. -/
noncomputable def dirDeriv (f : M → ℝ) (x : M) (v : TangentSpace (𝓡 n) x) : ℝ :=
  mvfderiv (𝓡 n) f x v

section dirDeriv

variable {f h : M → ℝ} {x : M}

theorem dirDeriv_add (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) h x) (v : TangentSpace (𝓡 n) x) :
    dirDeriv (fun y => f y + h y) x v = dirDeriv f x v + dirDeriv h x v :=
  congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v) (mvfderiv_add hf hh)

theorem dirDeriv_mul (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) h x) (v : TangentSpace (𝓡 n) x) :
    dirDeriv (fun y => f y * h y) x v = f x * dirDeriv h x v + h x * dirDeriv f x v :=
  congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v) (mvfderiv_mul hf hh)

theorem dirDeriv_add_vec (f : M → ℝ) (v w : TangentSpace (𝓡 n) x) :
    dirDeriv f x (v + w) = dirDeriv f x v + dirDeriv f x w :=
  (mvfderiv (𝓡 n) f x).map_add v w

theorem dirDeriv_smul_vec (f : M → ℝ) (c : ℝ) (v : TangentSpace (𝓡 n) x) :
    dirDeriv f x (c • v) = c * dirDeriv f x v :=
  (mvfderiv (𝓡 n) f x).map_smul c v

end dirDeriv

variable [IsManifold (𝓡 n) ∞ M]

/-- The vector field `X` is differentiable at `x`. -/
abbrev FieldDiffAt (X : Π x : M, TangentSpace (𝓡 n) x) (x : M) : Prop :=
  MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)) x

theorem IsSmoothField.fieldDiffAt {X : Π x : M, TangentSpace (𝓡 n) x} (hX : IsSmoothField X)
    (x : M) : FieldDiffAt X x :=
  ContMDiff.mdifferentiableAt hX infty_ne_zero

/-- Every tangent vector is the value of a field that is differentiable at the point. -/
theorem exists_field {x : M} (v : TangentSpace (𝓡 n) x) :
    ∃ X : Π x : M, TangentSpace (𝓡 n) x, FieldDiffAt X x ∧ X x = v :=
  ⟨FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v,
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v,
    FiberBundle.extend_apply_self (EuclideanSpace ℝ (Fin n)) v⟩

section metric

variable (g : SmoothMetric (n := n) M) {f : M → ℝ} {x : M}
  {X X' Y Y' Z Z' V V' W : Π x : M, TangentSpace (𝓡 n) x}

theorem inner_add_left' (u u' v : TangentSpace (𝓡 n) x) :
    g.inner x (u + u') v = g.inner x u v + g.inner x u' v :=
  congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v) ((g.inner x).map_add u u')

theorem inner_smul_left' (c : ℝ) (u v : TangentSpace (𝓡 n) x) :
    g.inner x (c • u) v = c * g.inner x u v :=
  congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v) ((g.inner x).map_smul c u)

theorem inner_add_right' (u v v' : TangentSpace (𝓡 n) x) :
    g.inner x u (v + v') = g.inner x u v + g.inner x u v' :=
  (g.inner x u).map_add v v'

theorem inner_smul_right' (c : ℝ) (u v : TangentSpace (𝓡 n) x) :
    g.inner x u (c • v) = c * g.inner x u v :=
  (g.inner x u).map_smul c v

theorem inner_sub_left' (u u' v : TangentSpace (𝓡 n) x) :
    g.inner x (u - u') v = g.inner x u v - g.inner x u' v :=
  congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v) ((g.inner x).map_sub u u')

theorem inner_neg_right' (u v : TangentSpace (𝓡 n) x) :
    g.inner x u (-v) = -g.inner x u v :=
  (g.inner x u).map_neg v

/-- A tangent vector is determined by its products with differentiable fields. -/
theorem eq_of_inner_eq {u v : TangentSpace (𝓡 n) x}
    (h : ∀ Z : Π x : M, TangentSpace (𝓡 n) x, FieldDiffAt Z x →
      g.inner x u (Z x) = g.inner x v (Z x)) : u = v := by
  obtain ⟨Z, hZ, eZ⟩ := exists_field (u - v)
  have k := h Z hZ
  rw [eZ] at k
  by_contra ne
  have p := g.pos x (u - v) (sub_ne_zero.2 ne)
  rw [inner_sub_left', k, sub_self] at p
  exact lt_irrefl _ p

/-- The scalar product of two differentiable fields is differentiable. -/
theorem mdifferentiableAt_inner (hX : FieldDiffAt X x) (hY : FieldDiffAt Y x) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (X y) (Y y)) x := by
  have h := MDifferentiableAt.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin n))
    (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ) (E₁ := fun x : M => TangentSpace (𝓡 n) x)
    (E₂ := fun x : M => TangentSpace (𝓡 n) x) (E₃ := Bundle.Trivial M ℝ) (IB := 𝓡 n) (IM := 𝓡 n)
    (b := fun x : M => x) (ψ := fun y => g.inner y) (v := X) (w := Y) (x := x)
    (g.contMDiff.mdifferentiableAt infty_ne_zero) hX hY
  simp only [mdifferentiableAt_totalSpace] at h
  exact h.2

theorem inner_lie_smul_left (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) (hV : FieldDiffAt V x)
    (u : TangentSpace (𝓡 n) x) :
    g.inner x u (mlieBracket (𝓡 n) (f • V) W x) =
      -(dirDeriv f x (W x) * g.inner x u (V x)) + f x * g.inner x u (mlieBracket (𝓡 n) V W x) := by
  rw [mlieBracket_smul_left hf hV, inner_add_right', inner_smul_right', inner_smul_right', neg_mul]
  rfl

theorem inner_lie_smul_right (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) (hW : FieldDiffAt W x)
    (u : TangentSpace (𝓡 n) x) :
    g.inner x u (mlieBracket (𝓡 n) V (f • W) x) =
      dirDeriv f x (V x) * g.inner x u (W x) + f x * g.inner x u (mlieBracket (𝓡 n) V W x) := by
  rw [mlieBracket_smul_right hf hW, inner_add_right', inner_smul_right', inner_smul_right']
  rfl

theorem inner_lie_add_left (hV : FieldDiffAt V x) (hV' : FieldDiffAt V' x)
    (u : TangentSpace (𝓡 n) x) :
    g.inner x u (mlieBracket (𝓡 n) (V + V') W x) =
      g.inner x u (mlieBracket (𝓡 n) V W x) + g.inner x u (mlieBracket (𝓡 n) V' W x) := by
  rw [mlieBracket_add_left hV hV', inner_add_right']

theorem inner_lie_add_right (hV : FieldDiffAt V x) (hV' : FieldDiffAt V' x)
    (u : TangentSpace (𝓡 n) x) :
    g.inner x u (mlieBracket (𝓡 n) W (V + V') x) =
      g.inner x u (mlieBracket (𝓡 n) W V x) + g.inner x u (mlieBracket (𝓡 n) W V' x) := by
  rw [mlieBracket_add_right hV hV', inner_add_right']

theorem inner_lie_swap (u : TangentSpace (𝓡 n) x) :
    g.inner x u (mlieBracket (𝓡 n) V W x) = -g.inner x u (mlieBracket (𝓡 n) W V x) := by
  rw [mlieBracket_swap_apply, inner_neg_right']

theorem inner_fun_comm (X Y : Π x : M, TangentSpace (𝓡 n) x) :
    (fun y => g.inner y (X y) (Y y)) = fun y => g.inner y (Y y) (X y) :=
  funext fun y => g.symm y (X y) (Y y)

theorem inner_fun_smul_left (f : M → ℝ) (X Y : Π x : M, TangentSpace (𝓡 n) x) :
    (fun y => g.inner y ((f • X) y) (Y y)) = fun y => f y * g.inner y (X y) (Y y) :=
  funext fun y => inner_smul_left' g (f y) (X y) (Y y)

theorem inner_fun_smul_right (f : M → ℝ) (X Y : Π x : M, TangentSpace (𝓡 n) x) :
    (fun y => g.inner y (X y) ((f • Y) y)) = fun y => f y * g.inner y (X y) (Y y) :=
  funext fun y => inner_smul_right' g (f y) (X y) (Y y)

theorem inner_fun_add_left (X X' Y : Π x : M, TangentSpace (𝓡 n) x) :
    (fun y => g.inner y ((X + X') y) (Y y)) =
      fun y => g.inner y (X y) (Y y) + g.inner y (X' y) (Y y) :=
  funext fun y => inner_add_left' g (X y) (X' y) (Y y)

theorem inner_fun_add_right (X Y Y' : Π x : M, TangentSpace (𝓡 n) x) :
    (fun y => g.inner y (X y) ((Y + Y') y)) =
      fun y => g.inner y (X y) (Y y) + g.inner y (X y) (Y' y) :=
  funext fun y => inner_add_right' g (X y) (Y y) (Y' y)

/-- The right side of Koszul's formula for `⟨∇_X Y, Z⟩`. -/
noncomputable def koszul (X Y Z : Π x : M, TangentSpace (𝓡 n) x) (x : M) : ℝ :=
  (dirDeriv (fun y => g.inner y (Y y) (Z y)) x (X x) +
      dirDeriv (fun y => g.inner y (Z y) (X y)) x (Y x) -
      dirDeriv (fun y => g.inner y (X y) (Y y)) x (Z x) -
      g.inner x (Y x) (mlieBracket (𝓡 n) X Z x) -
      g.inner x (Z x) (mlieBracket (𝓡 n) Y X x) +
      g.inner x (X x) (mlieBracket (𝓡 n) Z Y x)) / 2

theorem koszul_smul_left (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) (hX : FieldDiffAt X x)
    (hY : FieldDiffAt Y x) (hZ : FieldDiffAt Z x) :
    koszul g (f • X) Y Z x = f x * koszul g X Y Z x := by
  have d0 : dirDeriv (fun y => g.inner y (Y y) (Z y)) x ((f • X) x) =
      f x * dirDeriv (fun y => g.inner y (Y y) (Z y)) x (X x) := dirDeriv_smul_vec _ (f x) (X x)
  have b0 : g.inner x ((f • X) x) (mlieBracket (𝓡 n) Z Y x) =
      f x * g.inner x (X x) (mlieBracket (𝓡 n) Z Y x) := inner_smul_left' g (f x) (X x) _
  have s := g.symm x (Y x) (X x)
  unfold koszul
  rw [d0, b0, inner_fun_smul_right, inner_fun_smul_left,
    dirDeriv_mul hf (mdifferentiableAt_inner g hZ hX),
    dirDeriv_mul hf (mdifferentiableAt_inner g hX hY), inner_lie_smul_left g hf hX,
    inner_lie_smul_right g hf hX]
  linear_combination (dirDeriv f x (Z x) / 2) * s

theorem koszul_add_left (hX : FieldDiffAt X x) (hX' : FieldDiffAt X' x) (hY : FieldDiffAt Y x)
    (hZ : FieldDiffAt Z x) :
    koszul g (X + X') Y Z x = koszul g X Y Z x + koszul g X' Y Z x := by
  have d0 : dirDeriv (fun y => g.inner y (Y y) (Z y)) x ((X + X') x) =
      dirDeriv (fun y => g.inner y (Y y) (Z y)) x (X x) +
        dirDeriv (fun y => g.inner y (Y y) (Z y)) x (X' x) := dirDeriv_add_vec _ (X x) (X' x)
  have b0 : g.inner x ((X + X') x) (mlieBracket (𝓡 n) Z Y x) =
      g.inner x (X x) (mlieBracket (𝓡 n) Z Y x) + g.inner x (X' x) (mlieBracket (𝓡 n) Z Y x) :=
    inner_add_left' g (X x) (X' x) _
  unfold koszul
  rw [d0, b0, inner_fun_add_right, inner_fun_add_left,
    dirDeriv_add (mdifferentiableAt_inner g hZ hX) (mdifferentiableAt_inner g hZ hX'),
    dirDeriv_add (mdifferentiableAt_inner g hX hY) (mdifferentiableAt_inner g hX' hY),
    inner_lie_add_left g hX hX', inner_lie_add_right g hX hX']
  ring

theorem koszul_smul_right (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) (hX : FieldDiffAt X x)
    (hY : FieldDiffAt Y x) (hZ : FieldDiffAt Z x) :
    koszul g X Y (f • Z) x = f x * koszul g X Y Z x := by
  have d0 : dirDeriv (fun y => g.inner y (X y) (Y y)) x ((f • Z) x) =
      f x * dirDeriv (fun y => g.inner y (X y) (Y y)) x (Z x) := dirDeriv_smul_vec _ (f x) (Z x)
  have b0 : g.inner x ((f • Z) x) (mlieBracket (𝓡 n) Y X x) =
      f x * g.inner x (Z x) (mlieBracket (𝓡 n) Y X x) := inner_smul_left' g (f x) (Z x) _
  have s := g.symm x (Z x) (X x)
  unfold koszul
  rw [d0, b0, inner_fun_smul_right, inner_fun_smul_left,
    dirDeriv_mul hf (mdifferentiableAt_inner g hY hZ),
    dirDeriv_mul hf (mdifferentiableAt_inner g hZ hX), inner_lie_smul_left g hf hZ,
    inner_lie_smul_right g hf hZ]
  linear_combination (dirDeriv f x (Y x) / 2) * s

theorem koszul_add_right (hX : FieldDiffAt X x) (hY : FieldDiffAt Y x) (hZ : FieldDiffAt Z x)
    (hZ' : FieldDiffAt Z' x) :
    koszul g X Y (Z + Z') x = koszul g X Y Z x + koszul g X Y Z' x := by
  have d0 : dirDeriv (fun y => g.inner y (X y) (Y y)) x ((Z + Z') x) =
      dirDeriv (fun y => g.inner y (X y) (Y y)) x (Z x) +
        dirDeriv (fun y => g.inner y (X y) (Y y)) x (Z' x) := dirDeriv_add_vec _ (Z x) (Z' x)
  have b0 : g.inner x ((Z + Z') x) (mlieBracket (𝓡 n) Y X x) =
      g.inner x (Z x) (mlieBracket (𝓡 n) Y X x) + g.inner x (Z' x) (mlieBracket (𝓡 n) Y X x) :=
    inner_add_left' g (Z x) (Z' x) _
  unfold koszul
  rw [d0, b0, inner_fun_add_right, inner_fun_add_left,
    dirDeriv_add (mdifferentiableAt_inner g hY hZ) (mdifferentiableAt_inner g hY hZ'),
    dirDeriv_add (mdifferentiableAt_inner g hZ hX) (mdifferentiableAt_inner g hZ' hX),
    inner_lie_add_left g hZ hZ', inner_lie_add_right g hZ hZ']
  ring

theorem koszul_smul_mid (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) (hX : FieldDiffAt X x)
    (hY : FieldDiffAt Y x) (hZ : FieldDiffAt Z x) :
    koszul g X (f • Y) Z x =
      f x * koszul g X Y Z x + dirDeriv f x (X x) * g.inner x (Y x) (Z x) := by
  have d0 : dirDeriv (fun y => g.inner y (Z y) (X y)) x ((f • Y) x) =
      f x * dirDeriv (fun y => g.inner y (Z y) (X y)) x (Y x) := dirDeriv_smul_vec _ (f x) (Y x)
  have b0 : g.inner x ((f • Y) x) (mlieBracket (𝓡 n) X Z x) =
      f x * g.inner x (Y x) (mlieBracket (𝓡 n) X Z x) := inner_smul_left' g (f x) (Y x) _
  have s := g.symm x (Z x) (Y x)
  unfold koszul
  rw [d0, b0, inner_fun_smul_right, inner_fun_smul_left,
    dirDeriv_mul hf (mdifferentiableAt_inner g hY hZ),
    dirDeriv_mul hf (mdifferentiableAt_inner g hX hY), inner_lie_smul_left g hf hY,
    inner_lie_smul_right g hf hY]
  linear_combination (dirDeriv f x (X x) / 2) * s

theorem koszul_add_mid (hX : FieldDiffAt X x) (hY : FieldDiffAt Y x) (hY' : FieldDiffAt Y' x)
    (hZ : FieldDiffAt Z x) :
    koszul g X (Y + Y') Z x = koszul g X Y Z x + koszul g X Y' Z x := by
  have d0 : dirDeriv (fun y => g.inner y (Z y) (X y)) x ((Y + Y') x) =
      dirDeriv (fun y => g.inner y (Z y) (X y)) x (Y x) +
        dirDeriv (fun y => g.inner y (Z y) (X y)) x (Y' x) := dirDeriv_add_vec _ (Y x) (Y' x)
  have b0 : g.inner x ((Y + Y') x) (mlieBracket (𝓡 n) X Z x) =
      g.inner x (Y x) (mlieBracket (𝓡 n) X Z x) + g.inner x (Y' x) (mlieBracket (𝓡 n) X Z x) :=
    inner_add_left' g (Y x) (Y' x) _
  unfold koszul
  rw [d0, b0, inner_fun_add_right, inner_fun_add_left,
    dirDeriv_add (mdifferentiableAt_inner g hY hZ) (mdifferentiableAt_inner g hY' hZ),
    dirDeriv_add (mdifferentiableAt_inner g hX hY) (mdifferentiableAt_inner g hX hY'),
    inner_lie_add_left g hY hY', inner_lie_add_right g hY hY']
  ring

/-- Koszul's formula defines `∇ Y` at the point `x`. -/
theorem exists_nabla (Y : Π x : M, TangentSpace (𝓡 n) x) (x : M) :
    ∃ L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x, FieldDiffAt Y x →
      ∀ X Z : Π x : M, TangentSpace (𝓡 n) x, FieldDiffAt X x → FieldDiffAt Z x →
        g.inner x (L (X x)) (Z x) = koszul g X Y Z x := by
  by_cases hY : FieldDiffAt Y x
  · have h₁ : ∀ Z : Π x : M, TangentSpace (𝓡 n) x, FieldDiffAt Z x →
        TensorialAt (𝓡 n) (EuclideanSpace ℝ (Fin n)) (fun X => koszul g X Y Z x) x :=
      fun Z hZ => ⟨fun hf hX => koszul_smul_left g hf hX hY hZ,
        fun hX hX' => koszul_add_left g hX hX' hY hZ⟩
    have h₂ : ∀ X : Π x : M, TangentSpace (𝓡 n) x, FieldDiffAt X x →
        TensorialAt (𝓡 n) (EuclideanSpace ℝ (Fin n)) (fun Z => koszul g X Y Z x) x :=
      fun X hX => ⟨fun hf hZ => koszul_smul_right g hf hX hY hZ,
        fun hZ hZ' => koszul_add_right g hX hY hZ hZ'⟩
    obtain ⟨S, hS⟩ := exists_sharp (V := EuclideanSpace ℝ (Fin n)) (g.inner x) (g.pos x)
    let B : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
      TensorialAt.mkHom₂ (fun X Z => koszul g X Y Z x) x h₁ h₂
    let L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x := ContinuousLinearMap.comp S B
    refine ⟨L, fun _ X Z hX hZ => ?_⟩
    have k : g.inner x (L (X x)) (Z x) = B (X x) (Z x) := hS (B (X x)) (Z x)
    rw [k]
    exact TensorialAt.mkHom₂_apply h₁ h₂ hX hZ
  · exact ⟨0, fun h => absurd h hY⟩

/-- There is a connection that satisfies Koszul's formula. -/
theorem exists_connection : ∃ D : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _),
    ∀ (X Y Z : Π x : M, TangentSpace (𝓡 n) x) (x : M), FieldDiffAt X x → FieldDiffAt Y x →
      FieldDiffAt Z x → g.inner x (D.toFun Y x (X x)) (Z x) = koszul g X Y Z x := by
  choose L hL using exists_nabla g
  refine ⟨⟨L, ?_, ?_⟩, fun X Y Z x hX hY hZ => hL Y x hY X Z hX hZ⟩
  · intro Y Y' x hY hY' _
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨X, hX, rfl⟩ := exists_field v
    refine eq_of_inner_eq g fun Z hZ => ?_
    have e : (L Y x + L Y' x) (X x) = L Y x (X x) + L Y' x (X x) := rfl
    rw [e, inner_add_left',
      hL (Y + Y') x (mdifferentiableAt_add_section hY hY') X Z hX hZ,
      hL Y x hY X Z hX hZ, hL Y' x hY' X Z hX hZ, koszul_add_mid g hX hY hY' hZ]
  · intro Y f x hY hf _
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨X, hX, rfl⟩ := exists_field v
    refine eq_of_inner_eq g fun Z hZ => ?_
    have e : (f x • L Y x + (mvfderiv (𝓡 n) f x).smulRight (Y x)) (X x) =
        f x • L Y x (X x) + dirDeriv f x (X x) • Y x := rfl
    rw [e, inner_add_left', inner_smul_left', inner_smul_left',
      hL (f • Y) x (hf.smul_section hY) X Z hX hZ, hL Y x hY X Z hX hZ,
      koszul_smul_mid g hf hX hY hZ]

/-- **The Levi-Civita connection exists**, and it satisfies Koszul's formula for all fields that are
differentiable at the point. -/
theorem exists_leviCivita : ∃ D : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivita g D ∧
    ∀ (X Y Z : Π x : M, TangentSpace (𝓡 n) x) (x : M), FieldDiffAt X x → FieldDiffAt Y x →
      FieldDiffAt Z x → g.inner x (D.toFun Y x (X x)) (Z x) = koszul g X Y Z x := by
  obtain ⟨D, hD⟩ := exists_connection g
  refine ⟨D, ⟨fun X Y Z hX hY hZ x => ?_, fun X Y hX hY x => ?_⟩, hD⟩
  · have hX := hX.fieldDiffAt x
    have hY := hY.fieldDiffAt x
    have hZ := hZ.fieldDiffAt x
    change dirDeriv (fun y => g.inner y (X y) (Y y)) x (Z x) = _
    rw [g.symm x (X x) (D.toFun Y x (Z x)), hD Z X Y x hZ hX hY, hD Z Y X x hZ hY hX]
    unfold koszul
    rw [inner_fun_comm g Y X, inner_fun_comm g X Z, inner_fun_comm g Z Y,
      inner_lie_swap g (V := Y) (W := Z), inner_lie_swap g (V := Y) (W := X),
      inner_lie_swap g (V := X) (W := Z)]
    ring
  · have hX := hX.fieldDiffAt x
    have hY := hY.fieldDiffAt x
    refine eq_of_inner_eq g fun Z hZ => ?_
    rw [inner_sub_left', hD X Y Z x hX hY hZ, hD Y X Z x hY hX hZ, g.symm x _ (Z x)]
    unfold koszul
    rw [inner_fun_comm g Y X, inner_fun_comm g X Z, inner_fun_comm g Z Y,
      inner_lie_swap g (V := X) (W := Z), inner_lie_swap g (V := Y) (W := X),
      inner_lie_swap g (V := Y) (W := Z)]
    ring

end metric

end SmoothCAT
