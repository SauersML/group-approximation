import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Chain complexes with a basis, and the category of such a complex: the definitions

`InfCat` is S. Henry's list of axioms for a strict infinity-category (arXiv:1711.00744,
Definition 1.1.1; one-sorted, after R. Street). `DirCx` is a finite augmented directed complex with
a basis, `Cell` is an arrow of the category `νK`, both after R. Steiner, *Omega-categories and chain
complexes*, arXiv:math/0403237, Definitions 2.8 and 3.1. `Good` says that the basis is unital and
strongly loop-free (Definitions 3.4 and 3.6).

This file contains definitions only.
-/

set_option autoImplicit false

namespace Simpson

universe u

/-- Henry, 1711.00744, Definition 1.1.1, axiom by axiom. `src k`, `tgt k` are `pi_k^-`, `pi_k^+`,
and `comp n x y h` is `x #_n y`, which exists exactly if `pi_n^+ x = pi_n^- y`. -/
structure InfCat (X : Type u) where
  src : ℕ → X → X
  tgt : ℕ → X → X
  comp : (n : ℕ) → (x y : X) → tgt n x = src n y → X
  exists_dim : ∀ x, ∃ n, src n x = x ∧ tgt n x = x
  src_src_lt : ∀ {n m} x, n < m → src n (src m x) = src n x
  src_tgt_lt : ∀ {n m} x, n < m → src n (tgt m x) = src n x
  tgt_src_lt : ∀ {n m} x, n < m → tgt n (src m x) = tgt n x
  tgt_tgt_lt : ∀ {n m} x, n < m → tgt n (tgt m x) = tgt n x
  src_src_ge : ∀ {n m} x, m ≤ n → src n (src m x) = src m x
  src_tgt_ge : ∀ {n m} x, m ≤ n → src n (tgt m x) = tgt m x
  tgt_src_ge : ∀ {n m} x, m ≤ n → tgt n (src m x) = src m x
  tgt_tgt_ge : ∀ {n m} x, m ≤ n → tgt n (tgt m x) = tgt m x
  src_comp_self : ∀ n x (h : tgt n (src n x) = src n x), comp n (src n x) x h = x
  comp_tgt_self : ∀ n x (h : tgt n x = src n (tgt n x)), comp n x (tgt n x) h = x
  src_comp : ∀ n x y h, src n (comp n x y h) = src n x
  tgt_comp : ∀ n x y h, tgt n (comp n x y h) = tgt n y
  src_comp_gt : ∀ {n k} x y h, n < k → ∃ h', src k (comp n x y h) = comp n (src k x) (src k y) h'
  tgt_comp_gt : ∀ {n k} x y h, n < k → ∃ h', tgt k (comp n x y h) = comp n (tgt k x) (tgt k y) h'
  assoc : ∀ n x y z h₁ h₂, ∃ h₃ h₄, comp n x (comp n y z h₁) h₂ = comp n (comp n x y h₃) z h₄
  assoc' : ∀ n x y z h₃ h₄, ∃ h₁ h₂, comp n (comp n x y h₃) z h₄ = comp n x (comp n y z h₁) h₂
  interchange : ∀ {k n} x y z w h₁ h₂ h₃, k < n → ∃ h₄ h₅ h₆,
    comp k (comp n x y h₁) (comp n z w h₂) h₃ = comp n (comp k x z h₄) (comp k y w h₅) h₆

/-- `x` has dimension exactly `n`. -/
def InfCat.HasDim {X : Type u} (C : InfCat X) (n : ℕ) (x : X) : Prop :=
  C.src n x = x ∧ ∀ m < n, C.src m x ≠ x

/-- Henry, 1711.00744, A.5: the two additional axioms of a category without identities. -/
structure InfCat.NonUnital {X : Type u} (C : InfCat X) : Prop where
  src_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.src n x)
  tgt_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.tgt n x)
  comp_dim : ∀ k n m x y h, C.HasDim n x → C.HasDim m y → C.HasDim (max n m) (C.comp k x y h)

/-- A finite augmented directed complex with a basis. `bd true b a`, `bd false b a` say how often
`a` occurs in the target and in the source half of the boundary of `b`. -/
structure DirCx where
  B : Type
  [fin : Fintype B]
  [dec : DecidableEq B]
  dim : B → ℕ
  bd : Bool → B → B → ℕ
  bd_dim : ∀ e b a, bd e b a ≠ 0 → dim a + 1 = dim b
  bd_disj : ∀ b a, bd false b a = 0 ∨ bd true b a = 0
  bd_bd : ∀ c a, ∑ b, ((bd true c b : ℤ) - bd false c b) * ((bd true b a : ℤ) - bd false b a) = 0
  aug : ∀ b, dim b = 1 → ∑ a, bd true b a = ∑ a, bd false b a

attribute [instance] DirCx.fin DirCx.dec

namespace DirCx

variable (K : DirCx)

/-- The boundary, as an integer matrix. -/
def d (b a : K.B) : ℤ := (K.bd true b a : ℤ) - K.bd false b a

/-- The arrows of Steiner's category `νK` (Definition 2.8). `x false`, `x true` are the source
and the target halves in all dimensions at once. -/
@[ext] structure Cell where
  x : Bool → K.B → ℕ
  aug : ∀ e, ∑ b with K.dim b = 0, x e b = 1
  bdry : ∀ e a, ∑ b, (x e b : ℤ) * K.d b a = (x true a : ℤ) - x false a

/-- One step down: the source or the target half of the boundary of a chain (Definition 3.1). -/
def half (e : Bool) (c : K.B → ℕ) : K.B → ℕ := fun a =>
  (if e then ∑ b, (c b : ℤ) * K.d b a else -∑ b, (c b : ℤ) * K.d b a).toNat

/-- What we need of a complex: both halves of every boundary are there (no identities), the basis
is strongly loop-free (Definition 3.6, the order is given by the numbers `r`) and unital
(Definition 3.4). -/
structure Good : Prop where
  pos : ∀ e b, 0 < K.dim b → ∃ a, K.bd e b a ≠ 0
  order : ∃ r : K.B → ℕ, ∀ a b,
    (K.bd false b a ≠ 0 → r a < r b) ∧ (K.bd true b a ≠ 0 → r b < r a)
  unital : ∀ e b, ∑ a with K.dim a = 0, (K.half e)^[K.dim b] (Pi.single b 1) a = 1

end DirCx

end Simpson
