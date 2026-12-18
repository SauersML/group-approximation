/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Free
public import HenryConjecture641.StrictCat.Nu

/-!
# Pastings of globes

A shape in which every element has exactly one source and one target one dimension lower. Such a
finite globular set with a ranking is a good complex (`Glob.good`), and a functor out of it is the
same as a choice of arrows with fitting sources and targets (`Glob.exists_map`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

/-- A finite globular set. `f false b` and `f true b` are the source and the target of `b`; they
only matter for `0 < dim b`. The ranking `rk` excludes loops. -/
structure Glob where
  B : Type
  [fin : Fintype B]
  [dec : DecidableEq B]
  dim : B → ℕ
  f : Bool → B → B
  dim_f : ∀ e b, 0 < dim b → dim (f e b) + 1 = dim b
  ff : ∀ e b, 1 < dim b → f e (f true b) = f e (f false b)
  rk : B → ℕ
  rk_s : ∀ b, 0 < dim b → rk (f false b) < rk b
  rk_t : ∀ b, 0 < dim b → rk b < rk (f true b)

attribute [instance] Glob.fin Glob.dec

namespace Glob

variable (G : Glob)

/-! ## The complex -/

/-- The two halves of the boundary. -/
def bd1 (e : Bool) (b a : G.B) : ℕ := if 0 < G.dim b ∧ G.f e b = a then 1 else 0

theorem of_bd1 {e : Bool} {b a : G.B} (h : G.bd1 e b a ≠ 0) : 0 < G.dim b ∧ G.f e b = a :=
  Classical.byContradiction fun h' => h (ite_eq_right h')

theorem bd1_self {e : Bool} {b : G.B} (hb : 0 < G.dim b) : G.bd1 e b (G.f e b) = 1 :=
  ite_eq_left ⟨hb, rfl⟩

theorem bd1_ne {e : Bool} {b a : G.B} (h : a ≠ G.f e b) : G.bd1 e b a = 0 :=
  ite_eq_right fun h' => h h'.2.symm

theorem bd1_zero {e : Bool} {b a : G.B} (h : ¬ 0 < G.dim b) : G.bd1 e b a = 0 :=
  ite_eq_right fun h' => h h'.1

theorem bd1_disj (b a : G.B) : G.bd1 false b a = 0 ∨ G.bd1 true b a = 0 := by
  by_cases h : G.bd1 false b a = 0
  · exact Or.inl h
  · refine Or.inr (Classical.byContradiction fun h' => ?_)
    obtain ⟨hb, h₁⟩ := G.of_bd1 h
    obtain ⟨_, h₂⟩ := G.of_bd1 h'
    have h₃ := G.rk_s b hb
    have h₄ := G.rk_t b hb
    rw [h₁] at h₃
    rw [h₂] at h₄
    omega

theorem sum_bd1 (F : G.B → ℤ) {c : G.B} (hc : 0 < G.dim c) (e : Bool) :
    ∑ b, (G.bd1 e c b : ℤ) * F b = F (G.f e c) := by
  rw [Finset.sum_eq_single (G.f e c)]
  · rw [G.bd1_self hc, Nat.cast_one, one_mul]
  · intro b _ hb
    rw [G.bd1_ne hb, Nat.cast_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sum_bd1_sub (F : G.B → ℤ) {c : G.B} (hc : 0 < G.dim c) :
    ∑ b, ((G.bd1 true c b : ℤ) - G.bd1 false c b) * F b = F (G.f true c) - F (G.f false c) := by
  rw [← G.sum_bd1 F hc true, ← G.sum_bd1 F hc false, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => sub_mul _ _ _

theorem bd1_ff (e : Bool) {c : G.B} (hc : 0 < G.dim c) (a : G.B) :
    G.bd1 e (G.f true c) a = G.bd1 e (G.f false c) a := by
  have h₁ := G.dim_f true c hc
  have h₂ := G.dim_f false c hc
  by_cases h : 1 < G.dim c
  · have h₃ : 0 < G.dim (G.f true c) := by omega
    have h₄ : 0 < G.dim (G.f false c) := by omega
    by_cases ha : a = G.f e (G.f true c)
    · rw [ha, G.bd1_self h₃, G.ff e c h, G.bd1_self h₄]
    · rw [G.bd1_ne ha, G.bd1_ne (by rw [← G.ff e c h]; exact ha)]
  · rw [G.bd1_zero (by omega), G.bd1_zero (by omega)]

theorem bd1_bd1 (c a : G.B) : ∑ b, ((G.bd1 true c b : ℤ) - G.bd1 false c b) *
    ((G.bd1 true b a : ℤ) - G.bd1 false b a) = 0 := by
  by_cases hc : 0 < G.dim c
  · refine (G.sum_bd1_sub (fun b => (G.bd1 true b a : ℤ) - G.bd1 false b a) hc).trans ?_
    refine sub_eq_zero.2 ?_
    rw [G.bd1_ff true hc, G.bd1_ff false hc]
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [G.bd1_zero hc, G.bd1_zero hc, sub_self, zero_mul]

theorem sum_bd1_one {b : G.B} (hb : 0 < G.dim b) (e : Bool) : ∑ a, G.bd1 e b a = 1 := by
  rw [Finset.sum_eq_single (G.f e b)]
  · exact G.bd1_self hb
  · exact fun a _ ha => G.bd1_ne ha
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The complex of a globular set. -/
def cx : DirCx where
  B := G.B
  dim := G.dim
  bd := G.bd1
  bd_dim e b a h := by
    obtain ⟨hb, rfl⟩ := G.of_bd1 h
    exact G.dim_f e b hb
  bd_disj := G.bd1_disj
  bd_bd := G.bd1_bd1
  aug b hb := by
    have hb' : 0 < G.dim b := by omega
    exact (G.sum_bd1_one hb' true).trans (G.sum_bd1_one hb' false).symm

/-! ## Good -/

/-- A sum over the multiples of one basis element. -/
theorem sum_single {B : Type} [Fintype B] [DecidableEq B] (c : B) (F : B → ℤ) :
    ∑ b, ((Pi.single (M := fun _ : B => ℕ) c 1 b : ℕ) : ℤ) * F b = F c := by
  refine Eq.trans (Finset.sum_eq_single c (fun b _ hb => ?_) fun h => ?_) ?_
  · have h₁ : ((0 : ℕ) : ℤ) * F b = 0 := by rw [Nat.cast_zero, zero_mul]
    exact (congrArg (fun n : ℕ => (n : ℤ) * F b)
      (Pi.single_eq_of_ne (M := fun _ : B => ℕ) hb 1)).trans h₁
  · exact absurd (Finset.mem_univ c) h
  · have h₁ : ((1 : ℕ) : ℤ) * F c = F c := by rw [Nat.cast_one, one_mul]
    exact (congrArg (fun n : ℕ => (n : ℤ) * F c)
      (Pi.single_eq_same (M := fun _ : B => ℕ) c 1)).trans h₁

/-- One basis element, counted among those with a property that it has. -/
theorem sum_single_filter {B : Type} [Fintype B] [DecidableEq B] (P : B → Prop)
    [DecidablePred P] (c : B) (h : P c) :
    ∑ b with P b, Pi.single (M := fun _ : B => ℕ) c 1 b = 1 := by
  refine Eq.trans (Finset.sum_eq_single_of_mem c ?_ fun b _ hb => ?_) ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ c, h⟩
  · exact Pi.single_eq_of_ne (M := fun _ : B => ℕ) hb 1
  · exact Pi.single_eq_same (M := fun _ : B => ℕ) c 1

theorem half_single (e : Bool) {c : G.B} (hc : 0 < G.dim c) :
    G.cx.half e (Pi.single (M := fun _ : G.cx.B => ℕ) c 1) =
      Pi.single (M := fun _ : G.cx.B => ℕ) (G.f e c) 1 := by
  funext a
  have h₁ : ∑ b : G.cx.B, ((Pi.single (M := fun _ : G.cx.B => ℕ) c 1 b : ℕ) : ℤ) * G.cx.d b a =
      (G.bd1 true c a : ℤ) - G.bd1 false c a :=
    sum_single (B := G.cx.B) c fun b => G.cx.d b a
  have h₂ : Pi.single (M := fun _ : G.cx.B => ℕ) (G.f e c) 1 a = G.bd1 e c a := by
    by_cases h : a = G.f e c
    · rw [h, G.bd1_self hc]
      exact Pi.single_eq_same (M := fun _ : G.cx.B => ℕ) (G.f e c) 1
    · rw [G.bd1_ne h]
      exact Pi.single_eq_of_ne (M := fun _ : G.cx.B => ℕ) h 1
  have h₃ := G.bd1_disj c a
  rw [h₂]
  cases e
  · change (-∑ b : G.cx.B, ((Pi.single (M := fun _ : G.cx.B => ℕ) c 1 b : ℕ) : ℤ) *
      G.cx.d b a).toNat = _
    rw [h₁]
    omega
  · change (∑ b : G.cx.B, ((Pi.single (M := fun _ : G.cx.B => ℕ) c 1 b : ℕ) : ℤ) *
      G.cx.d b a).toNat = _
    rw [h₁]
    omega

theorem half_iterate (e : Bool) (b : G.B) (j : ℕ) (hj : j ≤ G.dim b) :
    (G.cx.half e)^[j] (Pi.single (M := fun _ : G.cx.B => ℕ) b 1) =
        Pi.single (M := fun _ : G.cx.B => ℕ) ((G.f e)^[j] b) 1 ∧
      G.dim ((G.f e)^[j] b) + j = G.dim b := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have hd : 0 < G.dim ((G.f e)^[j] b) := by omega
    have h₃ := G.dim_f e _ hd
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h₁, G.half_single e hd]
    exact ⟨rfl, by omega⟩

/-- A globular set with a ranking is a good complex. -/
theorem good : G.cx.Good where
  pos e b hb := ⟨G.f e b, by
    have h : G.bd1 e b (G.f e b) = 1 := G.bd1_self hb
    exact fun h' => one_ne_zero (h.symm.trans h')⟩
  order := by
    refine ⟨G.rk, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨hb, rfl⟩ := G.of_bd1 h
      exact G.rk_s b hb
    · obtain ⟨hb, rfl⟩ := G.of_bd1 h
      exact G.rk_t b hb
  unital e b := by
    obtain ⟨h₁, h₂⟩ := G.half_iterate e b (G.dim b) le_rfl
    have h₃ : G.dim ((G.f e)^[G.dim b] b) = 0 := by omega
    change ∑ a : G.cx.B with G.cx.dim a = 0, (G.cx.half e)^[G.dim b] _ a = 1
    rw [h₁]
    exact sum_single_filter (B := G.cx.B) (fun a => G.cx.dim a = 0)
      ((G.f e)^[G.dim b] b) h₃

/-! ## Functors -/

/-- The source and the target of an atom are atoms. -/
theorem atom_cut (e : Bool) {b : G.B} (hb : 0 < G.dim b) :
    (DirCx.atom G.good b).cut e (G.dim b - 1) = DirCx.atom G.good (G.f e b) := by
  have hf := G.dim_f e b hb
  refine DirCx.IsAtom.eq_atom ⟨fun e' a h => ?_, fun e' a h => ?_, fun a h => ?_⟩ G.good
  · have h₁ : G.dim (G.f e b) < G.dim a := h
    have h₂ : ¬ G.cx.dim a < G.dim b - 1 := show ¬ G.dim a < G.dim b - 1 by omega
    have h₃ : ¬ G.cx.dim a = G.dim b - 1 := show ¬ G.dim a = G.dim b - 1 by omega
    exact (ite_eq_right h₂).trans (ite_eq_right h₃)
  · have h₁ : G.dim a = G.dim (G.f e b) := h
    have h₂ : ¬ G.cx.dim a < G.dim b - 1 := show ¬ G.dim a < G.dim b - 1 by omega
    have h₃ : G.cx.dim a = G.dim b - 1 := show G.dim a = G.dim b - 1 by omega
    have h₄ : G.cx.dim b = G.cx.dim a + 1 := show G.dim b = G.dim a + 1 by omega
    refine ((ite_eq_right h₂).trans (ite_eq_left h₃)).trans ?_
    change G.cx.atomX b e a = _
    rw [DirCx.atomX_low e h₄]
    have h₅ : G.cx.low b e 1 = Pi.single (M := fun _ : G.cx.B => ℕ) (G.f e b) 1 :=
      G.half_single e hb
    rw [h₅]
    exact Pi.single_apply (M := ℕ) (G.f e b : G.cx.B) 1 a
  · have h₁ : G.dim a < G.dim (G.f e b) := h
    have h₂ : G.cx.dim a < G.dim b - 1 := show G.dim a < G.dim b - 1 by omega
    have h₃ : G.cx.dim a < G.cx.dim b := show G.dim a < G.dim b by omega
    rcases DirCx.atomX_disj h₃ with h₄ | h₄
    · exact Or.inr ((ite_eq_left h₂).trans h₄)
    · exact Or.inl ((ite_eq_left h₂).trans h₄)

variable {G} {D : NUCat.{0}} {γ : G.B → D.carrier}

/-- The ends of an atom and of the chosen arrow correspond, in all dimensions. -/
theorem gen_cut (hs : ∀ b, 0 < G.dim b → D.str.src (G.dim b - 1) (γ b) = γ (G.f false b))
    (ht : ∀ b, 0 < G.dim b → D.str.tgt (G.dim b - 1) (γ b) = γ (G.f true b)) (n j : ℕ) :
    ∀ b : G.B, G.dim b = n + 1 + j →
      (G.cx.cat.prod D.str).Gen (DirCx.graph G.good γ)
          ((DirCx.atom G.good b).cut false n, D.str.src n (γ b)) ∧
        (G.cx.cat.prod D.str).Gen (DirCx.graph G.good γ)
          ((DirCx.atom G.good b).cut true n, D.str.tgt n (γ b)) := by
  induction j with
  | zero =>
    intro b hb
    have h₀ : 0 < G.dim b := by omega
    have hn : n = G.dim b - 1 := by omega
    rw [hn, G.atom_cut false h₀, G.atom_cut true h₀, hs b h₀, ht b h₀]
    exact ⟨InfCat.Gen.gen (g := DirCx.graph G.good γ) (G.f false b),
      InfCat.Gen.gen (g := DirCx.graph G.good γ) (G.f true b)⟩
  | succ j ih =>
    intro b hb
    have h₀ : 0 < G.dim b := by omega
    have hn : n < G.dim b - 1 := by omega
    have d₁ := G.dim_f false b h₀
    have d₂ := G.dim_f true b h₀
    have s₁ : (DirCx.atom G.good b).cut false n =
        (DirCx.atom G.good (G.f false b)).cut false n := by
      rw [← G.atom_cut false h₀]
      exact (G.cx.cat.src_src_lt (DirCx.atom G.good b) hn).symm
    have t₁ : (DirCx.atom G.good b).cut true n = (DirCx.atom G.good (G.f true b)).cut true n := by
      rw [← G.atom_cut true h₀]
      exact (G.cx.cat.tgt_tgt_lt (DirCx.atom G.good b) hn).symm
    have s₂ : D.str.src n (γ b) = D.str.src n (γ (G.f false b)) := by
      rw [← hs b h₀, D.str.src_src_lt (γ b) hn]
    have t₂ : D.str.tgt n (γ b) = D.str.tgt n (γ (G.f true b)) := by
      rw [← ht b h₀, D.str.tgt_tgt_lt (γ b) hn]
    rw [s₁, t₁, s₂, t₂]
    exact ⟨(ih (G.f false b) (by omega)).1, (ih (G.f true b) (by omega)).2⟩

/-- **Functors out of a pasting of globes** are choices of arrows with fitting ends. -/
theorem exists_map (hd : ∀ b, D.str.HasDim (G.dim b) (γ b))
    (hs : ∀ b, 0 < G.dim b → D.str.src (G.dim b - 1) (γ b) = γ (G.f false b))
    (ht : ∀ b, 0 < G.dim b → D.str.tgt (G.dim b - 1) (γ b) = γ (G.f true b)) :
    ∃ φ : G.cx.nu G.good ⟶ D, ∀ b, φ.toFun (DirCx.atom G.good b) = γ b := by
  have h (b : G.B) (n : ℕ) (hn : n < G.dim b) := gen_cut hs ht n (G.dim b - (n + 1)) b (by omega)
  exact DirCx.exists_functor G.good hd (fun b n hn => (h b n hn).1) fun b n hn => (h b n hn).2

end Glob

end HenryConjecture641.Lib
