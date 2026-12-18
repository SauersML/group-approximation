/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Lift
public import HenryConjecture641.StrictCat.CatMathlib
public import HenryConjecture641.StrictCat.Nu

/-!
# `νK` is free on its atoms

Two consequences of Steiner's Theorem 5.7 (arXiv:math/0403237). Every arrow of `νK` is built from
atoms (`gen_atoms`, the first part of his Theorem 5.6). And if in a category `D` without identities
an arrow `γ b` of the right dimension is chosen for every basis element `b`, in such a way that the
ends fit, then there is a functor from `νK` to `D` with these values on the atoms (`exists_functor`,
in substance his Theorem 6.1); by the first statement there is only one.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

open CategoryTheory

universe u

namespace InfCat

variable {X : Type u}

theorem gen_src {B : Type*} {C : InfCat X} {g : B → X} (n : ℕ)
    (h : ∀ b, C.Gen g (C.src n (g b))) {x : X} (hx : C.Gen g x) : C.Gen g (C.src n x) := by
  induction hx with
  | gen b => exact h b
  | @comp j y z x h' _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := h'
    rcases lt_trichotomy n j with hn | hn | hn
    · rw [← C.src_src_lt _ hn, C.src_comp, C.src_src_lt _ hn]
      exact ih
    · rw [hn, C.src_comp, ← hn]
      exact ih
    · obtain ⟨b, e⟩ := C.src_comp_gt y z a hn
      exact .comp ⟨b, e.symm⟩ ih ih'

theorem gen_tgt {B : Type*} {C : InfCat X} {g : B → X} (n : ℕ)
    (h : ∀ b, C.Gen g (C.tgt n (g b))) {x : X} (hx : C.Gen g x) : C.Gen g (C.tgt n x) := by
  induction hx with
  | gen b => exact h b
  | @comp j y z x h' _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := h'
    rcases lt_trichotomy n j with hn | hn | hn
    · rw [← C.tgt_tgt_lt _ hn, C.tgt_comp, C.tgt_tgt_lt _ hn]
      exact ih'
    · rw [hn, C.tgt_comp, ← hn]
      exact ih'
    · obtain ⟨b, e⟩ := C.tgt_comp_gt y z a hn
      exact .comp ⟨b, e.symm⟩ ih ih'

end InfCat

namespace DirCx

variable {K : DirCx}

theorem gen_of_above (hK : K.Good) {r : K.B → ℕ} (hr : K.IsOrder r) (s : ℕ) :
    ∀ c m, Above s c m → K.cat.Gen (atom hK) c := by
  induction s with
  | zero =>
    intro c m hA
    have h1 := c.aug true
    rw [Finset.sum_congr rfl fun a _ => hA.eq true a (Nat.zero_le _), comb_aug hK] at h1
    obtain ⟨b, rfl⟩ := eq_single_of_size h1
    have hcb : c = atom hK b := by
      ext e a
      exact (hA.eq e a (Nat.zero_le _)).trans (comb_single b e a)
    rw [hcb]
    exact .gen b
  | succ s ihs =>
    have main : ∀ k c m, Above (s + 1) c m → ∑ b, m b = k → K.cat.Gen (atom hK) c := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro c m hA hk
        by_cases h0 : m = 0
        · rw [h0] at hA
          obtain ⟨w, -, hA'⟩ := above_of_zero fun e a ha => hA.eq_zero e ha
          exact ihs c w hA'
        · obtain ⟨i, hi, hmin⟩ := exists_min r h0
          obtain ⟨m', rfl⟩ := exists_single_add hi
          rw [size_add, size_single] at hk
          by_cases h1 : m' = 0
          · rw [h1, add_zero] at hA
            have ha : s < K.dim i := hA.dim_le i (by
              rw [Pi.single_eq_same]
              exact one_ne_zero)
            obtain ⟨w, -, hA'⟩ := above_of_atom ha fun e b hb =>
              (hA.eq e b hb).trans (comb_single i e b)
            exact ihs c _ hA'
          · have h2 := size_pos h1
            have hd₁ : ∀ b, (Pi.single i 1 : K.B → ℕ) b ≠ 0 → s + 1 ≤ K.dim b := fun b hb =>
              hA.dim_le b fun h3 => hb (by
                rw [Pi.add_apply] at h3
                omega)
            have hd₂ : ∀ b, m' b ≠ 0 → s + 1 ≤ K.dim b := fun b hb =>
              hA.dim_le b fun h3 => hb (by
                rw [Pi.add_apply] at h3
                omega)
            obtain ⟨c₁, c₂, h, e, A₁, A₂⟩ := exists_cut hK hA
              (Cover.no_flow hr hd₁ hd₂ fun a b ha hb => by
                rw [eq_of_single_ne_zero ha]
                exact hmin b fun h3 => hb (by
                  rw [Pi.add_apply] at h3
                  omega))
            exact .comp (n := s) ⟨h, e⟩ (ihk 1 (by omega) c₁ _ A₁ (size_single i))
              (ihk _ (by omega) c₂ _ A₂ rfl)
    exact fun c m hA => main _ c m hA rfl

/-- **Steiner's Theorem 5.6**, first part: every arrow of `νK` is built from atoms. -/
theorem gen_atoms (hK : K.Good) (c : K.Cell) : K.cat.Gen (atom hK) c := by
  obtain ⟨r, hr⟩ := hK.order
  exact gen_of_above hK hr K.top c 0
    (above_zero fun _ a ha => absurd (dim_lt_top a) (not_lt.2 ha))

/-- Two functors on `νK` that agree on the atoms are equal. -/
theorem nu_hom_ext {hK : K.Good} {D : NUCat.{0}} {f g : K.nu hK ⟶ D}
    (h : ∀ b, f.toFun (atom hK b) = g.toFun (atom hK b)) : f = g := by
  refine NUCat.hom_ext fun (c : K.Cell) => ?_
  induction gen_atoms hK c with
  | gen b => exact h b
  | @comp n x y z h' _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := h'
    obtain ⟨a₁, e₁⟩ := f.map_comp n x y a
    obtain ⟨a₂, e₂⟩ := g.map_comp n x y a
    have h₁ : D.str.Is n (f.toFun x) (f.toFun y) (f.toFun (K.cat.comp n x y a)) := ⟨a₁, e₁.symm⟩
    have h₂ : D.str.Is n (g.toFun x) (g.toFun y) (g.toFun (K.cat.comp n x y a)) := ⟨a₂, e₂.symm⟩
    rw [ih, ih'] at h₁
    exact h₁.unique h₂

variable {D : NUCat.{0}}

/-- The pairs of an atom and the chosen arrow. -/
def graph (hK : K.Good) (γ : K.B → D.carrier) (b : K.B) : K.Cell × D.carrier := (atom hK b, γ b)

theorem exists_dim_of_gen (hK : K.Good) {γ : K.B → D.carrier}
    (hγ : ∀ b, D.str.HasDim (K.dim b) (γ b)) {p : K.Cell × D.carrier}
    (hp : (K.cat.prod D.str).Gen (graph hK γ) p) :
    ∃ n, K.cat.HasDim n p.1 ∧ D.str.HasDim n p.2 := by
  induction hp with
  | gen b => exact ⟨K.dim b, (isAtom_atom hK b).hasDim, hγ b⟩
  | comp h _ _ ih ih' =>
    obtain ⟨n, h1, h2⟩ := ih
    obtain ⟨m, h3, h4⟩ := ih'
    obtain ⟨⟨a, e⟩, ⟨a', e'⟩⟩ := InfCat.prod_is_iff.1 h
    refine ⟨max n m, ?_, ?_⟩
    · rw [← e]
      exact (nonUnital hK).comp_dim _ _ _ _ _ a h1 h3
    · rw [← e']
      exact D.nonUnital.comp_dim _ _ _ _ _ a' h2 h4

/-- The arrows built from the pairs lie over `νK` as Steiner's Theorem 5.7 wants it. -/
theorem cover_graph (hK : K.Good) {γ : K.B → D.carrier}
    (hγ : ∀ b, D.str.HasDim (K.dim b) (γ b))
    (hs : ∀ b n, n < K.dim b →
      (K.cat.prod D.str).Gen (graph hK γ) (K.cat.src n (atom hK b), D.str.src n (γ b)))
    (ht : ∀ b n, n < K.dim b →
      (K.cat.prod D.str).Gen (graph hK γ) (K.cat.tgt n (atom hK b), D.str.tgt n (γ b))) :
    Cover hK (K.cat.prod D.str) (graph hK γ) Prod.fst where
  src _ _ := rfl
  tgt _ _ := rfl
  comp h := (InfCat.prod_is_iff.1 h).1
  gen _ := rfl
  gen_src n _ hx := by
    refine InfCat.gen_src n (fun b => ?_) hx
    rcases Nat.lt_or_ge n (K.dim b) with hn | hn
    · exact hs b n hn
    · have h1 : (K.cat.prod D.str).src n (graph hK γ b) = graph hK γ b :=
        Prod.ext ((isAtom_atom hK b).hasDim.src_ge hn) ((hγ b).src_ge hn)
      rw [h1]
      exact .gen b
  gen_tgt n _ hx := by
    refine InfCat.gen_tgt n (fun b => ?_) hx
    rcases Nat.lt_or_ge n (K.dim b) with hn | hn
    · exact ht b n hn
    · have h1 : (K.cat.prod D.str).tgt n (graph hK γ b) = graph hK γ b :=
        Prod.ext ((isAtom_atom hK b).hasDim.tgt_ge hn) ((hγ b).tgt_ge hn)
      rw [h1]
      exact .gen b
  ident n p hp h0 := by
    obtain ⟨m, h1, h2⟩ := exists_dim_of_gen hK hγ hp
    have h3 : p.1.cut false n = p.1 := cut_eq_self_iff.2 h0
    have hm : m ≤ n := h1.le_of_src_eq h3
    exact ⟨Prod.ext (h1.src_ge hm) (h2.src_ge hm), Prod.ext (h1.tgt_ge hm) (h2.tgt_ge hm)⟩

/-- **`νK` is free on its atoms.** Arrows `γ b` of dimension `dim b` in a category without
identities, whose ends are built from the other `γ` in the way in which the ends of the atoms are
built from atoms, are the values of a functor. -/
theorem exists_functor (hK : K.Good) {γ : K.B → D.carrier}
    (hγ : ∀ b, D.str.HasDim (K.dim b) (γ b))
    (hs : ∀ b n, n < K.dim b →
      (K.cat.prod D.str).Gen (graph hK γ) (K.cat.src n (atom hK b), D.str.src n (γ b)))
    (ht : ∀ b n, n < K.dim b →
      (K.cat.prod D.str).Gen (graph hK γ) (K.cat.tgt n (atom hK b), D.str.tgt n (γ b))) :
    ∃ φ : K.nu hK ⟶ D, ∀ b, φ.toFun (atom hK b) = γ b := by
  have hC := cover_graph hK hγ hs ht
  have hex : ∀ c, ∃ p, ((K.cat.prod D.str).Gen (graph hK γ) p ∧ p.1 = c) ∧
      ∀ q, (K.cat.prod D.str).Gen (graph hK γ) q ∧ q.1 = c → q = p := fun c => hC.lifts c
  choose ψ hψ hu using hex
  have hpair : ∀ c, (K.cat.prod D.str).Gen (graph hK γ) (c, (ψ c).2) := by
    intro c
    have h1 : (c, (ψ c).2) = ψ c := Prod.ext (hψ c).2.symm rfl
    rw [h1]
    exact (hψ c).1
  have hval : ∀ c d, (K.cat.prod D.str).Gen (graph hK γ) (c, d) → (ψ c).2 = d := by
    intro c d hd
    exact (congrArg Prod.snd (hu c (c, d) ⟨hd, rfl⟩)).symm
  have hsrc : ∀ n c, (ψ (K.cat.src n c)).2 = D.str.src n (ψ c).2 :=
    fun n c => hval _ _ (hC.gen_src n _ (hpair c))
  have htgt : ∀ n c, (ψ (K.cat.tgt n c)).2 = D.str.tgt n (ψ c).2 :=
    fun n c => hval _ _ (hC.gen_tgt n _ (hpair c))
  have hcomp : ∀ n x y h, ∃ h', (ψ (K.cat.comp n x y h)).2 =
      D.str.comp n (ψ x).2 (ψ y).2 h' := by
    intro n x y h
    have h' : D.str.tgt n (ψ x).2 = D.str.src n (ψ y).2 := by
      rw [← htgt, h, hsrc]
    refine ⟨h', hval _ _ (.comp (n := n) ?_ (hpair x) (hpair y))⟩
    exact InfCat.prod_is_iff.2 ⟨⟨h, rfl⟩, ⟨h', rfl⟩⟩
  have hdim : ∀ n x, K.cat.HasDim n x → D.str.HasDim n (ψ x).2 := by
    intro n x hx
    obtain ⟨m, h1, h2⟩ := exists_dim_of_gen hK hγ (hpair x)
    rw [hx.unique h1]
    exact h2
  exact ⟨(⟨fun c => (ψ c).2, hsrc, htgt, hcomp, hdim⟩ : NUCat.Hom (K.nu hK) D),
    fun b => hval _ _ (.gen b)⟩

end DirCx

end HenryConjecture641.Lib
