/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.FPGroup
public import BieriCentre.ListComplex

/-!
# A criterion for type `FP_n` with good lists

A group `G` acts on a set `V`, and some finite lists in `V` are called good; parts and images of
good lists are good. Suppose for any finitely many good lists there is one element that can be put
before all of them, that `G` has one orbit on the good lists with `i + 1` members, for `i ≤ n`, and
that the pointwise stabilizer of one such list is of type `FP_{n-i}`. Then `G` is of type `FP_n`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp ListComplex

variable {G V : Type} [Group G]

/-- The pointwise stabilizer of a list. -/
def fixList (ρ : G →* Equiv.Perm V) (l : List V) : Subgroup G where
  carrier := {g | ∀ v ∈ l, ρ g v = v}
  one_mem' := fun v _ => by rw [map_one, Equiv.Perm.one_apply]
  mul_mem' := by
    intro g h hg hh v hv
    rw [map_mul, Equiv.Perm.mul_apply, hh v hv, hg v hv]
  inv_mem' := by
    intro g hg v hv
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
    exact (hg v hv).symm

/-- The good lists with `i + 1` members. -/
def GoodList (Good : List V → Prop) (i : ℕ) : Type := {l : List V // Good l ∧ l.length = i + 1}

variable {Good : List V → Prop}

/-- Chains of good lists as chains of lists. -/
noncomputable def emb (Good : List V → Prop) (i : ℕ) : (GoodList Good i →₀ ℤ) →+ (List V →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom Subtype.val

lemma emb_single {i : ℕ} (x : GoodList Good i) (m : ℤ) :
    emb Good i (single x m) = single x.1 m := Finsupp.mapDomain_single

lemma emb_injective (i : ℕ) : Function.Injective (emb Good i) :=
  Finsupp.mapDomain_injective Subtype.val_injective

lemma emb_mem {i : ℕ} (z : GoodList Good i →₀ ℤ) : emb Good i z ∈ chains Good (i + 1) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single x m => rw [emb_single]; exact Finsupp.single_mem_supported ℤ m x.2

lemma exists_emb {i : ℕ} {z : List V →₀ ℤ} (hz : z ∈ chains Good (i + 1)) :
    ∃ c, emb Good i c = z := by
  have h1 : z ∈ (emb Good i).range := by
    have h2 : ∑ l ∈ z.support, single l (z l) = z := Finsupp.sum_single z
    rw [← h2]
    refine AddSubgroup.sum_mem _ fun l hl => ?_
    exact ⟨single ⟨l, mem_chains.1 hz l hl⟩ (z l), emb_single _ _⟩
  exact h1

/-- The boundary of a chain of lists with one member. -/
lemma bd_emb_zero (z : GoodList Good 0 →₀ ℤ) : bd (emb Good 0 z) = single [] (aug _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, single_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, single_add]
  | single x m =>
    have key : ∀ l : List V, l.length = 0 + 1 → bd (single l m) = single [] m := by
      intro l h
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 h
      rw [bd_single, bdList, bdList, map_zero, sub_zero, smul_single, smul_eq_mul, mul_one]
    rw [emb_single, aug_single]
    exact key x.1 x.2.2

/-- **The criterion.** -/
theorem GroupFP.of_good_lists (ρ : G →* Equiv.Perm V)
    (hsub : ∀ l l' : List V, l'.Sublist l → Good l → Good l')
    (hcone : ∀ s : Finset (List V), (∀ l ∈ s, Good l) → ∃ v : V, ∀ l ∈ s, Good (v :: l))
    (hinv : ∀ (g : G) (l : List V), Good l → Good (l.map (ρ g))) (n : ℕ)
    (horb : ∀ i ≤ n, ∃ l₀ : List V, Good l₀ ∧ l₀.length = i + 1 ∧
      (∀ l, Good l → l.length = i + 1 → ∃ g : G, l₀.map (ρ g) = l) ∧
      GroupFP (n - i) (fixList ρ l₀)) : GroupFP n G := by
  classical
  letI act : ∀ i, MulAction G (GoodList Good i) := fun i =>
    { smul := fun g x => ⟨x.1.map (ρ g), hinv g _ x.2.1, by rw [List.length_map, x.2.2]⟩
      one_smul := fun x => Subtype.ext (by
        change x.1.map (ρ 1) = x.1
        rw [map_one]
        exact List.map_id _)
      mul_smul := fun g h x => Subtype.ext (by
        change x.1.map (ρ (g * h)) = (x.1.map (ρ h)).map (ρ g)
        rw [map_mul, List.map_map]
        rfl) }
  have hact : ∀ i (g : G) (x : GoodList Good i), (g • x).1 = x.1.map (ρ g) := fun _ _ _ => rfl
  -- the boundary
  have hd : ∀ i (c : GoodList Good (i + 1) →₀ ℤ), ∃ c', emb Good i c' = bd (emb Good (i + 1) c) :=
    fun i c => exists_emb (bd_mem_chains hsub (emb_mem c))
  choose d₀ hd₀ using hd
  let d : ∀ i, (GoodList Good (i + 1) →₀ ℤ) →+ (GoodList Good i →₀ ℤ) := fun i =>
    AddMonoidHom.mk' (d₀ i) fun a b => emb_injective i (by
      rw [map_add, hd₀, hd₀, hd₀, map_add, map_add])
  have hdd : ∀ i c, emb Good i (d i c) = bd (emb Good (i + 1) c) := hd₀
  have hemb : ∀ i (g : G) (c : GoodList Good i →₀ ℤ),
      emb Good i (c.mapDomain (g • ·)) = mapCh (ρ g) (emb Good i c) := by
    intro i g c
    induction c using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
    | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, hx, hy, map_add, map_add]
    | single x m => rw [Finsupp.mapDomain_single, emb_single, emb_single, mapCh_single, hact]
  have hbij : ∀ (i : ℕ) (z : List V →₀ ℤ), z ∈ chains Good (i + 1) → bd z = 0 →
      ∃ c : GoodList Good (i + 1) →₀ ℤ, bd (emb Good (i + 1) c) = z := by
    intro i z hz h0
    obtain ⟨w, hw, h1⟩ := exists_bd_eq_of_cone hcone hz h0
    obtain ⟨c, rfl⟩ := exists_emb hw
    exact ⟨c, h1⟩
  refine GroupFP.of_exact n (GoodList Good) (fun i hi => ?_) (fun i hi x => ?_) d
    (fun i g c => ?_) ?_ (fun c => ?_) (fun i c => ?_) (fun _ z hz => ?_) (fun i _ z hz => ?_)
  · -- one orbit
    obtain ⟨l₀, h1, h2, h3, _⟩ := horb i hi
    have hs : Subsingleton (MulAction.orbitRel.Quotient G (GoodList Good i)) := by
      refine ⟨fun a b => ?_⟩
      have key : ∀ y : GoodList Good i,
          (Quotient.mk'' y : MulAction.orbitRel.Quotient G (GoodList Good i)) =
            Quotient.mk'' ⟨l₀, h1, h2⟩ := by
        intro y
        obtain ⟨g, hg⟩ := h3 y.1 y.2.1 y.2.2
        exact Quotient.sound' ⟨g, Subtype.ext hg⟩
      induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      exact (key _).trans (key _).symm
    infer_instance
  · -- stabilizers
    obtain ⟨l₀, h1, h2, h3, h4⟩ := horb i hi
    obtain ⟨g, hg⟩ := h3 x.1 x.2.1 x.2.2
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : GoodList Good i, x₀.1 = l₀ := ⟨⟨l₀, h1, h2⟩, rfl⟩
    have h5 : g • x₀ = x := Subtype.ext (by
      rw [hact, hx₀]
      exact hg)
    have h6 : MulAction.stabilizer G x₀ = fixList ρ l₀ := by
      ext k
      rw [MulAction.mem_stabilizer_iff]
      constructor
      · intro hk
        change ∀ v ∈ l₀, ρ k v = v
        intro v hv
        have h7 : l₀.map (ρ k) = l₀.map id := by
          have h8 : (k • x₀).1 = x₀.1 := congrArg (fun y : GoodList Good i => y.1) hk
          rw [hact, hx₀] at h8
          rw [List.map_id, h8]
        exact List.map_inj_left.1 h7 v hv
      · intro hk
        refine Subtype.ext ?_
        rw [hact, hx₀]
        conv_rhs => rw [← List.map_id l₀]
        exact List.map_congr_left fun v hv => hk v hv
    have h7 : (MulAction.orbitRel G (GoodList Good i)) x x₀ := ⟨g, h5⟩
    refine GroupFP.of_mulEquiv (MulAction.stabilizerEquivStabilizerOfOrbitRel h7) ?_
    rw [h6]
    exact h4
  · -- the boundary is equivariant
    apply emb_injective i
    rw [hdd, hemb, hemb, hdd, mapCh_bd]
  · obtain ⟨l₀, h1, h2, _⟩ := horb 0 (Nat.zero_le n)
    exact ⟨⟨l₀, h1, h2⟩⟩
  · have h1 := bd_emb_zero (d 0 c)
    rw [hdd, bd_bd] at h1
    exact Finsupp.single_eq_zero.1 h1.symm
  · apply emb_injective i
    rw [hdd, hdd, bd_bd, map_zero]
  · obtain ⟨c, hc⟩ := hbij 0 (emb Good 0 z) (emb_mem z) (by rw [bd_emb_zero, hz, single_zero])
    exact ⟨c, emb_injective 0 ((hdd 0 c).trans hc)⟩
  · obtain ⟨c, hc⟩ := hbij (i + 1) (emb Good (i + 1) z) (emb_mem z)
      (by rw [← hdd, hz, map_zero])
    exact ⟨c, emb_injective (i + 1) ((hdd (i + 1) c).trans hc)⟩

end BieriCentre
