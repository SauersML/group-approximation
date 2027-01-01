/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HotelSignLinearModels.Defs
public import HotelSignLinearModels.Ranks
public import HotelSignLinearModels.TenLetters

/-!
# The proof

The relations are those of `Ten.relator` for one room. So the group has the structure `ManyRooms`,
and its sign is not `1`. For a representation of the free group, the program `s` in one room alone
fixes what all programs fix, and it is a conjugate `t s t⁻¹`. So `t` almost keeps the common fixed
space `F` of the programs. The switch `x` of another room then keeps `F`, the check `z` of that room
fixes `F`, and `z x = c x z`.
-/

@[expose] public section

set_option autoImplicit false

namespace HotelSignLinearModels

open HotelGroupNotHyperlinear HotelGroupNotHyperlinear.Proof
open HotelGroupNotHyperlinear.Proof.Silent
open Module

open Unseen (Seven)

open Thirteen (Extra)

/-- The number of a letter. -/
def idx : Ten.Letter → Fin 10
  | .inl .f => 0
  | .inl .f' => 1
  | .inl .ι => 2
  | .inl .fPlus => 3
  | .inl .f'Plus => 4
  | .inl .ιPlus => 5
  | .inl .zPlus => 6
  | .inr .σ => 7
  | .inr .p => 8
  | .inr .x => 9

/-- The letter with a number. -/
def unidx : Fin 10 → Ten.Letter :=
  ![.inl .f, .inl .f', .inl .ι, .inl .fPlus, .inl .f'Plus, .inl .ιPlus, .inl .zPlus,
    .inr .σ, .inr .p, .inr .x]

/-- The number of a program. -/
def num : Seven → Fin 7
  | .f => 0
  | .f' => 1
  | .ι => 2
  | .fPlus => 3
  | .f'Plus => 4
  | .ιPlus => 5
  | .zPlus => 6

/-- The program with a number. -/
def unnum : Fin 7 → Seven := ![.f, .f', .ι, .fPlus, .f'Plus, .ιPlus, .zPlus]

theorem idx_unidx (k : Fin 10) : idx (unidx k) = k := by
  fin_cases k <;> rfl

theorem num_unnum (k : Fin 7) : num (unnum k) = k := by
  fin_cases k <;> rfl

/-- The letters in the free group. -/
def a0 (l : Ten.Letter) : FreeGroup (Fin 10) := gen (idx l)

theorem prog_word (i : Seven) : a0 (.inl i) = prog (num i) := by cases i <;> rfl

theorem plus_word (i : Seven) : Ten.plusOf a0 i = plusWord (num i) := by cases i <;> rfl

theorem along_word (k : ℕ) (u : FreeGroup (Fin 10)) : Ten.along a0 k u = along k u := rfl

theorem only_word (u : FreeGroup (Fin 10)) : Ten.onlyOf a0 u = only u := rfl

theorem store_word (i : Seven) : Ten.storeOf a0 i = store (num i) := by cases i <;> rfl

theorem sign_word : Ten.signOf a0 = sign := rfl

theorem rule_mem (r : Ten.Rule 1) : Ten.relator a0 r ∈ relations := by
  simp only [relations, List.mem_append]
  cases r with
  | square l =>
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (List.mem_map.2 ⟨idx l, List.mem_finRange _, rfl⟩)))))
  | store i j =>
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_flatMap.2 ⟨num i, List.mem_finRange _,
        List.mem_map.2 ⟨num j, List.mem_finRange _, ?_⟩⟩)))))
    simp only [Ten.relator, store_word, prog_word]
  | copy i =>
    refine Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨num i, List.mem_finRange _, ?_⟩))))
    simp only [Ten.relator, store_word, plus_word, only_word]
    rfl
  | far k i =>
    refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨k, List.mem_finRange _,
      List.mem_map.2 ⟨num i, List.mem_finRange _, ?_⟩⟩)))
    simp only [Ten.relator, plus_word, along_word]
    rfl
  | lamp i =>
    refine Or.inl (Or.inr (List.mem_map.2 ⟨num i, List.mem_finRange _, ?_⟩))
    simp only [Ten.relator, prog_word]
    rfl
  | mirror => exact Or.inr (List.mem_cons_self ..)
  | signSwap => exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | signStore =>
    exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem mem_rule (w : FreeGroup (Fin 10)) (hw : w ∈ relations) :
    ∃ r : Ten.Rule 1, Ten.relator a0 r = w := by
  simp only [relations, List.mem_append] at hw
  rcases hw with ((((hw | hw) | hw) | hw) | hw) | hw
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨.square (unidx l), by simp only [Ten.relator, a0, idx_unidx]⟩
  · obtain ⟨i, -, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨.store (unnum i) (unnum j), by simp only [Ten.relator, store_word, prog_word, num_unnum]⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
    refine ⟨.copy (unnum i), ?_⟩
    simp only [Ten.relator, store_word, plus_word, only_word, num_unnum]
    rfl
  · obtain ⟨k, -, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
    refine ⟨.far k (unnum i), ?_⟩
    simp only [Ten.relator, plus_word, along_word, num_unnum]
    rfl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
    refine ⟨.lamp (unnum i), ?_⟩
    simp only [Ten.relator, prog_word, num_unnum]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨.mirror, rfl⟩
    · exact ⟨.signSwap, rfl⟩
    · exact ⟨.signStore, rfl⟩

/-- The sign is not `1` in the group with these relations. -/
theorem sign_notMem : sign ∉ Subgroup.normalClosure {r | r ∈ relations} := by
  intro hs
  let ψ : FreeGroup (Fin 10) →* Ten.TenGroup 1 :=
    FreeGroup.lift fun k => Ten.letter 1 (unidx k)
  have hψ : (fun l => ψ (a0 l)) = Ten.letter 1 := by
    funext l
    have h : unidx (idx l) = l := by
      rcases l with i | e
      · cases i <;> rfl
      · cases e <;> rfl
    simp only [ψ, a0, gen, FreeGroup.lift_apply_of, h]
  have hR : Subgroup.normalClosure {r | r ∈ relations} ≤ ψ.ker := by
    refine Subgroup.normalClosure_le_normal fun w hw => ?_
    obtain ⟨r, rfl⟩ := mem_rule w hw
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Ten.map_relator, hψ]
    exact Ten.relator_letter r
  have h1 : ψ sign = 1 := hR hs
  rw [← sign_word, Ten.map_signOf, hψ] at h1
  exact Ten.tenRooms_c_ne_one 1 h1

/-- The group. -/
abbrev Grp : Type := PresentedGroup {r : FreeGroup (Fin 10) | r ∈ relations}

/-- A word as an element of the group. -/
abbrev φ : FreeGroup (Fin 10) →* Grp := PresentedGroup.mk _

theorem consequence {w w' : FreeGroup (Fin 10)} (h : φ w = φ w') :
    w * w'⁻¹ ∈ Subgroup.normalClosure {r | r ∈ relations} := by
  have h1 : φ (w * w'⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  exact (QuotientGroup.eq_one_iff _).1 h1

/-- The program `i` in the room next to the first one. -/
def q (i : Fin 7) : FreeGroup (Fin 10) := along 1 (plusWord i) * along 2 (plusWord i)

/-- The move from the room `*` to that room. -/
def t : FreeGroup (Fin 10) := along 1 (gen 8) * gen 7

/-- The switch of a lamp in another room. -/
def xw : FreeGroup (Fin 10) := gen 8 * gen 9 * gen 8

/-- The check of that room, a word in the programs. -/
def zw : FreeGroup (Fin 10) := only (plusWord 6)

/-- The four identities that the proof uses, as consequences of the relations. -/
theorem identities :
    (∀ i, q i * (t * prog i * t⁻¹)⁻¹ ∈ Subgroup.normalClosure {r | r ∈ relations}) ∧
    (∀ i, q i * xw * (xw * q i)⁻¹ ∈ Subgroup.normalClosure {r | r ∈ relations}) ∧
    zw * xw * (sign * (xw * zw))⁻¹ ∈ Subgroup.normalClosure {r | r ∈ relations} ∧
    sign * xw * (xw * sign)⁻¹ ∈ Subgroup.normalClosure {r | r ∈ relations} := by
  let a : Ten.Letter → Grp := fun l => φ (a0 l)
  have h : ∀ r : Ten.Rule 1, Ten.relator a r = 1 := fun r =>
    (Ten.map_relator a0 φ r).symm.trans (PresentedGroup.one_of_mem (rule_mem r))
  have ha : Subgroup.closure (Set.range a) = ⊤ := by
    have e : Set.range a = Set.range (PresentedGroup.of (rels := {r | r ∈ relations})) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨l, rfl⟩
        exact ⟨idx l, rfl⟩
      · rintro _ ⟨k, rfl⟩
        exact ⟨unidx k, by simp only [a, a0, idx_unidx]; rfl⟩
    rw [e]
    exact PresentedGroup.closure_range_of _
  let R := Ten.manyRooms (n := 1) h ha
  have hq : ∀ i : Seven, φ (q (num i)) = R.corr 1 i * R.corr 2 i := by
    intro i
    show φ (q (num i)) = Ten.along a 1 (Ten.plusOf a i) * Ten.along a 2 (Ten.plusOf a i)
    rw [q, ← plus_word, ← along_word, ← along_word, map_mul, Ten.map_along, Ten.map_along,
      Ten.map_plusOf]
  have hcopy : ∀ i : Seven, φ (q (num i)) = Unseen.copyBy R.σ (R.p 0) (R.s i) := fun i =>
    (hq i).trans (R.corr_mul 0 i)
  have hx : φ xw = R.x := by
    show φ xw = a (.inr .p) * a (.inr .x) * a (.inr .p)
    simp only [xw, map_mul]
    rfl
  have hz : φ zw = R.z := by
    show φ zw = a (.inr .p) * Ten.storeOf a .zPlus * a (.inr .p)
    rw [← Ten.only_eq h .zPlus]
    have e : zw = Ten.onlyOf a0 (Ten.plusOf a0 .zPlus) := by
      rw [only_word, plus_word]
      rfl
    rw [e, Ten.map_onlyOf, Ten.map_plusOf]
  have hc : φ sign = R.c := by
    show φ sign = Ten.signOf a
    rw [← sign_word, Ten.map_signOf]
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, num j = i := ⟨unnum i, num_unnum i⟩
    refine consequence ?_
    rw [hcopy j]
    have hp : φ (along 1 (gen 8)) = R.p 0 := by
      show φ (along 1 (gen 8)) = Ten.along a 1 (a (.inr .p))
      rw [← along_word, Ten.map_along]
      rfl
    have hs : φ (prog (num j)) = R.s j := by
      rw [← prog_word]
      rfl
    have hσ : φ (gen 7) = R.σ := rfl
    rw [map_mul, map_mul, map_inv, t, map_mul, hp, hs, hσ, mul_inv_rev,
      inv_eq_of_mul_eq_one_left R.σ_sq, inv_eq_of_mul_eq_one_left (R.p_sq 0), Unseen.copyBy]
    simp only [mul_assoc]
  · obtain ⟨j, rfl⟩ : ∃ j, num j = i := ⟨unnum i, num_unnum i⟩
    refine consequence ?_
    rw [map_mul, map_mul, hx, hcopy j]
    exact (R.room_comm_x 0 j).eq
  · refine consequence ?_
    rw [map_mul, map_mul, map_mul, hx, hz, hc]
    exact R.notice
  · refine consequence ?_
    rw [map_mul, map_mul, hx, hc]
    exact (R.c_comm R.x).eq

/-- The words in the programs. -/
def programs : Subgroup (FreeGroup (Fin 10)) := Subgroup.closure (Set.range prog)

theorem prog_mem (i : Fin 7) : prog i ∈ programs := Subgroup.subset_closure ⟨i, rfl⟩

theorem step_mem : step ∈ programs := mul_mem (prog_mem 1) (prog_mem 0)

theorem fold_mem {u : FreeGroup (Fin 10)} (h : u ∈ programs) : fold u ∈ programs :=
  mul_mem (mul_mem (mul_mem (mul_mem (prog_mem 2) (prog_mem 0)) h) (prog_mem 0)) (prog_mem 2)

theorem plus_mem (i : Fin 7) : plusWord i ∈ programs := by
  fin_cases i
  · exact prog_mem 3
  · exact prog_mem 4
  · exact prog_mem 5
  · exact fold_mem (prog_mem 3)
  · exact fold_mem (prog_mem 4)
  · exact fold_mem (prog_mem 5)
  · exact fold_mem (prog_mem 6)

theorem along_mem (k : ℕ) {u : FreeGroup (Fin 10)} (h : u ∈ programs) : along k u ∈ programs :=
  mul_mem (mul_mem (pow_mem step_mem k) h) (inv_mem (pow_mem step_mem k))

theorem q_mem (i : Fin 7) : q i ∈ programs :=
  mul_mem (along_mem 1 (plus_mem i)) (along_mem 2 (plus_mem i))

theorem zw_mem : zw ∈ programs := mul_mem (plus_mem 6) (along_mem 1 (plus_mem 6))

section Count

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ρ : FreeGroup (Fin 10) →* End K V)

theorem act (u v : FreeGroup (Fin 10)) (y : V) : ρ (u * v) y = ρ u (ρ v y) := by
  rw [map_mul, End.mul_apply]

theorem act_inv (u : FreeGroup (Fin 10)) (y : V) : ρ u⁻¹ (ρ u y) = y := by
  rw [← act, inv_mul_cancel, map_one, End.one_apply]

theorem act_inv' (u : FreeGroup (Fin 10)) (y : V) : ρ u (ρ u⁻¹ y) = y := by
  rw [← act, mul_inv_cancel, map_one, End.one_apply]

theorem mem_fix (a : End K V) (v : V) : v ∈ LinearMap.ker (a - 1) ↔ a v = v := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, sub_eq_zero]

/-- The vectors that the programs fix. -/
def fixed : Submodule K V := ⨅ i, LinearMap.ker (ρ (prog i) - 1)

theorem mem_fixed (v : V) : v ∈ fixed ρ ↔ ∀ i, ρ (prog i) v = v := by
  simp only [fixed, Submodule.mem_iInf, mem_fix]

theorem programs_fix {w : FreeGroup (Fin 10)} (hw : w ∈ programs) {v : V} (hv : v ∈ fixed ρ) :
    ρ w v = v := by
  let H : Subgroup (FreeGroup (Fin 10)) :=
    { carrier := {u | ρ u v = v}
      one_mem' := show ρ 1 v = v by rw [map_one, End.one_apply]
      mul_mem' := fun {b c} (hb : ρ b v = v) (hc : ρ c v = v) =>
        show ρ (b * c) v = v by rw [act, hc, hb]
      inv_mem' := fun {b} (hb : ρ b v = v) => show ρ b⁻¹ v = v by
        conv_lhs => rw [← hb]
        exact act_inv ρ b v }
  have h : programs ≤ H := by
    rw [programs, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_fixed ρ v).1 hv i
  exact h hw

/-- The sum of the ranks that the relations break. -/
noncomputable def defect : ℕ := (relations.map fun r => broken (ρ r)).sum

theorem sum_broken (f : Fin 7 → FreeGroup (Fin 10)) (N : Fin 7 → ℕ)
    (hN : ∀ i, broken (ρ (f i)) ≤ N i * defect ρ) (g : End K V) :
    (((List.finRange 7).map fun i => (ρ (f i), g)).map fun p => broken p.1).sum
      ≤ (∑ i, N i) * defect ρ := by
  rw [List.map_map, Finset.sum_mul, ← Fin.sum_univ_def]
  exact Finset.sum_le_sum fun i _ => hN i

theorem count (N1 N2 : Fin 7 → ℕ) (N3 N4 : ℕ)
    (h1 : ∀ i, broken (ρ (q i * (t * prog i * t⁻¹)⁻¹)) ≤ N1 i * defect ρ)
    (h2 : ∀ i, broken (ρ (q i * xw * (xw * q i)⁻¹)) ≤ N2 i * defect ρ)
    (h3 : broken (ρ (zw * xw * (sign * (xw * zw))⁻¹)) ≤ N3 * defect ρ)
    (h4 : broken (ρ (sign * xw * (xw * sign)⁻¹)) ≤ N4 * defect ρ) :
    finrank K (fixed ρ) ≤ finrank K ↥(fixed ρ ⊓ LinearMap.ker (ρ sign - 1)) +
      ((∑ i, N1 i) + (∑ i, N2 i) + N3 + N4) * defect ρ := by
  let F' : Submodule K V := ⨅ i, LinearMap.ker (ρ (q i) - 1)
  have hF' : ∀ v : V, v ∈ F' ↔ ∀ i, ρ (q i) v = v := fun v => by
    simp only [F', Submodule.mem_iInf, mem_fix]
  have hFF : fixed ρ ≤ F' := fun v hv => (hF' v).2 fun i => programs_fix ρ (q_mem i) hv
  have dF' : finrank K F' ≤ finrank K (fixed ρ) + (∑ i, N1 i) * defect ρ := by
    obtain ⟨W, hle, hfix, hdim⟩ :=
      cut_list ((List.finRange 7).map fun i => (ρ (q i * (t * prog i * t⁻¹)⁻¹), 1)) F'
    have hT : W ≤ (fixed ρ).map (ρ t) := by
      intro w hw
      refine ⟨ρ t⁻¹ w, (mem_fixed ρ _).2 fun i => ?_, act_inv' ρ t w⟩
      have hm := hfix w hw _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
      simp only [End.one_apply] at hm
      have hq : ρ (q i) w = w := (hF' w).1 (hle hw) i
      rw [act] at hm
      have hb : ρ (t * prog i * t⁻¹)⁻¹ w = w := by
        have := congrArg (ρ (q i)⁻¹) (hm.trans hq.symm)
        rwa [act_inv, act_inv] at this
      have hb' : ρ (t * prog i * t⁻¹) w = w := by
        conv_lhs => rw [← hb]
        exact act_inv' ρ _ w
      calc ρ (prog i) (ρ t⁻¹ w) = ρ t⁻¹ (ρ (t * prog i * t⁻¹) w) := by
            rw [← act, ← act]
            congr 2
            group
        _ = ρ t⁻¹ w := by rw [hb']
    have hT' := (Submodule.finrank_mono hT).trans (Submodule.finrank_map_le _ _)
    have hs := sum_broken ρ _ N1 h1 1
    omega
  obtain ⟨W1, hle1, hfix1, hdim1⟩ :=
    cut_list ((List.finRange 7).map fun i => (ρ (q i * xw * (xw * q i)⁻¹), ρ xw)) (fixed ρ)
  have hx : ∀ v ∈ W1, ρ xw v ∈ F' := by
    intro v hv
    refine (hF' _).2 fun i => ?_
    have hn := hfix1 v hv _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
    have hq : ρ (q i) v = v := programs_fix ρ (q_mem i) (hle1 hv)
    have hq' : ρ (q i)⁻¹ v = v := programs_fix ρ (inv_mem (q_mem i)) (hle1 hv)
    have e : ρ (q i * xw * (xw * q i)⁻¹) (ρ xw v) = ρ (q i) (ρ xw v) := by
      rw [← act]
      have : q i * xw * (xw * q i)⁻¹ * xw = q i * xw * (q i)⁻¹ := by group
      rw [this, act, act, hq']
    exact e.symm.trans hn
  have d2 := cut W1 (fixed ρ) F' (ρ xw) hFF hx
  let W2 : Submodule K V := W1 ⊓ (fixed ρ).comap (ρ xw)
  obtain ⟨W3, hle3, hfix3, hdim3⟩ :=
    cut_list [(ρ (zw * xw * (sign * (xw * zw))⁻¹), ρ (sign * xw)),
      (ρ (sign * xw * (xw * sign)⁻¹), ρ (xw * sign))] W2
  have hW3 : W3 ≤ fixed ρ ⊓ LinearMap.ker (ρ sign - 1) := by
    intro v hv
    have hv2 := hle3 hv
    have hvF : v ∈ fixed ρ := hle1 hv2.1
    have huF : ρ xw v ∈ fixed ρ := hv2.2
    refine ⟨hvF, (mem_fix _ _).2 ?_⟩
    have hzv : ρ zw v = v := programs_fix ρ zw_mem hvF
    have hzu : ρ zw (ρ xw v) = ρ xw v := programs_fix ρ zw_mem huF
    have c3 := hfix3 v hv _ (List.mem_cons_self ..)
    have c4 := hfix3 v hv _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at c3 c4
    have hcu : ρ sign (ρ xw v) = ρ xw v := by
      have e1 : ρ (sign * xw) v = ρ (sign * (xw * zw)) v := by
        rw [act, act, act, hzv]
      have e2 : ρ (zw * xw * (sign * (xw * zw))⁻¹) (ρ (sign * (xw * zw)) v) = ρ xw v := by
        rw [← act, inv_mul_cancel_right, act, hzu]
      rw [← act, e1, ← e2, ← e1]
      exact c3.symm
    have hxc : ρ xw (ρ sign v) = ρ xw v := by
      have e : ρ (sign * xw * (xw * sign)⁻¹) (ρ (xw * sign) v) = ρ (sign * xw) v := by
        rw [← act, inv_mul_cancel_right]
      rw [← act, ← c4, e, act, hcu]
    have := congrArg (ρ xw⁻¹) hxc
    rwa [act_inv, act_inv] at this
  have d3 := Submodule.finrank_mono hW3
  have s2 := sum_broken ρ _ N2 h2 (ρ xw)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hdim3
  have e : ((∑ i, N1 i) + (∑ i, N2 i) + N3 + N4) * defect ρ
      = (∑ i, N1 i) * defect ρ + (∑ i, N2 i) * defect ρ + N3 * defect ρ + N4 * defect ρ := by
    ring
  have d2' : finrank K W1 + finrank K (fixed ρ) ≤ finrank K W2 + finrank K F' := d2
  omega

end Count

/-- The sign is not `1` in the group with these relations, and in every linear representation of the
ten generators, over every field, the sign fixes all vectors that the programs fix, except for at most
`C` times the number of broken ranks. -/
theorem main_result :
    sign ∉ Subgroup.normalClosure {r | r ∈ relations} ∧
    ∃ C : ℕ, ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : FreeGroup (Fin 10) →* Module.End K V),
      Module.finrank K ↥(⨅ i, LinearMap.ker (ρ (prog i) - 1)) ≤
        Module.finrank K ↥((⨅ i, LinearMap.ker (ρ (prog i) - 1)) ⊓ LinearMap.ker (ρ sign - 1)) +
          C * (relations.map fun r => Module.finrank K (LinearMap.range (ρ r - 1))).sum := by
  obtain ⟨i1, i2, i3, i4⟩ := identities
  choose N1 h1 using fun i => broken_le relations _ (i1 i)
  choose N2 h2 using fun i => broken_le relations _ (i2 i)
  obtain ⟨N3, h3⟩ := broken_le relations _ i3
  obtain ⟨N4, h4⟩ := broken_le relations _ i4
  refine ⟨sign_notMem, (∑ i, N1 i) + (∑ i, N2 i) + N3 + N4, fun K _ V _ _ _ ρ => ?_⟩
  exact count ρ N1 N2 N3 N4 (fun i => h1 i K V ρ) (fun i => h2 i K V ρ) (h3 K V ρ) (h4 K V ρ)

end HotelSignLinearModels
