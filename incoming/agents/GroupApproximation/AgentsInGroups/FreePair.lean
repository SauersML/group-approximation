import Mathlib

/-!
# Pairs of elements that generate a free group

* `injective_lift_of_ping_pong`: the ping-pong lemma for two elements of infinite order, in the form
  in which only the nontrivial powers of the two elements are used.
* `injective_lift_of_notMem_zpowers`: in the free group on `a` and `b`, the element `a` and any
  element that is not a power of `a` are free generators of the subgroup that they generate.
* `primrec_reduce`: reducing a word in a free group is a computable operation.
-/

namespace AgentsInGroups

open FreeGroup

section PingPong

open scoped Pointwise

variable {Γ α : Type*} [Group Γ] [MulAction Γ α]

/-- The ping-pong lemma for two elements: every nontrivial power of `p` takes `B` into `A`, and
every nontrivial power of `q` takes `A` into `B`. -/
theorem injective_lift_of_ping_pong {p q : Γ} {A B : Set α} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hp : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B, p ^ n • x ∈ A)
    (hq : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ A, q ^ n • x ∈ B) :
    Function.Injective (FreeGroup.lift ![p, q]) := by
  have h : FreeGroup.lift ![p, q] =
      (Monoid.CoprodI.lift fun i => FreeGroup.lift fun _ : Unit => ![p, q] i).comp
        (@freeGroupEquivCoprodI (Fin 2)).toMonoidHom := by
    ext i
    simp
  have key : ∀ (g : Γ) (C D : Set α), (∀ n : ℤ, n ≠ 0 → ∀ x ∈ D, g ^ n • x ∈ C) →
      ∀ h : FreeGroup Unit, h ≠ 1 → FreeGroup.lift (fun _ => g) h • D ⊆ C := by
    intro g C D hg h hne
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, h = FreeGroup.of () ^ n :=
      ⟨freeGroupUnitEquivInt h, (freeGroupUnitEquivInt.symm_apply_apply h).symm⟩
    have hn : n ≠ 0 := by
      rintro rfl
      exact hne (zpow_zero _)
    rintro _ ⟨x, hx, rfl⟩
    change FreeGroup.lift (fun _ => g) (FreeGroup.of () ^ n) • x ∈ C
    rw [map_zpow, FreeGroup.lift_apply_of]
    exact hg n hn x hx
  rw [h, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  refine Monoid.CoprodI.lift_injective_of_ping_pong (H := fun _ : Fin 2 => FreeGroup Unit)
    (fun i => FreeGroup.lift fun _ => ![p, q] i) (Or.inr ⟨0, ?_⟩) ![A, B] ?_ ?_ ?_
  · change (3 : Cardinal) ≤ Cardinal.mk (FreeGroup Unit)
    rw [freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0
  · exact Fin.forall_fin_two.2 ⟨hA, hB⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hAB
    · exact hAB.symm
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key p A B hp
    · exact key q B A hq
    · exact absurd rfl hij

end PingPong

section Letters

/-- The word starts with the letter `i` or its inverse. -/
def Starts (i : Fin 2) (L : List (Fin 2 × Bool)) : Prop := ∃ b T, L = (i, b) :: T

/-- The word ends with the letter `i` or its inverse. -/
def Ends (i : Fin 2) (L : List (Fin 2 × Bool)) : Prop := ∃ b T, L = T ++ [(i, b)]

variable {i j : Fin 2} {L L' : List (Fin 2 × Bool)}

theorem Starts.append (h : Starts i L) (L' : List (Fin 2 × Bool)) : Starts i (L ++ L') := by
  obtain ⟨b, T, rfl⟩ := h
  exact ⟨b, T ++ L', rfl⟩

theorem Ends.append (h : Ends i L) (L' : List (Fin 2 × Bool)) : Ends i (L' ++ L) := by
  obtain ⟨b, T, rfl⟩ := h
  exact ⟨b, L' ++ T, (List.append_assoc _ _ _).symm⟩

theorem Ends.starts_invRev (h : Ends i L) : Starts i (FreeGroup.invRev L) := by
  obtain ⟨b, T, rfl⟩ := h
  exact ⟨!b, FreeGroup.invRev T, by simp [FreeGroup.invRev]⟩

theorem Starts.ends_invRev (h : Starts i L) : Ends i (FreeGroup.invRev L) := by
  obtain ⟨b, T, rfl⟩ := h
  exact ⟨!b, FreeGroup.invRev T, by simp [FreeGroup.invRev]⟩

theorem exists_last {γ : Type*} : ∀ L : List γ, L = [] ∨ ∃ T x, L = T ++ [x]
  | [] => Or.inl rfl
  | a :: L => by
    rcases exists_last L with h | ⟨T, x, h⟩
    · exact Or.inr ⟨[], a, by rw [h]; rfl⟩
    · exact Or.inr ⟨a :: T, x, by rw [h]; rfl⟩

theorem not_starts_both : ¬ (Starts 0 L ∧ Starts 1 L) := by
  rintro ⟨⟨b, T, rfl⟩, ⟨b', T', h⟩⟩
  simp at h

/-- If `p` ends and `q` starts with different letters, nothing cancels in `p q`. -/
theorem toWord_mul_of_ne (hij : i ≠ j) {p q : FreeGroup (Fin 2)} (hp : Ends i p.toWord)
    (hq : Starts j q.toWord) : (p * q).toWord = p.toWord ++ q.toWord := by
  rw [toWord_mul]
  refine IsReduced.reduce_eq
    (List.isChain_append.2 ⟨isReduced_toWord, isReduced_toWord, fun x hx y hy hxy => ?_⟩)
  obtain ⟨b, T, hT⟩ := hp
  obtain ⟨b', T', hT'⟩ := hq
  rw [hT, List.getLast?_concat, Option.mem_some_iff] at hx
  rw [hT', List.head?_cons, Option.mem_some_iff] at hy
  subst hx hy
  exact absurd hxy hij

/-- If the reduced word of `u` starts and ends with the letter `i`, so do those of all powers. -/
theorem starts_ends_pow {u : FreeGroup (Fin 2)} (h₁ : Starts i u.toWord) (h₂ : Ends i u.toWord)
    (n : ℕ) : Starts i (u ^ (n + 1)).toWord ∧ Ends i (u ^ (n + 1)).toWord := by
  rw [toWord_pow, reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord]
  have h := reduceCyclically.conj_conjugator_reduceCyclically u.toWord
  rw [← h] at h₁ h₂
  generalize reduceCyclically.conjugator u.toWord = K at h₁ h₂ ⊢
  generalize reduceCyclically u.toWord = C at h₁ h₂ ⊢
  cases K with
  | nil =>
    simp only [List.nil_append, invRev_empty, List.append_nil] at h₁ h₂ ⊢
    constructor
    · rw [List.replicate_succ, List.flatten_cons]
      exact h₁.append _
    · rw [List.replicate_succ', List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact h₂.append _
  | cons x K =>
    have hx : x.1 = i := by
      obtain ⟨b, T, hT⟩ := h₁
      simp only [List.cons_append] at hT
      exact congrArg Prod.fst (List.cons.inj hT).1
    subst hx
    have h₃ : Starts x.1 (x :: K) := ⟨x.2, K, rfl⟩
    exact ⟨(h₃.append _).append _, h₃.ends_invRev.append _⟩

theorem starts_ends_zpow {u : FreeGroup (Fin 2)} (h₁ : Starts i u.toWord) (h₂ : Ends i u.toWord)
    {n : ℤ} (hn : n ≠ 0) : Starts i (u ^ n).toWord ∧ Ends i (u ^ n).toWord := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by simpa using hn)
    rw [zpow_natCast]
    exact starts_ends_pow h₁ h₂ k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by simpa using hn)
    rw [zpow_neg, zpow_natCast, toWord_inv]
    have h := starts_ends_pow h₁ h₂ k
    exact ⟨h.2.starts_invRev, h.1.ends_invRev⟩

/-- `a` and an element whose reduced word starts and ends with the letter `b` are free. -/
theorem injective_lift_of_starts_ends {u : FreeGroup (Fin 2)} (h₁ : Starts 1 u.toWord)
    (h₂ : Ends 1 u.toWord) :
    Function.Injective (FreeGroup.lift ![(of 0 : FreeGroup (Fin 2)), u]) := by
  have ha₁ : Starts 0 (of 0 : FreeGroup (Fin 2)).toWord := ⟨true, [], toWord_of 0⟩
  have ha₂ : Ends 0 (of 0 : FreeGroup (Fin 2)).toWord := ⟨true, [], toWord_of 0⟩
  refine injective_lift_of_ping_pong (α := FreeGroup (Fin 2)) (A := {w | Starts 0 w.toWord})
    (B := {w | Starts 1 w.toWord}) ⟨_, ha₁⟩ ⟨_, h₁⟩
    (Set.disjoint_left.2 fun w hw hw' => not_starts_both ⟨hw, hw'⟩) ?_ ?_
  · intro n hn x hx
    have h := starts_ends_zpow ha₁ ha₂ hn
    change Starts 0 (of 0 ^ n * x).toWord
    rw [toWord_mul_of_ne (by decide) h.2 hx]
    exact h.1.append _
  · intro n hn x hx
    have h := starts_ends_zpow h₁ h₂ hn
    change Starts 1 (u ^ n * x).toWord
    rw [toWord_mul_of_ne (by decide) h.2 hx]
    exact h.1.append _

theorem mk_singleton_mem (b : Bool) :
    (mk [((0 : Fin 2), b)] : FreeGroup (Fin 2)) ∈ Subgroup.zpowers (of 0) := by
  cases b
  · have : (mk [((0 : Fin 2), false)] : FreeGroup (Fin 2)) = (of 0)⁻¹ := rfl
    rw [this]
    exact inv_mem (Subgroup.mem_zpowers _)
  · exact Subgroup.mem_zpowers (of (0 : Fin 2))

theorem length_toWord_mk_le (T : List (Fin 2 × Bool)) :
    (mk T : FreeGroup (Fin 2)).toWord.length ≤ T.length := by
  rw [toWord_mk]
  exact (Red.sublist reduce.red).length_le

/-- Every element that is not a power of `a` has the form `aⁱ u aʲ`, where the reduced word of `u`
starts and ends with the letter `b`. -/
theorem exists_core (m : ℕ) : ∀ w : FreeGroup (Fin 2), w.toWord.length ≤ m →
    w ∈ Subgroup.zpowers (of 0) ∨ ∃ (i j : ℤ) (u : FreeGroup (Fin 2)),
      w = of 0 ^ i * u * of 0 ^ j ∧ Starts 1 u.toWord ∧ Ends 1 u.toWord := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  induction m with
  | zero =>
    intro w hw
    have : w = 1 := toWord_eq_nil_iff.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 hw))
    rw [this]
    exact Or.inl (one_mem _)
  | succ m ih =>
    intro w hw
    rcases exists_last w.toWord with h | ⟨T, x, h⟩
    · rw [toWord_eq_nil_iff.1 h]
      exact Or.inl (one_mem _)
    · obtain ⟨i, b⟩ := x
      have hwT : w = mk T * mk [(i, b)] := by
        rw [mul_mk, ← h, mk_toWord]
      have hT : T.length ≤ m := by
        rw [h, List.length_append, List.length_singleton] at hw
        exact Nat.le_of_succ_le_succ hw
      rcases h01 i with rfl | rfl
      · -- the last letter is `a`
        obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 (mk_singleton_mem b)
        rcases ih (mk T) ((length_toWord_mk_le T).trans hT) with h' | ⟨i, j, u, hu, h₁, h₂⟩
        · rw [hwT]
          exact Or.inl (mul_mem h' (mk_singleton_mem b))
        · refine Or.inr ⟨i, j + e, u, ?_, h₁, h₂⟩
          rw [hwT, hu, ← he, zpow_add, mul_assoc (of 0 ^ i * u)]
      · cases T with
        | nil =>
          exact Or.inr ⟨0, 0, w, by simp, ⟨b, [], h⟩, ⟨b, [], h⟩⟩
        | cons y T =>
          obtain ⟨i', b'⟩ := y
          rcases h01 i' with rfl | rfl
          · -- the first letter is `a`
            have hwT' : w = mk [((0 : Fin 2), b')] * mk (T ++ [((1 : Fin 2), b)]) := by
              rw [mul_mk]
              exact (mk_toWord (x := w)).symm.trans (congrArg mk h)
            obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 (mk_singleton_mem b')
            have hT' : (T ++ [((1 : Fin 2), b)]).length ≤ m := by simpa using hT
            rcases ih _ ((length_toWord_mk_le _).trans hT') with h' | ⟨i, j, u, hu, h₁, h₂⟩
            · rw [hwT']
              exact Or.inl (mul_mem (mk_singleton_mem b') h')
            · refine Or.inr ⟨e + i, j, u, ?_, h₁, h₂⟩
              rw [hwT', hu, ← he, zpow_add]
              simp only [mul_assoc]
          · exact Or.inr ⟨0, 0, w, by simp, ⟨b', T ++ [(1, b)], h⟩, ⟨b, (1, b') :: T, h⟩⟩

/-- In the free group on `a`, `b`, the element `a` and an element that is not a power of `a` are
free generators of the subgroup that they generate. -/
theorem injective_lift_of_notMem_zpowers {w : FreeGroup (Fin 2)}
    (hw : w ∉ Subgroup.zpowers (of (0 : Fin 2))) :
    Function.Injective (FreeGroup.lift ![(of 0 : FreeGroup (Fin 2)), w]) := by
  rcases exists_core _ w le_rfl with h | ⟨i, j, u, hu, h₁, h₂⟩
  · exact absurd h hw
  · let θ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
      FreeGroup.lift ![of 0, of 0 ^ i * of 1 * of 0 ^ j]
    let θ' : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
      FreeGroup.lift ![of 0, (of 0 ^ i)⁻¹ * of 1 * (of 0 ^ j)⁻¹]
    have hθ : Function.Injective θ := by
      have h : θ'.comp θ = MonoidHom.id _ := by
        refine FreeGroup.ext_hom _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        · simp [θ, θ']
        · simp [θ, θ', mul_assoc]
      exact Function.LeftInverse.injective (g := θ') fun x => DFunLike.congr_fun h x
    have h : FreeGroup.lift ![(of 0 : FreeGroup (Fin 2)), w] =
        (FreeGroup.lift ![(of 0 : FreeGroup (Fin 2)), u]).comp θ := by
      refine FreeGroup.ext_hom _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp [θ]
      · simp [θ, hu]
    rw [h, MonoidHom.coe_comp]
    exact (injective_lift_of_starts_ends h₁ h₂).comp hθ

end Letters

section Reduce

variable {β : Type} [Primcodable β] [DecidableEq β]

/-- Reducing a word is a computable operation. -/
theorem primrec_reduce : Primrec fun L : List (β × Bool) => reduce L := by
  have hstep : Primrec fun y : ((List (β × Bool) × ((β × Bool) × List (β × Bool))) ×
      ((β × Bool) × List (β × Bool))) =>
      if y.1.2.1.1 = y.2.1.1 ∧ y.1.2.1.2 = !y.2.1.2 then y.2.2 else y.1.2.1 :: y.2.1 :: y.2.2 := by
    have hx : Primrec fun y : ((List (β × Bool) × ((β × Bool) × List (β × Bool))) ×
        ((β × Bool) × List (β × Bool))) => y.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hh : Primrec fun y : ((List (β × Bool) × ((β × Bool) × List (β × Bool))) ×
        ((β × Bool) × List (β × Bool))) => y.2.1 := Primrec.fst.comp Primrec.snd
    have ht : Primrec fun y : ((List (β × Bool) × ((β × Bool) × List (β × Bool))) ×
        ((β × Bool) × List (β × Bool))) => y.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.ite
      ((Primrec.eq.comp (Primrec.fst.comp hx) (Primrec.fst.comp hh)).and
        (Primrec.eq.comp (Primrec.snd.comp hx) (Primrec.not.comp (Primrec.snd.comp hh))))
      ht (Primrec.list_cons.comp hx (Primrec.list_cons.comp hh ht))
  have h : Primrec fun p : List (β × Bool) × ((β × Bool) × List (β × Bool)) =>
      List.casesOn (motive := fun _ => List (β × Bool)) p.2.2 [p.2.1] fun hd tl =>
        if p.2.1.1 = hd.1 ∧ p.2.1.2 = !hd.2 then tl else p.2.1 :: hd :: tl :=
    Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])) hstep.to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) h.to₂).of_eq fun L => ?_
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [reduce.cons, ← ih]
    rfl

end Reduce

end AgentsInGroups
