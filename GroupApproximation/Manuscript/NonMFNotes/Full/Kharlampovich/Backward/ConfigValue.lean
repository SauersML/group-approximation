import Mathlib.Data.List.FinRange
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Backward.Relators

/-!
# The value of the configuration words in the KMS model group

Input for the direction from the group to the machine of KMS Theorem 4.3(b) (`l654`, `l789` of
Kharlampovich--Myasnikov--Sapir, arXiv:1204.6506, Sec. 4.1), used in
`thm:fixed-radical-membership` of `non_mf_group_notes.tex`.

The configuration word of `(i; m_1, …, m_K)` acts on the model as the translation that
belongs to the class of `q_i a^{(m)} A_0 A_1 ⋯ A_K` (`mF_configWord`).  Different classes
have different translations (`ev_injective`, `tau_injective`), and words with the same flags
and the same class have equivalent configurations (`equiv_of_mk_eq`).  Hence configurations
with the same element of `G(M)` are equivalent under `M` (`equiv_of_configElem_eq`).
-/

namespace GroupApproximation.Full.Kharlampovich

namespace KMS

namespace Backward

variable {K N : ℕ} {M : Minsky.Machine K N}

/-! ## The coins -/

/-- `m` more coins in glass `n`. -/
def addAt (g : Fin K → ℕ) (n : Fin K) (m : ℕ) (k : Fin K) : ℕ :=
  if k = n then g k + m else g k

theorem addAt_zero (g : Fin K → ℕ) (n : Fin K) : addAt g n 0 = g := by
  funext k
  simp [addAt]

theorem addAt_bump (g : Fin K → ℕ) (n : Fin K) (m : ℕ) :
    addAt (bump g n) n m = addAt g n (m + 1) := by
  funext k
  by_cases h : k = n
  · simp only [addAt, bump, h, ↓reduceIte]
    omega
  · simp only [addAt, bump, h, ↓reduceIte]

/-- One step `x ↦ x * a_{n+1}` on the model. -/
theorem star_step (n : Fin K) {x : FreeGroup (KhGen K N)} {j : Fin (N + 1)} {g : Fin K → ℕ}
    {S : Finset (Fin (K + 1))} (hn : n.succ ∉ S)
    (hx : mF M x = tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N)))) :
    mF M (khStar x (ga n) (ga' n)) =
      tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, bump g n, S⟩ : Wd K N))) := by
  have hact : actB M n.succ (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N)) := hn
  have e : Cls.appA n (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N)) =
      Quot.mk (R M) (⟨j, bump g n, S⟩ : Wd K N) :=
    congrArg (Quot.mk (R M)) (appA_eq n j g hn)
  rw [map_khStar, hx, mF_ga, mF_ga', star_val n hact, e]

theorem star_iterate (n : Fin K) {j : Fin (N + 1)} {S : Finset (Fin (K + 1))}
    (hn : n.succ ∉ S) : ∀ (m : ℕ) (x : FreeGroup (KhGen K N)) (g : Fin K → ℕ),
      mF M x = tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N))) →
      mF M (Nat.iterate (fun f : FreeGroup (KhGen K N) ↦ khStar f (ga n) (ga' n)) m x) =
        tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, addAt g n m, S⟩ : Wd K N))) := by
  intro m
  induction m with
  | zero =>
    intro x g hx
    rw [addAt_zero]
    exact hx
  | succ m ih =>
    intro x g hx
    have h := ih (khStar x (ga n) (ga' n)) (bump g n) (star_step n hn hx)
    rw [addAt_bump] at h
    exact h

/-- The fold over the glasses adds `m k` coins to each glass `k` of the list. -/
theorem star_fold (m : Fin K → ℕ) {j : Fin (N + 1)} {S : Finset (Fin (K + 1))}
    (hS : ∀ n : Fin K, n.succ ∉ S) :
    ∀ (L : List (Fin K)), L.Nodup → ∀ (x : FreeGroup (KhGen K N)) (g : Fin K → ℕ),
      mF M x = tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N))) →
      mF M (List.foldl (fun (h : FreeGroup (KhGen K N)) (n : Fin K) ↦
          Nat.iterate (fun f : FreeGroup (KhGen K N) ↦ khStar f (ga n) (ga' n)) (m n) h) x L) =
        tau (ev (v0 (K := K)) (Quot.mk (R M)
          (⟨j, fun k ↦ g k + if k ∈ L then m k else 0, S⟩ : Wd K N))) := by
  intro L
  induction L with
  | nil =>
    intro _ x g hx
    have e : (fun k ↦ g k + if k ∈ ([] : List (Fin K)) then m k else 0) = g := by
      funext k
      simp
    rw [e]
    exact hx
  | cons a L ih =>
    intro hL x g hx
    obtain ⟨ha, hL'⟩ := List.nodup_cons.mp hL
    have h := ih hL' _ (addAt g a (m a)) (star_iterate a (hS a) (m a) x g hx)
    have e : (fun k ↦ addAt g a (m a) k + if k ∈ L then m k else 0) =
        fun k ↦ g k + if k ∈ a :: L then m k else 0 := by
      funext k
      by_cases hk : k = a
      · subst hk
        simp [addAt, ha]
      · simp [addAt, hk]
    rw [e] at h
    rw [List.foldl_cons]
    exact h

/-! ## The flags -/

/-- One step `x ↦ [x, A_{n+1}]` on the model. -/
theorem bigA_step (n : Fin K) {x : FreeGroup (KhGen K N)} {j : Fin (N + 1)} {g : Fin K → ℕ}
    {S : Finset (Fin (K + 1))} (hn : n.succ ∉ S)
    (hx : mF M x = tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N)))) :
    mF M (khComm x (gA n.succ)) =
      tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, g, insert n.succ S⟩ : Wd K N))) := by
  have hact : actB M n.succ (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N)) := hn
  have e : Cls.appBig n.succ (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N)) =
      Quot.mk (R M) (⟨j, g, insert n.succ S⟩ : Wd K N) := rfl
  rw [map_khComm, hx, mF_gA, bigA_val n.succ hact, e]

/-- The flags after the letters `A_{n+1}`, for `n` in a list. -/
def flagFold (L : List (Fin K)) (S : Finset (Fin (K + 1))) : Finset (Fin (K + 1)) :=
  List.foldl (fun (T : Finset (Fin (K + 1))) (n : Fin K) ↦ insert n.succ T) S L

theorem bigA_fold {j : Fin (N + 1)} {g : Fin K → ℕ} :
    ∀ (L : List (Fin K)), L.Nodup → ∀ (S : Finset (Fin (K + 1))),
      (∀ n ∈ L, n.succ ∉ S) → ∀ x : FreeGroup (KhGen K N),
      mF M x = tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, g, S⟩ : Wd K N))) →
      mF M (List.foldl (fun (h : FreeGroup (KhGen K N)) (n : Fin K) ↦
          khComm h (gA n.succ)) x L) =
        tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨j, g, flagFold L S⟩ : Wd K N))) := by
  intro L
  induction L with
  | nil =>
    intro _ S _ x hx
    exact hx
  | cons a L ih =>
    intro hL S hS x hx
    obtain ⟨ha, hL'⟩ := List.nodup_cons.mp hL
    have hS' : ∀ n ∈ L, n.succ ∉ insert a.succ S := by
      intro n hn hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · have hna : n = a := Fin.succ_inj.mp h
        rw [hna] at hn
        exact ha hn
      · exact hS n (List.mem_cons_of_mem a hn) h
    exact ih hL' (insert a.succ S) hS' _ (bigA_step a (hS a List.mem_cons_self) hx)

/-! ## The configuration words -/

/-- The configuration word of `(i; m_1, …, m_K)` acts as the translation that belongs to the
class of `q_i a^{(m)} A_0 A_1 ⋯ A_K` (KMS `l789`). -/
theorem mF_configWord (c : Minsky.Cfg K N) :
    mF M (configWord c) = tau (ev (v0 (K := K)) (Quot.mk (R M)
      (⟨c.state, c.glass, flagFold (List.finRange K) {0}⟩ : Wd K N))) := by
  have h0 : mF M (gxA0 c.state) =
      tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨c.state, fun _ ↦ 0, {0}⟩ : Wd K N))) :=
    mF_gx c.state {0}
  have h1 := star_fold (M := M) c.glass (fun n ↦ succ_not_mem_zero n) (List.finRange K)
    (List.nodup_finRange K) (gxA0 c.state) (fun _ ↦ 0) h0
  have e : (fun k ↦ 0 + if k ∈ List.finRange K then c.glass k else 0) = c.glass := by
    funext k
    rw [if_pos (List.mem_finRange k), Nat.zero_add]
  have h2 := h1.trans (congrArg (fun g : Fin K → ℕ ↦
    tau (ev (v0 (K := K)) (Quot.mk (R M) (⟨c.state, g, {0}⟩ : Wd K N)))) e)
  exact bigA_fold (List.finRange K) (List.nodup_finRange K) {0}
    (fun n _ ↦ succ_not_mem_zero n) _ h2

/-! ## Back to the machine -/

/-- Evaluations at different classes are different functionals. -/
theorem ev_injective {C : Type*} (v : Fin K → Tri) {c d : C}
    (h : ev (K := K) v c = ev v d) : c = d := by
  classical
  by_contra hne
  have h1 := congrFun h (fun _ e ↦ if e = c then 1 else 0)
  have h2 : (if c = c then (1 : ZMod 2) else 0) = if d = c then 1 else 0 := h1
  rw [if_pos (rfl : c = c), if_neg (fun e : d = c ↦ hne e.symm)] at h2
  exact absurd h2 (by decide)

/-- **From the group to the machine, KMS Theorem 4.3(b).**  Configurations with the same
element of `G(M)` are equivalent under `M`. -/
theorem equiv_of_configElem_eq {c d : Minsky.Cfg K N}
    (h : configElem M c = configElem M d) : M.Equiv c d := by
  have h1 : mF M (configWord c) = mF M (configWord d) :=
    (modelHom_mk (M := M) (configWord c)).symm.trans
      ((congrArg (fun y ↦ modelHom M y) h).trans (modelHom_mk (configWord d)))
  rw [mF_configWord, mF_configWord] at h1
  exact equiv_of_mk_eq (ev_injective v0 (tau_injective h1))

end Backward

end KMS

end GroupApproximation.Full.Kharlampovich
