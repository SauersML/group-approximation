import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Backward.Hom

/-!
# The relators of `G(M)` act trivially on the KMS model group

Input for the direction from the group to the machine of KMS Theorem 4.3(b) (`l654`, `l789` of
Kharlampovich--Myasnikov--Sapir, arXiv:1204.6506, Sec. 4.1), used in
`thm:fixed-radical-membership` of `non_mf_group_notes.tex`.

Write `x[c] = tau (ev v0 c)` for the translation belonging to a class `c`.  The proof rests
on three rules for active classes:
* `star_val`: `x[c] * a_{n+1} = x[c a_{n+1}]`;
* `bigA_val`: `[x[c], A_i] = x[c A_i]`;
* `prime_val`: the letter `a'_{n+1}` acts as `a_{n+1}` plus the identity.

With them each family G1--G8 is checked (`mF_eq_one_of_mem`), and the model homomorphism
descends to `G(M)` (`modelHom`).
-/

namespace GroupApproximation.Full.Kharlampovich

namespace KMS

namespace Backward

variable {K N : ℕ} {M : Minsky.Machine K N}

/-! ## Three rules for active classes -/

theorem star_tab (x : ZMod 2) (g : Tri → ZMod 2) (y : ZMod 2) (hx : g .z1 = x) :
    x + tA.app .z1 g y + tAi.app .z1 g y + tApi.app .z1 g y = y := by
  subst hx
  simp only [Tab.app, tA, tAi, tApi, Tri.sel_z1, Tri.sel_z2, Tri.sel_z3]
  first
    | grind
    | (generalize g .z1 = a
       generalize g .z2 = b
       generalize g .z3 = d
       revert a b d y
       decide)

/-- `x[c] * a_{n+1} = x[c a_{n+1}]` when `A_{n+1}` is not a flag of `c`. -/
theorem star_val (n : Fin K) {c : Cls M} (hc : actB M n.succ c) :
    khStar (tau (ev (v0 (K := K)) c)) (liftP (Small.perm M ⟨n, false, false⟩))
        (liftP (Small.perm M ⟨n, false, true⟩)) =
      tau (ev (v0 (K := K)) (Cls.appA n c)) := by
  rw [khStar_tau_liftP]
  refine congrArg tau (funext fun φ ↦ ?_)
  have h1 : Small.perm M ⟨n, false, false⟩ φ v0 c =
      tA.app .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) :=
    perm_of_act ⟨n, false, false⟩ φ v0 hc
  have h2 : (Small.perm M ⟨n, false, false⟩)⁻¹ φ v0 c =
      tAi.app .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) :=
    perm_inv_of_act ⟨n, false, false⟩ φ v0 hc
  have h3 : (Small.perm M ⟨n, false, true⟩)⁻¹ φ v0 c =
      tApi.app .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) :=
    perm_inv_of_act ⟨n, false, true⟩ φ v0 hc
  have h4 : φ (Function.update v0 n .z1) c = φ v0 c := by rw [update_v0]
  show φ v0 c + Small.perm M ⟨n, false, false⟩ φ v0 c +
      (Small.perm M ⟨n, false, false⟩)⁻¹ φ v0 c +
      (Small.perm M ⟨n, false, true⟩)⁻¹ φ v0 c = φ v0 (Cls.appA n c)
  rw [h1, h2, h3]
  exact star_tab (φ v0 c) (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) h4

/-- `[x[c], A_i] = x[c A_i]` when `A_i` is not a flag of `c`. -/
theorem bigA_val (i : Fin (K + 1)) {c : Cls M} (hc : actB M i c) :
    khComm (tau (ev (v0 (K := K)) c)) (liftP (pB M i)) =
      tau (ev (v0 (K := K)) (Cls.appBig i c)) := by
  rw [khComm_tau_liftP]
  refine congrArg tau (funext fun φ ↦ ?_)
  show φ v0 c + pB M i φ v0 c = φ v0 (Cls.appBig i c)
  rw [pB_of_act i φ v0 hc, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The letter `a'_{n+1}` acts as `a_{n+1}` plus the identity (KMS G5 b)). -/
theorem prime_val (n : Fin K) {c : Cls M} (hc : actB M n.succ c) (φ : Fn K (Cls M)) :
    Small.perm M ⟨n, false, true⟩ φ v0 c =
      Small.perm M ⟨n, false, false⟩ φ v0 c + φ v0 c := by
  have h1 : Small.perm M ⟨n, false, false⟩ φ v0 c =
      tA.app .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) :=
    perm_of_act ⟨n, false, false⟩ φ v0 hc
  have h2 : Small.perm M ⟨n, false, true⟩ φ v0 c =
      tAp.app .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) :=
    perm_of_act ⟨n, false, true⟩ φ v0 hc
  have h3 : tAp.app .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) =
      tA.app .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c)) +
        φ (Function.update v0 n .z1) c :=
    tAp_eq_add .z1 (fun s ↦ φ (Function.update v0 n s) c) (φ v0 (Cls.appA n c))
  have h4 : φ (Function.update v0 n .z1) c = φ v0 c := by rw [update_v0]
  rw [h2, h3, h1, h4]

/-- A letter of block `M_i` commutes with `x[c]` when `A_i` is a flag of `c`. -/
theorem fix_val (s : KhGen K N) (i : Fin (K + 1)) (h : s.block = some i) {c : Cls M}
    (hc : ¬ actB M i c) : khComm (tau (ev (v0 (K := K)) c)) (liftP (genH M s)) = 1 := by
  rw [khComm_tau_liftP]
  have e : (fun φ : Fn K (Cls M) ↦ φ v0 c + genH M s φ v0 c) = fun _ ↦ (0 : ZMod 2) := by
    funext φ
    rw [(genH_fix s i h φ v0 hc).1, CharTwo.add_self_eq_zero]
  show tau (fun φ : Fn K (Cls M) ↦ φ v0 c + genH M s φ v0 c) = 1
  exact (congrArg tau e).trans tau_zero

/-! ## Activity of the classes of the `x`-letters -/

theorem actB_xCls {j : Fin (N + 1)} {S : Finset (Fin (K + 1))} {i : Fin (K + 1)}
    (h : i ∉ S) : actB M i (xCls M j S) := h

theorem not_actB_xCls {j : Fin (N + 1)} {S : Finset (Fin (K + 1))} {i : Fin (K + 1)}
    (h : i ∈ S) : ¬ actB M i (xCls M j S) := fun h' ↦ h' h

theorem succ_not_mem_zero (n : Fin K) : n.succ ∉ ({0} : Finset (Fin (K + 1))) :=
  fun h ↦ Fin.succ_ne_zero n (Finset.mem_singleton.mp h)

/-! ## Letters in the subgroup `E` -/

theorem gA_mem_E (i : Fin (K + 1)) : gA (N := N) i ∈ E M := of_mem_E (.bigA i) i rfl

theorem ga_mem_E (n : Fin K) : ga (N := N) n ∈ E M := of_mem_E (.a n) n.succ rfl

theorem ga'_mem_E (n : Fin K) : ga' (N := N) n ∈ E M := of_mem_E (.a' n) n.succ rfl

theorem gta_mem_E (n : Fin K) : gta (N := N) n ∈ E M := of_mem_E (.ta n) 0 rfl

theorem gta'_mem_E (n : Fin K) : gta' (N := N) n ∈ E M := of_mem_E (.ta' n) 0 rfl

theorem small_mem_E : ∀ s : KhGen K N, s.IsSmall → FreeGroup.of s ∈ E M
  | .x _ _, hs => False.elim hs
  | .bigA _, hs => False.elim hs
  | .a n, _ => ga_mem_E n
  | .a' n, _ => ga'_mem_E n
  | .ta n, _ => gta_mem_E n
  | .ta' n, _ => gta'_mem_E n

/-! ## Relations among the letters of `L_1 ∪ L_2` -/

theorem pB_mul_self (i : Fin (K + 1)) : pB M i * pB M i = 1 :=
  Equiv.ext fun φ ↦ opB_opB (actB M i) (Cls.appBig i) (fun c _ ↦ not_actB_appBig i c) φ

/-- Letters of different blocks commute (G2). -/
theorem genH_comm_of_block {s t : KhGen K N} {i i' : Fin (K + 1)} (hs : s.block = some i)
    (ht : t.block = some i') (h : i ≠ i') : genH M s * genH M t = genH M t * genH M s := by
  rcases genH_of_block (M := M) s i hs with es | ⟨u, hu, es⟩ <;>
    rcases genH_of_block (M := M) t i' ht with et | ⟨w, hw, et⟩ <;>
    rw [es, et]
  · exact pB_comm i i'
  · exact pB_small_comm i w (fun e ↦ h (e.symm.trans hw))
  · exact (pB_small_comm i' u (fun e ↦ h (hu.symm.trans e))).symm
  · exact Small.comm u w

/-- G3 a) and G4 a) for the permutations of the letters. -/
theorem g3a_val (n : Fin K) (b : Bool) :
    khConj (pB M (Small.blk ⟨n, b, false⟩)) (Small.perm M ⟨n, b, false⟩)⁻¹ *
        (pB M (Small.blk ⟨n, b, false⟩))⁻¹ *
        (khConj (pB M (Small.blk ⟨n, b, false⟩)) (Small.perm M ⟨n, b, true⟩)⁻¹)⁻¹ = 1 :=
  g3a_of n (actB M (Small.blk ⟨n, b, false⟩)) (Small.sig M ⟨n, b, false⟩)
    (Cls.appBig (Small.blk ⟨n, b, false⟩)) (a := Small.perm M ⟨n, b, false⟩)
    (a' := Small.perm M ⟨n, b, true⟩) (B := pB M (Small.blk ⟨n, b, false⟩))
    (T := tA) (Ti := tAi) (T' := tAp) (T'i := tApi)
    (actB_sig (Small.blk ⟨n, b, false⟩) ⟨n, b, false⟩)
    (fun c _ ↦ not_actB_appBig (Small.blk ⟨n, b, false⟩) c)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    tAi_tA tApi_tAp tAp_eq_add

/-- G3 b), c) and G4 b) for the permutations of the letters. -/
theorem g3b_val (i : Fin (K + 1)) {Z : Equiv.Perm (Fn K (Cls M))}
    (hZ : IsFix (actB M i) Z) : khComm (khConj (pB M i) Z) (pB M i) = 1 :=
  g3b_of (actB M i) (Cls.appBig i) (fun c _ ↦ not_actB_appBig i c) (fun _ ↦ rfl) hZ

/-! ## The relator families -/

theorem mF_g1 {r : FreeGroup (KhGen K N)} (h : r ∈ g1Relators K N) : mF M r = 1 := by
  unfold g1Relators at h
  rcases h with (((⟨j, S, rfl⟩ | ⟨j, j', S, S', rfl⟩) | ⟨i, rfl⟩) | ⟨i, i', rfl⟩) |
    ⟨s, t, hs, ht, rfl⟩
  · rw [map_pow, mF_gx]
    exact tau_sq _
  · rw [map_khComm, mF_gx, mF_gx]
    exact khComm_tau_tau _ _
  · refine mF_eq_one_of ((E M).pow_mem (gA_mem_E i) 2) ?_
    rw [map_pow, mH_gA, pow_two]
    exact pB_mul_self i
  · refine mF_eq_one_of (khComm_mem (E M) (gA_mem_E i) (gA_mem_E i')) ?_
    rw [map_khComm, mH_gA, mH_gA]
    exact khComm_eq_one_of_mul_comm (pB_comm i i')
  · refine mF_eq_one_of (khComm_mem (E M) (small_mem_E s hs) (small_mem_E t ht)) ?_
    rw [map_khComm, mH_of, mH_of]
    obtain ⟨u, hu⟩ := genH_of_small (M := M) s hs
    obtain ⟨w, hw⟩ := genH_of_small (M := M) t ht
    rw [hu, hw]
    exact khComm_eq_one_of_mul_comm (Small.comm u w)

theorem mF_g2 {r : FreeGroup (KhGen K N)} (h : r ∈ g2Relators K N) : mF M r = 1 := by
  obtain ⟨s, t, i, i', hs, ht, hne, rfl⟩ := h
  refine mF_eq_one_of (khComm_mem (E M) (of_mem_E s i hs) (of_mem_E t i' ht)) ?_
  rw [map_khComm, mH_of, mH_of]
  exact khComm_eq_one_of_mul_comm (genH_comm_of_block hs ht hne)

theorem mF_g3 {r : FreeGroup (KhGen K N)} (h : r ∈ g3Relators K N) : mF M r = 1 := by
  unfold g3Relators at h
  rcases h with (⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩
  · have hA := gA_mem_E (M := M) n.succ
    refine mF_eq_one_of ((E M).mul_mem ((E M).mul_mem
      (khConj_mem (E M) hA ((E M).inv_mem (ga_mem_E n))) ((E M).inv_mem hA))
      ((E M).inv_mem (khConj_mem (E M) hA ((E M).inv_mem (ga'_mem_E n))))) ?_
    simp only [map_mul, map_inv, map_khConj, mH_gA, mH_ga, mH_ga']
    exact g3a_val n false
  · have hA := gA_mem_E (M := M) n.succ
    refine mF_eq_one_of (khComm_mem (E M) (khConj_mem (E M) hA (ga_mem_E n)) hA) ?_
    simp only [map_khComm, map_khConj, mH_gA, mH_ga]
    exact g3b_val n.succ (Small.isFix ⟨n, false, false⟩)
  · have hA := gA_mem_E (M := M) n.succ
    refine mF_eq_one_of
      (khComm_mem (E M) (khConj_mem (E M) hA ((E M).inv_mem (ga_mem_E n))) hA) ?_
    simp only [map_inv, map_khComm, map_khConj, mH_gA, mH_ga]
    exact g3b_val n.succ (IsFix.inv (Small.isFix ⟨n, false, false⟩))

theorem mF_g4 {r : FreeGroup (KhGen K N)} (h : r ∈ g4Relators K N) : mF M r = 1 := by
  unfold g4Relators at h
  have hA := gA_mem_E (M := M) 0
  rcases h with ⟨n, rfl⟩ | ⟨α, rfl⟩
  · refine mF_eq_one_of ((E M).mul_mem ((E M).mul_mem
      (khConj_mem (E M) hA ((E M).inv_mem (gta_mem_E n))) ((E M).inv_mem hA))
      ((E M).inv_mem (khConj_mem (E M) hA ((E M).inv_mem (gta'_mem_E n))))) ?_
    simp only [map_mul, map_inv, map_khConj, mH_gA, mH_gta, mH_gta']
    exact g3a_val n true
  · refine mF_eq_one_of (khComm_mem (E M)
      (khConj_mem (E M) hA (zword_mem (E M) (fun n ↦ gta_mem_E n) α)) hA) ?_
    have hZ : zword gta α ∈ (fixSub (actB M 0)).comap (mH M) := by
      refine zword_mem _ (fun n ↦ ?_) α
      show mH M (gta n) ∈ fixSub (actB M 0)
      rw [mH_gta]
      exact Small.isFix ⟨n, true, false⟩
    rw [map_khComm, map_khConj, mH_gA]
    exact g3b_val 0 (mem_fixSub.1 (Subgroup.mem_comap.1 hZ))

theorem mF_g5a {r : FreeGroup (KhGen K N)} (h : r ∈ g5aRelators K N) : mF M r = 1 := by
  obtain ⟨j, S, i, hi, rfl⟩ := h
  have e : Cls.appBig i (xCls M j S) = xCls M j (insert i S) := rfl
  rw [map_mul, map_inv, map_khComm, mF_gx, mF_gx, mF_gA, bigA_val i (actB_xCls hi), e,
    mul_inv_cancel]

theorem mF_g5b {r : FreeGroup (KhGen K N)} (h : r ∈ g5bRelators K N) : mF M r = 1 := by
  obtain ⟨j, S, n, hn, rfl⟩ := h
  rw [map_mul, map_mul, map_inv, map_inv, map_khConj, map_khConj, mF_gx, mF_ga, mF_ga',
    khConj_tau_liftP, khConj_tau_liftP, tau_inv, tau_mul, mul_inv_eq_one]
  refine congrArg tau (funext fun φ ↦ ?_)
  exact (prime_val n (actB_xCls hn) φ).symm

theorem mF_g5c {r : FreeGroup (KhGen K N)} (h : r ∈ g5cRelators K N) : mF M r = 1 := by
  obtain ⟨j, S, s, i, hi, hs, rfl⟩ := h
  rw [map_khComm, mF_gx, mF_of, genMap_of_block s i hs]
  exact fix_val s i hs (not_actB_xCls hi)

theorem mF_g6 {r : FreeGroup (KhGen K N)} (h : r ∈ g6Relators K N) : mF M r = 1 := by
  unfold g6Relators at h
  have hE : ∀ i : Fin (K + 1), i ∉ (∅ : Finset (Fin (K + 1))) := fun i ↦ by simp
  rcases h with ⟨j, n, rfl⟩ | ⟨j, n, rfl⟩
  · rw [map_mul, map_inv, map_khConj, map_khConj, mF_gx, mF_ga, mF_gta, khConj_tau_liftP,
      khConj_tau_liftP, mul_inv_eq_one]
    refine congrArg tau (funext fun φ ↦ ?_)
    exact (perm_tilde_eq n false φ v0 (actB_xCls (hE n.succ)) (actB_xCls (hE 0))).symm
  · rw [map_mul, map_inv, map_khConj, map_khConj, mF_gx, mF_ga', mF_gta', khConj_tau_liftP,
      khConj_tau_liftP, mul_inv_eq_one]
    refine congrArg tau (funext fun φ ↦ ?_)
    exact (perm_tilde_eq n true φ v0 (actB_xCls (hE n.succ)) (actB_xCls (hE 0))).symm

theorem mF_g7 {r : FreeGroup (KhGen K N)} (h : r ∈ g7Relators K N) : mF M r = 1 := by
  obtain ⟨j, j', S, S', α, rfl⟩ := h
  have hz : mF M (zword ga α) = liftP (mH M (zword ga α)) :=
    mem_E.1 (zword_mem (E M) (fun n ↦ ga_mem_E n) α)
  rw [map_khComm, map_khConj, mF_gx, mF_gx, hz, khConj_tau_liftP]
  exact khComm_tau_tau _ _

/-! ## The machine relators -/

theorem appA_eq (n : Fin K) (j : Fin (N + 1)) (g : Fin K → ℕ) {S : Finset (Fin (K + 1))}
    (h : n.succ ∉ S) : appA n (⟨j, g, S⟩ : Wd K N) = ⟨j, bump g n, S⟩ := by
  unfold appA
  exact if_neg h

theorem cls_add {i j : Fin (N + 1)} {n : Fin K} (hc : (i, Minsky.Instr.add n j) ∈ M.prog) :
    xCls M i {0} = Cls.appA n (xCls M j {0}) := by
  have e : Cls.appA n (xCls M j {0}) =
      Quot.mk (R M) (⟨j, bump (fun _ ↦ 0) n, {0}⟩ : Wd K N) :=
    congrArg (Quot.mk (R M)) (appA_eq n j (fun _ ↦ 0) (succ_not_mem_zero n))
  rw [e]
  refine Quot.sound ⟨rfl, Finset.mem_singleton_self 0, (i, Minsky.Instr.add n j), hc, rfl,
    ⟨rfl, ?_⟩, trivial⟩
  funext k
  show bump (fun _ ↦ 0) n k = Function.update (fun _ : Fin K ↦ (0 : ℕ)) n (0 + 1) k
  simp only [bump, Function.update_apply]

theorem cls_sub {i j : Fin (N + 1)} {n : Fin K} (hc : (i, Minsky.Instr.sub n j) ∈ M.prog) :
    Cls.appA n (xCls M i {0}) = xCls M j {0} := by
  have e : Cls.appA n (xCls M i {0}) =
      Quot.mk (R M) (⟨i, bump (fun _ ↦ 0) n, {0}⟩ : Wd K N) :=
    congrArg (Quot.mk (R M)) (appA_eq n i (fun _ ↦ 0) (succ_not_mem_zero n))
  rw [e]
  have hb : bump (fun _ : Fin K ↦ 0) n n = 1 := by simp [bump]
  refine Quot.sound ⟨rfl, Finset.mem_singleton_self 0, (i, Minsky.Instr.sub n j), hc, rfl,
    ⟨?_, rfl, ?_⟩, trivial⟩
  · show 0 < bump (fun _ : Fin K ↦ 0) n n
    rw [hb]
    exact Nat.zero_lt_one
  · funext k
    show (0 : ℕ) = Function.update (bump (fun _ : Fin K ↦ 0) n) n (bump (fun _ ↦ 0) n n - 1) k
    rw [hb]
    by_cases hk : k = n
    · subst hk
      simp
    · simp [bump, Function.update_apply, hk]

theorem cls_zero {i j : Fin (N + 1)} {n : Fin K} (hc : (i, Minsky.Instr.zero n j) ∈ M.prog) :
    Cls.appBig n.succ (xCls M i {0}) = Cls.appBig n.succ (xCls M j {0}) := by
  have h0 : (0 : Fin (K + 1)) ∈ insert n.succ ({0} : Finset (Fin (K + 1))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self 0)
  have hn : n.succ ∈ insert n.succ ({0} : Finset (Fin (K + 1))) :=
    Finset.mem_insert_self n.succ {0}
  show Quot.mk (R M) (⟨i, fun _ ↦ 0, insert n.succ {0}⟩ : Wd K N) =
    Quot.mk (R M) (⟨j, fun _ ↦ 0, insert n.succ {0}⟩ : Wd K N)
  exact Quot.sound ⟨rfl, h0, (i, Minsky.Instr.zero n j), hc, rfl, ⟨rfl, rfl, rfl⟩, hn⟩

theorem mF_g8 {r : FreeGroup (KhGen K N)} (h : r ∈ machineRelators M) : mF M r = 1 := by
  obtain ⟨⟨i, c⟩, hc, rfl⟩ := h
  cases c with
  | add n j =>
    show mF M (gxA0 i * (khStar (gxA0 j) (ga n) (ga' n))⁻¹) = 1
    rw [map_mul, map_inv, map_khStar, mF_gx, mF_gx, mF_ga, mF_ga',
      star_val n (actB_xCls (succ_not_mem_zero n)), mul_inv_eq_one]
    exact congrArg (fun c : Cls M ↦ tau (ev (v0 (K := K)) c)) (cls_add hc)
  | sub n j =>
    show mF M (khStar (gxA0 i) (ga n) (ga' n) * (gxA0 j)⁻¹) = 1
    rw [map_mul, map_inv, map_khStar, mF_gx, mF_gx, mF_ga, mF_ga',
      star_val n (actB_xCls (succ_not_mem_zero n)), mul_inv_eq_one]
    exact congrArg (fun c : Cls M ↦ tau (ev (v0 (K := K)) c)) (cls_sub hc)
  | zero n j =>
    show mF M (khComm (gxA0 i) (gA n.succ) * (khComm (gxA0 j) (gA n.succ))⁻¹) = 1
    rw [map_mul, map_inv, map_khComm, map_khComm, mF_gx, mF_gx, mF_gA,
      bigA_val n.succ (actB_xCls (succ_not_mem_zero n)),
      bigA_val n.succ (actB_xCls (succ_not_mem_zero n)), mul_inv_eq_one]
    exact congrArg (fun c : Cls M ↦ tau (ev (v0 (K := K)) c)) (cls_zero hc)

/-! ## The model homomorphism on `G(M)` -/

/-- Every defining relator of `G(M)` acts trivially on the model (KMS `l789`). -/
theorem mF_eq_one_of_mem {r : FreeGroup (KhGen K N)} (h : r ∈ relators M) : mF M r = 1 := by
  unfold relators at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact mF_g1 h
  · exact mF_g2 h
  · exact mF_g3 h
  · exact mF_g4 h
  · exact mF_g5a h
  · exact mF_g5b h
  · exact mF_g5c h
  · exact mF_g6 h
  · exact mF_g7 h
  · exact mF_g8 h

/-- The model homomorphism on `G(M)`. -/
def modelHom (M : Minsky.Machine K N) : KhGroup M →* MPerm M :=
  PresentedGroup.toGroup (f := genMap M) (fun _ hr ↦ mF_eq_one_of_mem hr)

theorem modelHom_mk (x : FreeGroup (KhGen K N)) :
    modelHom M (PresentedGroup.mk (relators M) x) = mF M x := rfl

end Backward

end KMS

end GroupApproximation.Full.Kharlampovich
