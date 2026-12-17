import GroupApproximation.TwoTapes.Crew.Brood
import GroupApproximation.TwoTapes.Crew.Fixed

/-!
# A list that is its own child

`CrewRooms` states what one good term of a model delivers: `n` rooms with copies, and a room `0` in which two moves `w`
and `x` work.  Copies are free (`free`), and `w` and `x` need not commute.

| in the text | in Lean |
|---|---|
| `Y`, the mixture of the `p_j X` | `copies` |
| `Y_i`, the mixture of the `p_j Λ_i X` with `j ≠ i`, and zeros for `j = i` | `hung` |
| `H_i` | `brood R.w a (R.hung X i)` |
| `V`, the mixture of the `σ p_i H_i` | `view` |
| the child `X'` of `X` | `child η a X` |
| generations | `childLab` |

* `gens_child`: the child of a full symmetric list is full and symmetric;
* `cov_cut_child_succ`: its form up to the generation `t + 1` depends only on the form of the list, and on its form up to `t`;
* `exists_own_child`: some list has the same form as its child, by Brouwer's theorem;
* `esq_own_le`: such a list is quiet;
* `honest_child`: members without a known ancestor get rarer by the factor `1 - η` in each generation.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Labels Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Mixtures, and parts of lists -/

section Lists

variable {d : ℕ} {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem cov_mix_congr {X : κ → ι → Mat d} {X' : κ → ι' → Mat d} (h : ∀ k, cov (X k) = cov (X' k)) :
    cov (lavg X) = cov (lavg X') := by
  rw [lavg, lavg, cov_rsmul, cov_rsmul, cov_lcat, cov_lcat]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => h k)

theorem cut_none {P : κ → Prop} (h : ∀ k, ¬ P k) (Z : κ → Mat d) : cut P Z = 0 := funext fun k => cut_neg (h k)

theorem cut_lconj (P : κ → Prop) (v : UMat d) (Z : κ → Mat d) : cut P (lconj v Z) = lconj v (cut P Z) := by
  funext k
  show cut P (lconj v Z) k = (v : Mat d) * cut P Z k * (v : Mat d)ᴴ
  by_cases hP : P k
  · rw [cut_pos hP, cut_pos hP]
    rfl
  · rw [cut_neg hP, cut_neg hP, Matrix.mul_zero, Matrix.zero_mul]

theorem cut_lavg (P : ι → Prop) (Z : κ → ι → Mat d) : cut (fun q : κ × ι => P q.2) (lavg Z) = lavg fun k => cut P (Z k) := by
  funext q
  show cut (fun q : κ × ι => P q.2) (lavg Z) q = (√(Fintype.card κ : ℝ))⁻¹ • cut P (Z q.1) q.2
  by_cases hP : P q.2
  · rw [cut_pos (P := fun q : κ × ι => P q.2) hP, cut_pos hP]
    rfl
  · rw [cut_neg (P := fun q : κ × ι => P q.2) hP, cut_neg hP, smul_zero]

theorem lsym_of_star {Y : κ → Mat d} {e : κ ≃ κ} (hs : ∀ i, Y (e i) = (Y i)ᴴ) : LSym Y := by
  have h : ladj Y = fun i => Y (e i) := funext fun i => (hs i).symm
  rw [LSym, h]
  exact cov_comp_equiv e Y

/-- A symmetrised list contains the adjoint of each member. -/
theorem lsymm_star (Z : κ → Mat d) (i : κ ⊕ κ) : lsymm Z (Equiv.sumComm κ κ i) = (lsymm Z i)ᴴ := by
  rcases i with i | i
  · show (√2 : ℝ)⁻¹ • (Z i)ᴴ = ((√2 : ℝ)⁻¹ • Z i)ᴴ
    rw [conjTranspose_smul, star_trivial]
  · show (√2 : ℝ)⁻¹ • Z i = ((√2 : ℝ)⁻¹ • (Z i)ᴴ)ᴴ
    rw [conjTranspose_smul, star_trivial, conjTranspose_conjTranspose]

/-- How much a move changes a list, as a commutator. -/
theorem lnorm_comm_eq (v : UMat d) (Y : κ → Mat d) : lnorm (comm (v : Mat d) Y) = lnorm (lconj v Y - Y) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
  show msq (Y k * (v : Mat d) - (v : Mat d) * Y k) = msq ((v : Mat d) * Y k * (v : Mat d)ᴴ - Y k)
  have e : ((v : Mat d) * Y k * (v : Mat d)ᴴ - Y k) * (v : Mat d) = (v : Mat d) * Y k - Y k * (v : Mat d) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc ((v : Mat d) * Y k), coe_conjTranspose_mul, Matrix.mul_one]
  rw [← msq_mul_unitary ((v : Mat d) * Y k * (v : Mat d)ᴴ - Y k) v, e, ← mnorm_sq, ← mnorm_sq, mnorm_sub_rev]

/-- The form of a filling, up to some generation. -/
theorem cov_cut_fill {l : κ → ℕ} (η : ℝ) (V : κ → Mat d) (t : ℕ) :
    cov (cut (fun q => Sum.elim l (fun _ : Unit => 0) q ≤ t) (fill η V))
      = (√(1 - η) ^ 2) • cov (cut (fun q => l q ≤ t) V) + cov fun _ : Unit => root η (gramR V) := by
  have e : cut (fun q => Sum.elim l (fun _ : Unit => 0) q ≤ t) (fill η V)
      = Sum.elim (√(1 - η) • cut (fun q => l q ≤ t) V) fun _ => root η (gramR V) := by
    funext q
    rcases q with q | q
    · show cut (fun q => Sum.elim l (fun _ : Unit => 0) q ≤ t) (fill η V) (Sum.inl q)
        = √(1 - η) • cut (fun q => l q ≤ t) V q
      by_cases hP : l q ≤ t
      · rw [cut_pos (P := fun q => Sum.elim l (fun _ : Unit => 0) q ≤ t) (k := Sum.inl q) hP,
          cut_pos (P := fun q => l q ≤ t) hP]
        rfl
      · rw [cut_neg (P := fun q => Sum.elim l (fun _ : Unit => 0) q ≤ t) (k := Sum.inl q) hP,
          cut_neg (P := fun q => l q ≤ t) hP, smul_zero]
    · exact cut_pos (P := fun q => Sum.elim l (fun _ : Unit => 0) q ≤ t) (k := Sum.inr q) (Nat.zero_le t)
  rw [e, cov_sum, cov_rsmul]

end Lists

/-! ### The rooms -/

/-- Data at one term of a model: `n` rooms for the copies, and two moves `w` and `x` in a room of their own. -/
structure CrewRooms (S : Type) [Fintype S] (d n : ℕ) (K C ε : ℝ) where
  /-- the crew -/
  g : S → UMat d
  /-- the swap `σ` -/
  u : UMat d
  /-- the swaps `p i` -/
  r : Fin n → UMat d
  /-- the copies of the crew in the room `i` -/
  c : Fin n → S → UMat d
  /-- the first move in the room `0` -/
  w : UMat d
  /-- the second move in the room `0` -/
  x : UMat d
  /-- the averages `Λ_i` -/
  L : Fin n → Mat d →ₗ[ℂ] Mat d
  u_sq : u * u = 1
  r_sq : ∀ i, r i * r i = 1
  w_herm : (w : Mat d)ᴴ = (w : Mat d)
  x_herm : (x : Mat d)ᴴ = (x : Mat d)
  L_star : ∀ i m, (L i m)ᴴ = L i mᴴ
  L_bdd : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd fun j => L i (Z j)
  /-- the averages keep honest weights -/
  L_honest : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d) (v : ι → ℝ), (∀ k, 0 ≤ v k) → Honest Z v →
    Honest (fun k => L i (Z k)) v
  /-- `Λ_i` hardly moves a quiet list -/
  near : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm ((fun j => L i (Z j)) - Z) ≤ C * energy g Z + ε
  /-- copies are free -/
  free : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → ∑ i, esq (c i) (fun j => L i (Z j)) ≤ K * esq g Z + ε
  /-- a move, seen through `σ p_i`, does to what hangs in the room `j` what its copy in the room `i` does -/
  hang : ∀ i j, j ≠ i → ∀ (t : S) (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj ((u * r i)⁻¹ * g t * (u * r i)) (lconj (r j) Z) - lconj (r j) Z) ≤ lnorm (lconj (c i t) Z - Z) + ε
  /-- a move, seen through `σ p_i`, does not notice `w` -/
  blind_w : ∀ i t, mnorm (((((u * r i)⁻¹ * g t * (u * r i)) * w * ((u * r i)⁻¹ * g t * (u * r i))⁻¹ : UMat d)
    : Mat d) - (w : Mat d)) ≤ ε
  /-- nor `x` -/
  blind_x : ∀ i t, mnorm (((((u * r i)⁻¹ * g t * (u * r i)) * x * ((u * r i)⁻¹ * g t * (u * r i))⁻¹ : UMat d)
    : Mat d) - (x : Mat d)) ≤ ε
  /-- `w` hardly moves what hangs in the rooms, if it is quiet -/
  check_w : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj w (lconj (r i) Z) - lconj (r i) Z) ≤ C * energy g Z + ε
  /-- nor does `x` -/
  check_x : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj x (lconj (r i) Z) - lconj (r i) Z) ≤ C * energy g Z + ε

namespace CrewRooms

variable {S : Type} [Fintype S] {d n : ℕ} {K C ε : ℝ} (R : CrewRooms S d n K C ε)

section one

variable {J : Type} [Fintype J] (η : ℝ) (a : Fin 4 → Mat d) (X : J → Mat d)

/-- `Λ_i X`. -/
def ready (i : Fin n) : J → Mat d := fun k => R.L i (X k)

/-- `Y`: the mixture of the copies `p_j X`. -/
def copies : Fin n × J → Mat d := lavg fun j => lconj (R.r j) X

/-- `Y_i`: what hangs in the rooms when we look from the room `i`. -/
def hung (i : Fin n) : Fin n × J → Mat d := wcat (dropAmp i) fun j => lconj (R.r j) (R.ready X i)

/-- `V`: the mixture of the `σ p_i H_i`. -/
def view : Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J)))) → Mat d :=
  lavg fun i => lconj (R.u * R.r i) (brood R.w a (R.hung X i))

/-- The child of `X`. -/
def child : (Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) ⊕ Unit → Mat d := fill η (R.view a X)

/-- A copy belongs to the generation of the original. -/
def copyLab (n : ℕ) (l : J → ℕ) : Fin n × J → ℕ := fun p => l p.2

/-- The generations of the members of `V`. -/
def viewLab (n : ℕ) (l : J → ℕ) : Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J)))) → ℕ :=
  fun q => blab (copyLab n l) q.2

/-- The generations of the members of the child: the new member is in the generation `0`. -/
def childLab (n : ℕ) (l : J → ℕ) : (Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) ⊕ Unit → ℕ :=
  Sum.elim (viewLab n l) fun _ => 0

/-- The place of the adjoint of a member of `V`. -/
def viewTurn (n : ℕ) (e : J ≃ J) : Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))
    ≃ Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J)))) :=
  (Equiv.refl (Fin n)).prodCongr (turn ((Equiv.refl (Fin n)).prodCongr e))

/-- The place of the adjoint of a member of the child. -/
def childTurn (n : ℕ) (e : J ≃ J) : (Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) ⊕ Unit
    ≃ (Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) ⊕ Unit :=
  (viewTurn n e).sumCongr (Equiv.refl Unit)

end one

variable {J J' : Type} [Fintype J] [Fintype J'] {η : ℝ} {a : Fin 4 → Mat d} {X : J → Mat d} {X' : J' → Mat d}

/-! ### Adjoints -/

theorem hung_star {e : J ≃ J} (hs : ∀ i, X (e i) = (X i)ᴴ) (i : Fin n) (p : Fin n × J) :
    R.hung X i ((Equiv.refl (Fin n)).prodCongr e p) = (R.hung X i p)ᴴ := by
  show dropAmp i p.1 • ((R.r p.1 : Mat d) * R.L i (X (e p.2)) * (R.r p.1 : Mat d)ᴴ)
    = (dropAmp i p.1 • ((R.r p.1 : Mat d) * R.L i (X p.2) * (R.r p.1 : Mat d)ᴴ))ᴴ
  rw [hs, conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, R.L_star,
    Matrix.mul_assoc]

theorem view_star (h : Patterns R.w R.x a) {e : J ≃ J} (hs : ∀ i, X (e i) = (X i)ᴴ)
    (q : Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) : R.view a X (viewTurn n e q) = (R.view a X q)ᴴ := by
  have h1 := brood_star h (R.hung_star hs q.1) q.2
  show (√(Fintype.card (Fin n) : ℝ))⁻¹ • (((R.u * R.r q.1 : UMat d) : Mat d)
      * brood R.w a (R.hung X q.1) (turn ((Equiv.refl (Fin n)).prodCongr e) q.2) * ((R.u * R.r q.1 : UMat d) : Mat d)ᴴ)
    = ((√(Fintype.card (Fin n) : ℝ))⁻¹ • (((R.u * R.r q.1 : UMat d) : Mat d)
      * brood R.w a (R.hung X q.1) q.2 * ((R.u * R.r q.1 : UMat d) : Mat d)ᴴ))ᴴ
  rw [h1, conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-! ### Forms -/

theorem cov_hung_congr (h : cov X = cov X') (i : Fin n) : cov (R.hung X i) = cov (R.hung X' i) :=
  cov_wcat_congr fun j => cov_lconj_congr (R.r j) (cov_map_congr (R.L i) h)

theorem cov_view_congr (h : cov X = cov X') : cov (R.view a X) = cov (R.view a X') :=
  cov_mix_congr fun i => cov_lconj_congr (R.u * R.r i) (cov_brood_congr (R.cov_hung_congr h i))

/-- The form of the child depends only on the form of the list. -/
theorem cov_child_congr (h : cov X = cov X') : cov (R.child η a X) = cov (R.child η a X') :=
  cov_fill_congr (R.cov_view_congr h)

theorem hung_cut (P : J → Prop) (i : Fin n) : cut (fun p : Fin n × J => P p.2) (R.hung X i) = R.hung (cut P X) i := by
  funext p
  show cut (fun p : Fin n × J => P p.2) (R.hung X i) p
    = dropAmp i p.1 • ((R.r p.1 : Mat d) * R.L i (cut P X p.2) * (R.r p.1 : Mat d)ᴴ)
  by_cases hP : P p.2
  · rw [cut_pos (P := fun p : Fin n × J => P p.2) hP, cut_pos hP]
    rfl
  · rw [cut_neg (P := fun p : Fin n × J => P p.2) hP, cut_neg hP, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- The form of the view up to the generation `t + 1`. -/
theorem cov_cut_view_congr {l : J → ℕ} {l' : J' → ℕ} {t : ℕ} (h : cov X = cov X')
    (ht : cov (cut (fun i => l i ≤ t) X) = cov (cut (fun i => l' i ≤ t) X')) :
    cov (cut (fun q => viewLab n l q ≤ t + 1) (R.view a X)) = cov (cut (fun q => viewLab n l' q ≤ t + 1) (R.view a X')) := by
  have e : ∀ {I : Type} [Fintype I] (m : I → ℕ) (Z : I → Mat d), cut (fun q => viewLab n m q ≤ t + 1) (R.view a Z)
      = lavg fun i => lconj (R.u * R.r i) (cut (fun q => blab (copyLab n m) q ≤ t + 1) (brood R.w a (R.hung Z i))) :=
    fun m Z => by
      have h1 := cut_lavg (fun q => blab (copyLab n m) q ≤ t + 1)
        fun i => lconj (R.u * R.r i) (brood R.w a (R.hung Z i))
      simp only [cut_lconj] at h1
      exact h1
  have e2 : ∀ {I : Type} [Fintype I] (m : I → ℕ) (Z : I → Mat d) (i : Fin n),
      cut (fun p => copyLab n m p ≤ t) (R.hung Z i) = R.hung (cut (fun j => m j ≤ t) Z) i := fun m Z i =>
    R.hung_cut (fun j => m j ≤ t) i
  rw [e, e]
  refine cov_mix_congr fun i => cov_lconj_congr _ (cov_cut_brood_congr (R.cov_hung_congr h i) ?_)
  rw [e2, e2]
  exact R.cov_hung_congr ht i

/-- **The form of the child up to the generation `t + 1`** depends only on the form of the list, and on the form of the
list up to the generation `t`. -/
theorem cov_cut_child_succ {l : J → ℕ} {l' : J' → ℕ} {t : ℕ} (h : cov X = cov X')
    (ht : cov (cut (fun i => l i ≤ t) X) = cov (cut (fun i => l' i ≤ t) X')) :
    cov (cut (fun q => childLab n l q ≤ t + 1) (R.child η a X))
      = cov (cut (fun q => childLab n l' q ≤ t + 1) (R.child η a X')) := by
  have h1 := cov_cut_fill (l := viewLab n l) η (R.view a X) (t + 1)
  have h2 := cov_cut_fill (l := viewLab n l') η (R.view a X') (t + 1)
  rw [R.cov_cut_view_congr h ht, gramR_congr (R.cov_view_congr h), ← h2] at h1
  exact h1

/-- In the generation `0` there is only the new member. -/
theorem cov_cut_child_zero (l : J → ℕ) (l' : J' → ℕ) (h : cov X = cov X') :
    cov (cut (fun q => childLab n l q ≤ 0) (R.child η a X)) = cov (cut (fun q => childLab n l' q ≤ 0) (R.child η a X')) := by
  have h1 := cov_cut_fill (l := viewLab n l) η (R.view a X) 0
  have h2 := cov_cut_fill (l := viewLab n l') η (R.view a X') 0
  rw [cut_none (P := fun q => viewLab n l q ≤ 0) (fun q => Nat.not_succ_le_zero (older (copyLab n l) q.2)), cov_zero] at h1
  rw [cut_none (P := fun q => viewLab n l' q ≤ 0) (fun q => Nat.not_succ_le_zero (older (copyLab n l') q.2)), cov_zero] at h2
  rw [gramR_congr (R.cov_view_congr h), ← h2] at h1
  exact h1

/-! ### The child is full and symmetric -/

theorem lsym_view (h : Patterns R.w R.x a) (hs : LSym X) : LSym (R.view a X) := by
  have h1 : LSym (R.view a (lsymm X)) := lsym_of_star (e := viewTurn n (Equiv.sumComm J J)) (R.view_star h (lsymm_star X))
  exact LSym.congr (R.cov_view_congr (cov_lsymm hs)) h1

theorem bdd_ready (hX : Bdd X) (i : Fin n) : Bdd (R.ready X i) := R.L_bdd i J X hX

variable (hn : 2 ≤ n)

include hn

theorem card_rooms : 1 < Fintype.card (Fin n) := by
  rw [Fintype.card_fin]
  omega

theorem some_room : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩

theorem full_copies (hX : Full X) : Full (R.copies X) := by
  haveI := some_room hn
  exact Full.lavg fun j => hX.lconj (R.r j)

theorem bdd_hung (hX : Bdd X) (i : Fin n) : Bdd (R.hung X i) :=
  bdd_drop (fun j => (R.bdd_ready hX i).lconj (R.r j)) i (card_rooms hn)

theorem bdd_view (h : Patterns R.w R.x a) (hX : Bdd X) : Bdd (R.view a X) := by
  haveI := some_room hn
  exact Bdd.lavg fun i => (bdd_brood h (R.bdd_hung hn hX i)).lconj _

/-- **The child of a full symmetric list is full and symmetric,** and adjoints are in the same generation. -/
theorem gens_child (h : Patterns R.w R.x a) (h0 : 0 < η) (h1 : η ≤ 1) {l : J → ℕ} {e : J ≃ J} (hX : Gens X l e) :
    Gens (R.child η a X) (childLab n l) (childTurn n e) := by
  have hB := R.bdd_view hn h hX.full.bdd
  have hS := lsym_of_star (R.view_star h hX.star)
  refine ⟨full_fill h0 h1 hB hS, fun q => ?_, fun q => ?_⟩
  · rcases q with q | q
    · show √(1 - η) • R.view a X (viewTurn n e q) = (√(1 - η) • R.view a X q)ᴴ
      rw [R.view_star h hX.star, conjTranspose_smul, star_trivial]
    · show root η (gramR (R.view a X)) = (root η (gramR (R.view a X)))ᴴ
      exact (root_spec hB h0.le h1).1.symm
  · rcases q with q | q
    · exact blab_turn (l := copyLab n l) (e := (Equiv.refl (Fin n)).prodCongr e) (fun p => hX.lab p.2) q.2
    · rfl

/-! ### The view is quiet -/

/-- Only the two factors `Λ_i X` feel what the crew does in the room `i`. -/
theorem lnorm_move_view_le (h : Patterns R.w R.x a) (hX : Bdd X) (hε : 0 ≤ ε) (i : Fin n) (t : S) :
    lnorm (lconj (R.g t) (lconj (R.u * R.r i) (brood R.w a (R.hung X i))) - lconj (R.u * R.r i) (brood R.w a (R.hung X i)))
      ≤ 2 * lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) + 13 * ε := by
  have h1 : lnorm (lconj ((R.u * R.r i)⁻¹ * R.g t * (R.u * R.r i)) (R.hung X i) - R.hung X i)
      ≤ lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) + ε :=
    lnorm_move_drop_le _ _ i (add_nonneg (lnorm_nonneg _) hε) fun j hj => R.hang i j hj t J _ (R.bdd_ready hX i)
  have h2 := lnorm_move_brood_le h (R.bdd_hung hn hX i) h1 (R.blind_w i t) (R.blind_x i t)
  rw [lnorm_carry]
  linarith

theorem esq_room_le (h : Patterns R.w R.x a) (hX : Bdd X) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin n) :
    esq R.g (lconj (R.u * R.r i) (brood R.w a (R.hung X i)))
      ≤ 4 * esq (R.c i) (R.ready X i) + 273 * Fintype.card S * ε := by
  have h1 : ∀ t, lsq (lconj (R.g t) (lconj (R.u * R.r i) (brood R.w a (R.hung X i)))
        - lconj (R.u * R.r i) (brood R.w a (R.hung X i)))
      ≤ 4 * lsq (lconj (R.c i t) (R.ready X i) - R.ready X i) + 273 * ε := fun t => by
    obtain ⟨b, hb⟩ : ∃ b, b = lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) := ⟨_, rfl⟩
    have h2 := R.lnorm_move_view_le hn h hX hε i t
    have h3 : b ≤ 2 := by
      rw [hb]
      linarith [lnorm_disp_le (R.c i t) (R.ready X i), (R.bdd_ready hX i).lnorm_le]
    have h4 := pow_le_pow_left₀ (lnorm_nonneg _) h2 2
    rw [← lnorm_sq (lconj (R.c i t) (R.ready X i) - R.ready X i), ← lnorm_sq, ← hb]
    rw [← hb] at h4
    refine h4.trans ?_
    have h5 : b * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right h3 hε
    have h6 : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε
    have h7 : (2 * b + 13 * ε) ^ 2 = 4 * b ^ 2 + 52 * (b * ε) + 169 * (ε * ε) := by ring
    rw [h7]
    linarith
  calc esq R.g (lconj (R.u * R.r i) (brood R.w a (R.hung X i)))
      ≤ ∑ t, (4 * lsq (lconj (R.c i t) (R.ready X i) - R.ready X i) + 273 * ε) := Finset.sum_le_sum fun t _ => h1 t
    _ = 4 * esq (R.c i) (R.ready X i) + 273 * Fintype.card S * ε := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esq]
        ring

/-- **Copies are free,** so the average over the `n` rooms is small. -/
theorem esq_view_le (h : Patterns R.w R.x a) (hX : Bdd X) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    esq R.g (R.view a X) ≤ 4 * (K * esq R.g X + ε) / n + 273 * Fintype.card S * ε := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => R.esq_room_le hn h hX hε hε1 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 : ∑ i, esq (R.c i) (R.ready X i) ≤ K * esq R.g X + ε := R.free J X hX
  rw [view, lavg, esq_rsmul, inv_sqrt_card_sq, esq_lcat, Fintype.card_fin]
  calc (n : ℝ)⁻¹ * ∑ i, esq R.g (lconj (R.u * R.r i) (brood R.w a (R.hung X i)))
      ≤ (n : ℝ)⁻¹ * (4 * (K * esq R.g X + ε) + n * (273 * Fintype.card S * ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hn0.le)
    _ = 4 * (K * esq R.g X + ε) / n + 273 * Fintype.card S * ε := by
        rw [mul_add, inv_mul_cancel_left₀ hn0.ne', div_eq_inv_mul]

/-! ### Some list is its own child -/

omit hn in
theorem continuous_view (q : Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) :
    Continuous fun X : J → Mat d => R.view a X q := by
  obtain ⟨i, b, k, p, p'⟩ := q
  have h1 : ∀ p : Fin n × J, Continuous fun X : J → Mat d => R.hung X i p := fun p => by
    show Continuous fun X : J → Mat d => dropAmp i p.1 • ((R.r p.1 : Mat d) * R.L i (X p.2) * (R.r p.1 : Mat d)ᴴ)
    have h2 : Continuous fun X : J → Mat d => X p.2 := continuous_apply p.2
    have h3 : Continuous fun X : J → Mat d => R.L i (X p.2) := (R.L i).continuous_of_finiteDimensional.comp h2
    have h4 : Continuous fun X : J → Mat d => (R.r p.1 : Mat d) * R.L i (X p.2) * (R.r p.1 : Mat d)ᴴ :=
      (continuous_const.matrix_mul h3).matrix_mul continuous_const
    exact h4.const_smul (dropAmp i p.1)
  have h2 : Continuous fun X : J → Mat d => litter R.w a b (R.hung X i) (k, (p, p')) := by
    simp only [litter_apply]
    exact (slot R.w a b k).continuous_of_finiteDimensional.comp ((h1 p).matrix_mul (h1 p'))
  have h3 : Continuous fun X : J → Mat d => (√(Fintype.card Bool : ℝ))⁻¹ • litter R.w a b (R.hung X i) (k, (p, p')) :=
    h2.const_smul ((√(Fintype.card Bool : ℝ))⁻¹)
  have h4 : Continuous fun X : J → Mat d => ((R.u * R.r i : UMat d) : Mat d)
      * ((√(Fintype.card Bool : ℝ))⁻¹ • litter R.w a b (R.hung X i) (k, (p, p'))) * ((R.u * R.r i : UMat d) : Mat d)ᴴ :=
    (continuous_const.matrix_mul h3).matrix_mul continuous_const
  show Continuous fun X : J → Mat d => (√(Fintype.card (Fin n) : ℝ))⁻¹ • (((R.u * R.r i : UMat d) : Mat d)
      * ((√(Fintype.card Bool : ℝ))⁻¹ • litter R.w a b (R.hung X i) (k, (p, p'))) * ((R.u * R.r i : UMat d) : Mat d)ᴴ)
  exact h4.const_smul ((√(Fintype.card (Fin n) : ℝ))⁻¹)

/-- **Some full symmetric list has the same form as its child.** -/
theorem exists_own_child (h : Patterns R.w R.x a) (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ X : Vx d → Mat d, LSym X ∧ Full X ∧ cov (R.child η a X) = cov X := by
  refine exists_same_form (fun X => R.child η a X) (fun q => ?_) (fun X hX => ?_) fun X Y hXY => R.cov_child_congr hXY
  · rcases q with q | q
    · show ContinuousOn (fun X : Vx d → Mat d => √(1 - η) • R.view a X q) (fullLists (Vx d) d)
      have h2 : Continuous fun X : Vx d → Mat d => R.view a X q := R.continuous_view q
      have h3 : Continuous fun X : Vx d → Mat d => √(1 - η) • R.view a X q := h2.const_smul (√(1 - η))
      exact h3.continuousOn
    · show ContinuousOn (fun X : Vx d → Mat d => root η (gramR (R.view a X))) (fullLists (Vx d) d)
      exact continuousOn_root h0 h1 (fun k => (R.continuous_view k).continuousOn) fun X hX => R.bdd_view hn h hX.2.bdd
  · have hB := R.bdd_view hn h hX.2.bdd
    have hS := R.lsym_view h hX.1
    exact ⟨lsym_fill h0 h1 hB hS, full_fill h0 h1 hB hS⟩

/-- **Such a list is quiet.** -/
theorem esq_own_le (h : Patterns R.w R.x a) (h0 : 0 < η) (h1 : η ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hnum : 16 * K ≤ η * n) (hs : LSym X) (hX : Full X) (hown : cov (R.child η a X) = cov X) :
    esq R.g X ≤ 2 * (4 + 273 * Fintype.card S) * ε / η := by
  have hn0 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
  have hE : 0 ≤ esq R.g X := Finset.sum_nonneg fun t _ => lsq_nonneg _
  have h2 := esq_fill_le h0 h1 (R.bdd_view hn h hX.bdd) (R.lsym_view h hs) R.g
  have h3 : esq R.g X ≤ η⁻¹ * esq R.g (R.view a X) := by
    rw [← esq_congr R.g hown]
    exact h2
  have h4 := R.esq_view_le hn h hX.bdd hε hε1
  have h5 : η * esq R.g X ≤ esq R.g (R.view a X) := by
    have h6 := mul_le_mul_of_nonneg_left h3 h0.le
    rwa [mul_inv_cancel_left₀ h0.ne'] at h6
  have h7 : 4 * (K * esq R.g X + ε) / n ≤ 1 / 4 * (η * esq R.g X) + 4 * ε := by
    rw [div_le_iff₀ (by linarith)]
    have h8 := mul_le_mul_of_nonneg_right hnum hE
    have h9 : 4 * ε * 1 ≤ 4 * ε * n := mul_le_mul_of_nonneg_left hn0 (by linarith)
    linarith
  rw [le_div_iff₀ h0]
  have h10 : 0 ≤ (Fintype.card S : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  linarith

/-! ### `H_i` is close to `H` -/

/-- A move that hardly moves the copies hardly moves what hangs in the rooms. -/
theorem lnorm_check_hung_le (hX : Bdd X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (i : Fin n) :
    lnorm (lconj R.w (R.hung X i) - R.hung X i) ≤ 3 * ρ := by
  have h1 : lnorm (R.ready X i - X) ≤ ρ := (R.near i J X hX).trans hρ
  have hρ0 : 0 ≤ ρ := (lnorm_nonneg _).trans h1
  refine lnorm_move_drop_le R.w (fun j => lconj (R.r j) (R.ready X i)) i (by linarith) fun j _ => ?_
  have h2 : lnorm (lconj (R.r j) (R.ready X i) - lconj (R.r j) X) ≤ ρ := by
    rw [← lconj_sub, lnorm_lconj]
    exact h1
  have h3 : lnorm (lconj R.w (lconj (R.r j) X) - lconj (R.r j) X) ≤ ρ := (R.check_w j J X hX).trans hρ
  have h4 : lnorm (lconj R.w (lconj (R.r j) (R.ready X i)) - lconj R.w (lconj (R.r j) X)) ≤ ρ := by
    rw [← lconj_sub, lnorm_lconj]
    exact h2
  have h5 := lnorm_sub_le (lconj R.w (lconj (R.r j) (R.ready X i))) (lconj R.w (lconj (R.r j) X))
    (lconj (R.r j) (R.ready X i))
  have h6 := lnorm_sub_le (lconj R.w (lconj (R.r j) X)) (lconj (R.r j) X) (lconj (R.r j) (R.ready X i))
  rw [lnorm_sub_rev (lconj (R.r j) X)] at h6
  linarith

/-- Two small changes lead from `Y` to `Y_i`. -/
theorem lnorm_hung_sub_le (hX : Full X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (i : Fin n) :
    lnorm (R.hung X i - R.copies X) ≤ √(2 / n) + ρ := by
  have h1 := R.near i J X hX.bdd
  have hρ0 : 0 ≤ ρ := (lnorm_nonneg _).trans (h1.trans hρ)
  have h2 := lnorm_drop_le (fun j => hX.lconj (R.r j)) i (card_rooms hn)
  rw [Fintype.card_fin, lnorm_sub_rev] at h2
  have h3 : lnorm (R.hung X i - wcat (dropAmp i) fun j => lconj (R.r j) X) ≤ ρ :=
    lnorm_drop_sub_le _ _ i hρ0 fun j => by
      rw [← lconj_sub, lnorm_lconj]
      exact h1.trans hρ
  have h4 := lnorm_sub_le (R.hung X i) (wcat (dropAmp i) fun j => lconj (R.r j) X) (R.copies X)
  have h5 : lnorm ((wcat (dropAmp i) fun j => lconj (R.r j) X) - R.copies X) ≤ √(2 / n) := h2
  linarith

/-- **`H_i` is close to `H`.** -/
theorem lnorm_brood_sub_le (h : Patterns R.w R.x a) (hX : Full X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (i : Fin n) :
    lnorm (brood R.w a (R.hung X i) - mixed a (R.copies X)) ≤ 2 * √(2 / n) + 5 * ρ := by
  have h1 := lnorm_brood_sub_mixed_le h (R.bdd_hung hn hX.bdd i) (R.full_copies hn hX).bdd
    (R.lnorm_check_hung_le hn hX.bdd hρ i) (R.lnorm_hung_sub_le hn hX hρ i)
  linarith

omit hn in
/-- `w` and `x` nearly commute with the copies. -/
theorem lnorm_comm_copies_le (hX : Bdd X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (hρ0 : 0 ≤ ρ) :
    lnorm (comm (R.w : Mat d) (R.copies X)) ≤ ρ ∧ lnorm (comm (R.x : Mat d) (R.copies X)) ≤ ρ := by
  constructor
  · rw [lnorm_comm_eq, copies, lconj_lavg]
    exact lnorm_lavg_sub_le hρ0 fun j => (R.check_w j J X hX).trans hρ
  · rw [lnorm_comm_eq, copies, lconj_lavg]
    exact lnorm_lavg_sub_le hρ0 fun j => (R.check_x j J X hX).trans hρ

/-! ### Every family tree ends -/

/-- The weights that the members of the child inherit. -/
def childWeight (n : ℕ) (η : ℝ) (v : J → ℝ) : (Fin n × (Bool × (Fin 4 × ((Fin n × J) × (Fin n × J))))) ⊕ Unit → ℝ :=
  Sum.elim (fun q => (1 - η)⁻¹ * heir (fun p => v p.2) q.2) fun _ => 0

/-- **Two parents cost a factor `2`, the patterns make room for it, and `1 - η` decides.** -/
theorem honest_child (h : Patterns R.w R.x a) (h1 : η < 1) (hX : Bdd X) {v : J → ℝ} (hv0 : ∀ j, 0 ≤ v j)
    (hv : Honest X v) : Honest (R.child η a X) (childWeight n η v) := fun r => by
  have hV : Honest (R.view a X) fun q => heir (fun p : Fin n × J => v p.2) q.2 :=
    honest_lavg fun i => honest_lconj (honest_brood h (R.bdd_hung hn hX i)
      (honest_drop (fun j => honest_lconj (R.L_honest i J X v hv0 hv) (R.r j)) i)) (R.u * R.r i)
  have h2 : (0 : ℝ) < 1 - η := by linarith
  rw [Fintype.sum_sum_type]
  have e1 : ∑ q : Unit, childWeight n η v (Sum.inr q) * hit (R.child η a X (Sum.inr q)) r = 0 :=
    Finset.sum_eq_zero fun q _ => zero_mul _
  have e2 : ∀ q, childWeight n η v (Sum.inl q) * hit (R.child η a X (Sum.inl q)) r
      = heir (fun p : Fin n × J => v p.2) q.2 * hit (R.view a X q) r := fun q => by
    show (1 - η)⁻¹ * heir (fun p : Fin n × J => v p.2) q.2 * hit (√(1 - η) • R.view a X q) r = _
    rw [hit_rsmul, Real.sq_sqrt h2.le]
    calc (1 - η)⁻¹ * heir (fun p : Fin n × J => v p.2) q.2 * ((1 - η) * hit (R.view a X q) r)
        = (1 - η)⁻¹ * (1 - η) * (heir (fun p : Fin n × J => v p.2) q.2 * hit (R.view a X q) r) := by ring
      _ = heir (fun p : Fin n × J => v p.2) q.2 * hit (R.view a X q) r := by rw [inv_mul_cancel₀ h2.ne', one_mul]
  rw [e1, add_zero, Finset.sum_congr rfl fun q _ => e2 q]
  exact hV r

end CrewRooms

end

end GroupApproximation.TwoTapes.Crew
