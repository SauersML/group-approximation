import Mathlib.Algebra.Group.End
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Malcev's monoid is strongly sofic

T. Ceccherini-Silberstein, M. Coornaert and X. K. Phung, *Strongly sofic monoids, sofic topological
entropy, and surjunctivity*, arXiv:2410.17688v2, end with

> Question 1. Does there exist a cancellative strongly sofic monoid which is not embeddable in a
> group?

The answer is yes (`exists_cancellative_stronglySofic_not_embeddable`).  The example is Malcev's
monoid of 1937, with an identity added:

`M = ⟨a, b, c, d, x, y, u, v | a x = b y, c x = d y, a u = b v⟩`.

That `M` is cancellative and lies in no group is due to Malcev.

* `IsStronglySofic` is Definition 3.1 of the paper.
* `leftAct` lets `M` act on words, so that every generator acts by an injective map.  This gives
  normal forms and left cancellation.  The relations are preserved if one reverses words and
  exchanges `a, x` and `b, y` and `c, u` and `d, v`.  This gives right cancellation.
* `model n` is an action of `M` on the finite set `Q × {+, -}`, where `Q` is the group of all
  permutations of the words of length at most `n` in the letters `α, g, y, v, γ₊, γ₋`.  The
  generator `u` turns the sign round, `a` and `b` forget it, and `c` and `d` read it.
* `code_inj`: the word in these letters by which an element of `M` acts determines the element.
-/

namespace GroupApproximation

/-- The normalised Hamming distance of two maps of a finite set to itself, (2.7) of the paper. -/
noncomputable def mapHammingDistance {D : Type*} (f g : D → D) : ℝ :=
  ({z | f z ≠ g z}.ncard : ℝ) / Nat.card D

/-- **Strongly sofic monoids**, Definition 3.1 of arXiv:2410.17688v2.  The four conditions are (SM1)
to (SM4) there. -/
def IsStronglySofic (M : Type*) [Monoid M] : Prop :=
  ∀ K : Finset M, ∃ Δ : ℕ, 1 ≤ Δ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (D : Type) (_ : Finite D) (_ : Nonempty D) (σ : M → D → D),
      σ 1 = id ∧
      (∀ k₁ ∈ K, ∀ k₂ ∈ K, mapHammingDistance (σ (k₁ * k₂)) (σ k₁ ∘ σ k₂) ≤ ε) ∧
      (∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → 1 - ε ≤ mapHammingDistance (σ k₁) (σ k₂)) ∧
      (∀ k ∈ K, ∀ z : D, {w | σ k w = z}.ncard ≤ Δ)

namespace MalcevMonoid

/-- The eight generators. -/
inductive Gen
  | a | b | c | d | x | y | u | v
  deriving DecidableEq

/-- The three relations `a x = b y`, `c x = d y`, `a u = b v`. -/
inductive Rel : FreeMonoid Gen → FreeMonoid Gen → Prop
  | ax_by : Rel (FreeMonoid.of Gen.a * FreeMonoid.of Gen.x)
      (FreeMonoid.of Gen.b * FreeMonoid.of Gen.y)
  | cx_dy : Rel (FreeMonoid.of Gen.c * FreeMonoid.of Gen.x)
      (FreeMonoid.of Gen.d * FreeMonoid.of Gen.y)
  | au_bv : Rel (FreeMonoid.of Gen.a * FreeMonoid.of Gen.u)
      (FreeMonoid.of Gen.b * FreeMonoid.of Gen.v)

/-- **Malcev's monoid.** -/
abbrev Malcev : Type := PresentedMonoid Rel

/-- A generator as an element of the monoid. -/
def gen (g : Gen) : Malcev := PresentedMonoid.of Rel g

theorem rel_ax : gen .a * gen .x = gen .b * gen .y := by
  have h := PresentedMonoid.mk_eq_mk_of_rel Rel.ax_by
  rw [map_mul, map_mul] at h
  exact h

theorem rel_cx : gen .c * gen .x = gen .d * gen .y := by
  have h := PresentedMonoid.mk_eq_mk_of_rel Rel.cx_dy
  rw [map_mul, map_mul] at h
  exact h

theorem rel_au : gen .a * gen .u = gen .b * gen .v := by
  have h := PresentedMonoid.mk_eq_mk_of_rel Rel.au_bv
  rw [map_mul, map_mul] at h
  exact h

/-! ### Words -/

/-- The element that a word stands for. -/
def ev (l : List Gen) : Malcev := (l.map gen).prod

@[simp] theorem ev_nil : ev [] = 1 := rfl

theorem ev_cons (g : Gen) (l : List Gen) : ev (g :: l) = gen g * ev l := by
  simp [ev]

theorem ev_append (l k : List Gen) : ev (l ++ k) = ev l * ev k := by
  simp [ev]

theorem exists_ev (m : Malcev) : ∃ l, ev l = m := by
  obtain ⟨p, rfl⟩ := PresentedMonoid.surjective_mk m
  induction p with
  | one => exact ⟨[], by rw [ev_nil, map_one]⟩
  | of g => exact ⟨[g], by rw [ev_cons, ev_nil, mul_one]; rfl⟩
  | mul p q hp hq =>
    obtain ⟨l, hl⟩ := hp
    obtain ⟨k, hk⟩ := hq
    exact ⟨l ++ k, by rw [ev_append, hl, hk, map_mul]⟩

/-! ### The action on words, and normal forms -/

/-- Multiplication by a generator on the left, on words without `b y`, `d y`, `b v`. -/
def push : Gen → List Gen → List Gen
  | .b, .y :: w => .a :: .x :: w
  | .b, .v :: w => .a :: .u :: w
  | .d, .y :: w => .c :: .x :: w
  | g, w => g :: w

/-- A left inverse of `push g`. -/
def pull : Gen → List Gen → List Gen
  | .b, .a :: .x :: w => .y :: w
  | .b, .a :: .u :: w => .v :: w
  | .d, .c :: .x :: w => .y :: w
  | _, w => w.tail

theorem pull_push (g : Gen) (w : List Gen) : pull g (push g w) = w := by
  rcases w with _ | ⟨h, w⟩
  · cases g <;> rfl
  · cases g <;> cases h <;> rfl

theorem push_injective (g : Gen) : Function.Injective (push g) :=
  Function.LeftInverse.injective (pull_push g)

/-- `push g` as a member of the monoid of all maps of the set of words to itself. -/
def pushEnd (g : Gen) : Function.End (List Gen) := push g

/-- The action of the monoid on words. -/
def leftAct : Malcev →* Function.End (List Gen) :=
  PresentedMonoid.lift pushEnd (by
    intro p q h
    cases h <;> (rw [map_mul, map_mul]; exact funext fun w => rfl))

theorem leftAct_gen_mul (g : Gen) (m : Malcev) (w : List Gen) :
    leftAct (gen g * m) w = push g (leftAct m w) := by
  rw [map_mul]
  rfl

theorem leftAct_ev (l w : List Gen) : leftAct (ev l) w = l.foldr push w := by
  induction l with
  | nil => rw [ev_nil, map_one]; rfl
  | cons g l ih =>
    rw [ev_cons, leftAct_gen_mul]
    exact congrArg (push g) ih

theorem ev_push (g : Gen) (w : List Gen) : ev (push g w) = gen g * ev w := by
  have hby : ∀ w, ev (.a :: .x :: w) = gen .b * ev (.y :: w) := fun w => by
    rw [ev_cons, ev_cons, ev_cons, ← mul_assoc, rel_ax, mul_assoc]
  have hdy : ∀ w, ev (.c :: .x :: w) = gen .d * ev (.y :: w) := fun w => by
    rw [ev_cons, ev_cons, ev_cons, ← mul_assoc, rel_cx, mul_assoc]
  have hbv : ∀ w, ev (.a :: .u :: w) = gen .b * ev (.v :: w) := fun w => by
    rw [ev_cons, ev_cons, ev_cons, ← mul_assoc, rel_au, mul_assoc]
  rcases w with _ | ⟨h, w⟩
  · cases g <;> exact ev_cons _ _
  · cases g
    case b => cases h <;> first | exact hby w | exact hbv w | exact ev_cons _ _
    case d => cases h <;> first | exact hdy w | exact ev_cons _ _
    all_goals exact ev_cons _ _

/-- The normal form of an element. -/
def nf (m : Malcev) : List Gen := leftAct m []

theorem nf_ev (l : List Gen) : nf (ev l) = l.foldr push [] := leftAct_ev l []

theorem ev_nf (m : Malcev) : ev (nf m) = m := by
  obtain ⟨l, rfl⟩ := exists_ev m
  rw [nf_ev]
  induction l with
  | nil => rfl
  | cons g l ih => rw [List.foldr_cons, ev_push, ih, ev_cons]

theorem nf_injective : Function.Injective nf := fun p q h => by
  rw [← ev_nf p, ← ev_nf q, h]

/-! ### Cancellation -/

theorem foldr_push_injective (l : List Gen) : Function.Injective fun w => l.foldr push w := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons g l ih =>
    intro w w' h
    have h' : push g (l.foldr push w) = push g (l.foldr push w') := h
    exact ih (push_injective g h')

theorem mul_left_cancel' (p q r : Malcev) (h : p * q = p * r) : q = r := by
  obtain ⟨l, rfl⟩ := exists_ev p
  have key : ∀ m, nf (ev l * m) = l.foldr push (nf m) := fun m => by
    rw [← leftAct_ev l (nf m)]
    change leftAct (ev l * m) [] = _
    rw [map_mul]
    rfl
  have h' := congrArg nf h
  rw [key, key] at h'
  exact nf_injective (foldr_push_injective l h')

/-- The exchange of `a, x` and `b, y` and `c, u` and `d, v`. -/
def swap : Gen → Gen
  | .a => .x | .x => .a | .b => .y | .y => .b | .c => .u | .u => .c | .d => .v | .v => .d

theorem swap_swap (g : Gen) : swap (swap g) = g := by cases g <;> rfl

/-- Reversing words and exchanging the letters by `swap` is an anti-automorphism. -/
def rev : Malcev →* Malcevᵐᵒᵖ :=
  PresentedMonoid.lift (fun g => MulOpposite.op (gen (swap g))) (by
    intro p q h
    cases h <;> rw [map_mul, map_mul]
    · exact congrArg MulOpposite.op rel_ax
    · exact congrArg MulOpposite.op rel_au
    · exact congrArg MulOpposite.op rel_cx)

@[simp] theorem rev_gen (g : Gen) : rev (gen g) = MulOpposite.op (gen (swap g)) := rfl

theorem rev_rev (m : Malcev) : (rev (rev m).unop).unop = m := by
  obtain ⟨l, rfl⟩ := exists_ev m
  induction l with
  | nil => rw [ev_nil, map_one, MulOpposite.unop_one, map_one, MulOpposite.unop_one]
  | cons g l ih =>
    rw [ev_cons, map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ih, rev_gen,
      MulOpposite.unop_op, rev_gen, MulOpposite.unop_op, swap_swap]

theorem mul_right_cancel' (p q r : Malcev) (h : q * p = r * p) : q = r := by
  have h' : (rev p).unop * (rev q).unop = (rev p).unop * (rev r).unop := by
    rw [← MulOpposite.unop_mul, ← MulOpposite.unop_mul, ← map_mul, ← map_mul, h]
  have h'' := mul_left_cancel' _ _ _ h'
  rw [← rev_rev q, ← rev_rev r, h'']

/-! ### The monoid lies in no group -/

theorem group_relation {G : Type*} [Group G] {a b c d x y u v : G} (h₁ : a * x = b * y)
    (h₂ : c * x = d * y) (h₃ : a * u = b * v) : c * u = d * v := by
  have e₁ : b⁻¹ * a = y * x⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₁, mul_inv_cancel_right]
  have e₂ : d⁻¹ * c = y * x⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₂, mul_inv_cancel_right]
  have e₃ : b⁻¹ * a = v * u⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₃, mul_inv_cancel_right]
  have e₄ : c = d * (v * u⁻¹) := inv_mul_eq_iff_eq_mul.mp (by rw [e₂, ← e₁, e₃])
  rw [e₄, mul_assoc, inv_mul_cancel_right]

theorem cu_ne_dv : gen .c * gen .u ≠ gen .d * gen .v := by
  intro h
  have h' : ev [.c, .u] = ev [.d, .v] := by
    rw [ev_cons, ev_cons, ev_cons, ev_cons, ev_nil, mul_one, mul_one, h]
  have h'' := congrArg nf h'
  rw [nf_ev, nf_ev] at h''
  exact absurd h'' (by decide)

theorem not_embeddable {G : Type*} [Group G] (f : Malcev →ₙ* G) : ¬ Function.Injective f := by
  intro hf
  refine cu_ne_dv (hf ?_)
  rw [map_mul, map_mul]
  refine group_relation (a := f (gen .a)) (b := f (gen .b)) (x := f (gen .x)) (y := f (gen .y))
    ?_ ?_ ?_
  · rw [← map_mul, ← map_mul, rel_ax]
  · rw [← map_mul, ← map_mul, rel_cx]
  · rw [← map_mul, ← map_mul, rel_au]

/-! ### Signs and letters -/

/-- The letters `α, g, y, v` and `γ₊, γ₋`. -/
inductive Letter
  | al | g | y | v | gam (s : Bool)
  deriving DecidableEq, Fintype

/-- The letters by which a generator acts at a point of sign `s`. -/
def block : Gen → Bool → List Letter
  | .a, _ => [.al]
  | .b, _ => [.al, .g]
  | .c, s => [.gam s]
  | .d, s => [.gam s, .g]
  | .x, _ => [.g, .y]
  | .y, _ => [.y]
  | .u, _ => [.g, .v]
  | .v, _ => [.v]

/-- What a generator does to the sign. -/
def sgn : Gen → Bool → Bool
  | .a, _ => true
  | .b, _ => true
  | .u, s => !s
  | _, s => s

/-- What a word does to the sign.  Words act from the right end. -/
def out : List Gen → Bool → Bool
  | [], s => s
  | g :: w, s => sgn g (out w s)

/-- The letters by which a word acts at a point of sign `s`. -/
def code : List Gen → Bool → List Letter
  | [], _ => []
  | g :: w, s => block g (out w s) ++ code w s

theorem length_code (w : List Gen) (s : Bool) : (code w s).length ≤ 2 * w.length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons g w ih =>
    have hb : (block g (out w s)).length ≤ 2 := by cases g <;> simp [block]
    simp only [code, List.length_append, List.length_cons]
    omega

/-- A generator may stand before a normal word. -/
def Fits : Gen → List Gen → Prop
  | .b, .y :: _ => False
  | .b, .v :: _ => False
  | .d, .y :: _ => False
  | _, _ => True

/-- Words without `b y`, `b v`, `d y`. -/
def Normal : List Gen → Prop
  | [] => True
  | g :: w => Fits g w ∧ Normal w

theorem Normal.fits {g : Gen} {w : List Gen} (h : Normal (g :: w)) : Fits g w := And.left h

theorem Normal.of_cons {g : Gen} {w : List Gen} (h : Normal (g :: w)) : Normal w := And.right h

theorem normal_push (g : Gen) {w : List Gen} (hw : Normal w) : Normal (push g w) := by
  rcases w with _ | ⟨h, w⟩
  · cases g <;> exact And.intro trivial trivial
  · cases g
    case b =>
      cases h <;> first
        | exact And.intro trivial (And.intro trivial hw.of_cons)
        | exact And.intro trivial hw
    case d =>
      cases h <;> first
        | exact And.intro trivial (And.intro trivial hw.of_cons)
        | exact And.intro trivial hw
    all_goals exact And.intro trivial hw

theorem normal_nf (m : Malcev) : Normal (nf m) := by
  obtain ⟨l, rfl⟩ := exists_ev m
  rw [nf_ev]
  induction l with
  | nil => exact trivial
  | cons g l ih => exact normal_push g ih

/-! ### The letters determine the normal word -/

theorem eq_nil_of_code_eq_nil {w : List Gen} {s : Bool} (h : code w s = []) : w = [] := by
  rcases w with _ | ⟨p, w⟩
  · rfl
  · cases p <;> simp [code, block] at h

theorem starts_y {w : List Gen} {s : Bool} {L : List Letter} (h : code w s = Letter.y :: L) :
    ∃ r : List Gen, w = Gen.y :: r ∧ code r s = L := by
  rcases w with _ | ⟨p, w⟩
  · simp [code] at h
  · cases p <;> simp [code, block] at h
    exact ⟨w, rfl, h⟩

theorem starts_v {w : List Gen} {s : Bool} {L : List Letter} (h : code w s = Letter.v :: L) :
    ∃ r : List Gen, w = Gen.v :: r ∧ code r s = L := by
  rcases w with _ | ⟨p, w⟩
  · simp [code] at h
  · cases p <;> simp [code, block] at h
    exact ⟨w, rfl, h⟩

theorem starts_g {w : List Gen} {s : Bool} {L : List Letter} (h : code w s = Letter.g :: L) :
    (∃ r : List Gen, w = Gen.x :: r ∧ Letter.y :: code r s = L) ∨
      ∃ r : List Gen, w = Gen.u :: r ∧ Letter.v :: code r s = L := by
  rcases w with _ | ⟨p, w⟩
  · simp [code] at h
  · cases p <;> simp [code, block] at h
    · exact Or.inl ⟨w, rfl, h⟩
    · exact Or.inr ⟨w, rfl, h⟩

/-- `α g y` comes from `a x` and `α g v` from `a u`, since `b y` and `b v` are not normal. -/
theorem not_normal_b {w w' : List Gen} {s : Bool} (h : code w s = Letter.g :: code w' s) :
    ¬ Normal (Gen.b :: w') := by
  intro hn
  rcases starts_g h with ⟨r, -, h'⟩ | ⟨r, -, h'⟩
  · obtain ⟨r', rfl, -⟩ := starts_y h'.symm
    exact hn.fits
  · obtain ⟨r', rfl, -⟩ := starts_v h'.symm
    exact hn.fits

/-- `γ g y` comes from `c x`, but `γ g v` comes from `c u` or `d v`. -/
theorem normal_d {w w' : List Gen} {s : Bool} (h : code w s = Letter.g :: code w' s)
    (hn : Normal (Gen.d :: w')) :
    ∃ r r' : List Gen, w = Gen.u :: r ∧ w' = Gen.v :: r' ∧ code r s = code r' s := by
  rcases starts_g h with ⟨r, -, h'⟩ | ⟨r, hr, h'⟩
  · obtain ⟨r', rfl, -⟩ := starts_y h'.symm
    exact (hn.fits : False).elim
  · obtain ⟨r', rfl, h''⟩ := starts_v h'.symm
    exact ⟨r, r', hr, rfl, h''.symm⟩

theorem code_tail {p : Gen} {w w' : List Gen} {s : Bool}
    (h : code (p :: w) s = code (p :: w') s) : code w s = code w' s := by
  have hl : (block p (out w s)).length = (block p (out w' s)).length := by cases p <;> rfl
  have h' : block p (out w s) ++ code w s = block p (out w' s) ++ code w' s := h
  exact List.append_inj_right h' hl

/-- Two words with different first letters and the same code. -/
theorem heads {p q : Gen} {w w' : List Gen} {s : Bool} (h : code (p :: w) s = code (q :: w') s)
    (hpq : p ≠ q) :
    (p = Gen.a ∧ q = Gen.b ∧ code w s = Letter.g :: code w' s) ∨
    (p = Gen.b ∧ q = Gen.a ∧ code w' s = Letter.g :: code w s) ∨
    (p = Gen.c ∧ q = Gen.d ∧ out w s = out w' s ∧ code w s = Letter.g :: code w' s) ∨
    (p = Gen.d ∧ q = Gen.c ∧ out w' s = out w s ∧ code w' s = Letter.g :: code w s) := by
  cases p <;> cases q <;> first
    | exact absurd rfl hpq
    | (exfalso; simp [code, block] at h; done)
    | (simp [code, block] at h; exact Or.inl ⟨rfl, rfl, h⟩)
    | (simp [code, block] at h; exact Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩))
    | (simp [code, block] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h.1, h.2⟩)))
    | (simp [code, block] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h.1.symm, h.2.symm⟩)))

/-- After `c u` and `d v` the signs that are read differ. -/
theorem out_u_ne_out_v (r : List Gen) (s : Bool) : out (Gen.u :: r) s ≠ out (Gen.v :: r) s := by
  change (!(out r s)) ≠ out r s
  cases out r s <;> decide

/-- **The letters by which a normal word acts determine the word**, for each sign. -/
theorem code_inj (s : Bool) : ∀ (n : ℕ) (w w' : List Gen), w.length ≤ n → w'.length ≤ n →
    Normal w → Normal w' → code w s = code w' s → w = w' := by
  intro n
  induction n with
  | zero =>
    intro w w' hl hl' _ _ _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl),
      List.length_eq_zero_iff.mp (Nat.le_zero.mp hl')]
  | succ n ih =>
    intro w w' hl hl' hn hn' h
    rcases w with _ | ⟨p, w⟩
    · exact (eq_nil_of_code_eq_nil h.symm).symm
    rcases w' with _ | ⟨q, w'⟩
    · exact eq_nil_of_code_eq_nil h
    have hw : w.length ≤ n := Nat.le_of_succ_le_succ hl
    have hw' : w'.length ≤ n := Nat.le_of_succ_le_succ hl'
    by_cases hpq : p = q
    · subst hpq
      rw [ih w w' hw hw' hn.of_cons hn'.of_cons (code_tail h)]
    rcases heads h hpq with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, eo, e⟩ | ⟨rfl, rfl, eo, e⟩
    · exact (not_normal_b e hn').elim
    · exact (not_normal_b e hn).elim
    · obtain ⟨r, r', rfl, rfl, e'⟩ := normal_d e hn'
      have hr : r = r' := ih r r' (Nat.le_of_succ_le hw) (Nat.le_of_succ_le hw')
        hn.of_cons.of_cons hn'.of_cons.of_cons e'
      subst hr
      exact (out_u_ne_out_v _ s eo).elim
    · obtain ⟨r, r', rfl, rfl, e'⟩ := normal_d e hn
      have hr : r = r' := ih r r' (Nat.le_of_succ_le hw') (Nat.le_of_succ_le hw)
        hn'.of_cons.of_cons hn.of_cons.of_cons e'
      subst hr
      exact (out_u_ne_out_v _ s eo).elim

/-! ### A finite group in which short words stay different -/

/-- The words of length at most `n`. -/
abbrev Short (n : ℕ) : Type := {l : List Letter // l.length ≤ n}

instance finite_short (n : ℕ) : Finite (Short n) := (List.finite_length_le Letter n).to_subtype

theorem exists_letterPerm (n : ℕ) (t : Letter) : ∃ σ : Equiv.Perm (Short n),
    ∀ (l : List Letter) (h : l.length < n), σ ⟨l, h.le⟩ = ⟨t :: l, h⟩ := by
  haveI : Finite {l : List Letter // l.length < n} := (List.finite_length_lt Letter n).to_subtype
  let f : {l : List Letter // l.length < n} → Short n := fun l => ⟨l.1, l.2.le⟩
  let g : {l : List Letter // l.length < n} → Short n := fun l => ⟨t :: l.1, l.2⟩
  have hf : Function.Injective f := fun p q h => by
    have h' : (f p).1 = (f q).1 := congrArg Subtype.val h
    exact Subtype.ext h'
  have hg : Function.Injective g := fun p q h => by
    have h' : t :: p.1 = t :: q.1 := congrArg Subtype.val h
    exact Subtype.ext (List.cons.inj h').2
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, fun l h => hσ ⟨l, h⟩⟩

/-- A permutation that puts the letter `t` in front of every word shorter than `n`. -/
noncomputable def letterPerm (n : ℕ) (t : Letter) : Equiv.Perm (Short n) :=
  (exists_letterPerm n t).choose

theorem letterPerm_apply (n : ℕ) (t : Letter) (l : List Letter) (h : l.length < n) :
    letterPerm n t ⟨l, h.le⟩ = ⟨t :: l, h⟩ :=
  (exists_letterPerm n t).choose_spec l h

/-- The permutation given by a word. -/
noncomputable def wordPerm (n : ℕ) (L : List Letter) : Equiv.Perm (Short n) :=
  (L.map (letterPerm n)).prod

@[simp] theorem wordPerm_nil (n : ℕ) : wordPerm n [] = 1 := rfl

theorem wordPerm_cons (n : ℕ) (t : Letter) (L : List Letter) :
    wordPerm n (t :: L) = letterPerm n t * wordPerm n L := by
  rw [wordPerm, List.map_cons, List.prod_cons, wordPerm]

theorem wordPerm_append (n : ℕ) (L L' : List Letter) :
    wordPerm n (L ++ L') = wordPerm n L * wordPerm n L' := by
  rw [wordPerm, List.map_append, List.prod_append, wordPerm, wordPerm]

theorem wordPerm_apply_nil (n : ℕ) (L : List Letter) (h : L.length ≤ n) :
    wordPerm n L ⟨[], Nat.zero_le n⟩ = ⟨L, h⟩ := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have h' : L.length < n := h
    rw [wordPerm_cons, Equiv.Perm.mul_apply, ih h'.le]
    exact letterPerm_apply n t L h'

theorem wordPerm_injOn {n : ℕ} {L L' : List Letter} (h : L.length ≤ n) (h' : L'.length ≤ n)
    (e : wordPerm n L = wordPerm n L') : L = L' := by
  have e' := wordPerm_apply_nil n L h
  rw [e, wordPerm_apply_nil n L' h'] at e'
  exact (congrArg Subtype.val e').symm

theorem wordPerm_regroup (n : ℕ) (t₁ t₂ t₃ : Letter) (q : Equiv.Perm (Short n)) :
    wordPerm n [t₁] * (wordPerm n [t₂, t₃] * q) = wordPerm n [t₁, t₂] * (wordPerm n [t₃] * q) := by
  simp only [wordPerm_cons, wordPerm_nil, mul_one, mul_assoc]

/-! ### The finite models -/

/-- The finite set `Q × {+, -}`. -/
abbrev Model (n : ℕ) : Type := Equiv.Perm (Short n) × Bool

/-- The eight maps. -/
noncomputable def genAct (n : ℕ) (g : Gen) (z : Model n) : Model n :=
  (wordPerm n (block g z.2) * z.1, sgn g z.2)

/-- `genAct n g` as a member of the monoid of all maps of `Model n` to itself. -/
noncomputable def genEnd (n : ℕ) (g : Gen) : Function.End (Model n) := genAct n g

/-- **The action of Malcev's monoid on a finite set.** -/
noncomputable def model (n : ℕ) : Malcev →* Function.End (Model n) :=
  PresentedMonoid.lift (genEnd n) (by
    intro p q h
    cases h <;> (rw [map_mul, map_mul]; refine funext fun z => ?_)
    · change genAct n .a (genAct n .x z) = genAct n .b (genAct n .y z)
      exact Prod.ext (wordPerm_regroup n .al .g .y z.1) rfl
    · change genAct n .c (genAct n .x z) = genAct n .d (genAct n .y z)
      exact Prod.ext (wordPerm_regroup n (.gam z.2) .g .y z.1) rfl
    · change genAct n .a (genAct n .u z) = genAct n .b (genAct n .v z)
      exact Prod.ext (wordPerm_regroup n .al .g .v z.1) rfl)

theorem model_ev (n : ℕ) (w : List Gen) (q : Equiv.Perm (Short n)) (s : Bool) :
    model n (ev w) (q, s) = (wordPerm n (code w s) * q, out w s) := by
  induction w with
  | nil =>
    rw [ev_nil, map_one]
    exact Prod.ext (one_mul q).symm rfl
  | cons g w ih =>
    rw [ev_cons, map_mul]
    change genAct n g (model n (ev w) (q, s)) = _
    rw [ih]
    change (wordPerm n (block g (out w s)) * (wordPerm n (code w s) * q), sgn g (out w s)) =
      (wordPerm n (block g (out w s) ++ code w s) * q, sgn g (out w s))
    rw [wordPerm_append, mul_assoc]

theorem model_apply (n : ℕ) (m : Malcev) (z : Model n) :
    model n m z = (wordPerm n (code (nf m) z.2) * z.1, out (nf m) z.2) := by
  have h := model_ev n (nf m) z.1 z.2
  rw [ev_nf] at h
  exact h

/-- Different elements with short normal forms move every point differently. -/
theorem model_apply_ne {n : ℕ} {m m' : Malcev} (h : 2 * (nf m).length ≤ n)
    (h' : 2 * (nf m').length ≤ n) (hne : m ≠ m') (z : Model n) : model n m z ≠ model n m' z := by
  intro e
  rw [model_apply, model_apply] at e
  have e₁ := mul_right_cancel (Prod.ext_iff.mp e).1
  have e₂ := wordPerm_injOn ((length_code _ _).trans h) ((length_code _ _).trans h') e₁
  exact hne (nf_injective
    (code_inj z.2 n (nf m) (nf m') (by omega) (by omega) (normal_nf m) (normal_nf m') e₂))

/-- Every element of the monoid is at most two-to-one in every model. -/
theorem ncard_fibre_le (n : ℕ) (m : Malcev) (z : Model n) : {w | model n m w = z}.ncard ≤ 2 := by
  have h : {w | model n m w = z}.ncard ≤ (Set.univ : Set Bool).ncard := by
    refine Set.ncard_le_ncard_of_injOn Prod.snd (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
    intro p hp q hq hpq
    have hp' : model n m p = z := hp
    have hq' : model n m q = z := hq
    have e : model n m p = model n m q := hp'.trans hq'.symm
    rw [model_apply, model_apply, hpq] at e
    exact Prod.ext (mul_left_cancel (Prod.ext_iff.mp e).1) hpq
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h

/-- **Malcev's monoid acts on finite sets, without any error**, so that finitely many given elements
move every point differently and every element is at most two-to-one. -/
theorem exists_finite_model (K : Finset Malcev) :
    ∃ (D : Type) (_ : Finite D) (_ : Nonempty D) (σ : Malcev →* Function.End D),
      (∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → ∀ z : D, σ k₁ z ≠ σ k₂ z) ∧
      ∀ (m : Malcev) (z : D), {w | σ m w = z}.ncard ≤ 2 := by
  let n := K.sup fun m => 2 * (nf m).length
  have hn : ∀ k ∈ K, 2 * (nf k).length ≤ n := fun k hk =>
    Finset.le_sup (f := fun m => 2 * (nf m).length) hk
  exact ⟨Model n, inferInstance, inferInstance, model n,
    fun k₁ h₁ k₂ h₂ hne z => model_apply_ne (hn k₁ h₁) (hn k₂ h₂) hne z, ncard_fibre_le n⟩

/-- **Malcev's monoid is strongly sofic.** -/
theorem isStronglySofic : IsStronglySofic Malcev := by
  intro K
  refine ⟨2, one_le_two, fun ε hε => ?_⟩
  obtain ⟨D, hD, hD', σ, hsep, hfib⟩ := exists_finite_model K
  refine ⟨D, hD, hD', fun m => σ m, map_one σ, ?_, ?_, fun k _ z => hfib k z⟩
  · intro k₁ _ k₂ _
    have h : {z | σ (k₁ * k₂) z ≠ (σ k₁ ∘ σ k₂) z} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have hz' : σ (k₁ * k₂) z ≠ (σ k₁ ∘ σ k₂) z := hz
      refine hz' ?_
      rw [map_mul]
      rfl
    change (({z | σ (k₁ * k₂) z ≠ (σ k₁ ∘ σ k₂) z}.ncard : ℕ) : ℝ) / Nat.card D ≤ ε
    rw [h, Set.ncard_empty, Nat.cast_zero, zero_div]
    exact hε.le
  · intro k₁ h₁ k₂ h₂ hne
    have h : {z | σ k₁ z ≠ σ k₂ z} = Set.univ :=
      Set.eq_univ_of_forall fun z => hsep k₁ h₁ k₂ h₂ hne z
    have hc : (Nat.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    change 1 - ε ≤ (({z | σ k₁ z ≠ σ k₂ z}.ncard : ℕ) : ℝ) / Nat.card D
    rw [h, Set.ncard_univ, div_self hc]
    linarith

end MalcevMonoid

/-- **Question 1 of arXiv:2410.17688v2**: there is a cancellative strongly sofic monoid which is not
embeddable in a group. -/
theorem exists_cancellative_stronglySofic_not_embeddable :
    ∃ (M : Type) (_ : Monoid M),
      (∀ p q r : M, p * q = p * r → q = r) ∧ (∀ p q r : M, q * p = r * p → q = r) ∧
      IsStronglySofic M ∧
      ∀ (G : Type*) [Group G] (f : M →ₙ* G), ¬ Function.Injective f :=
  ⟨MalcevMonoid.Malcev, inferInstance, MalcevMonoid.mul_left_cancel',
    MalcevMonoid.mul_right_cancel', MalcevMonoid.isStronglySofic,
    fun _ _ f => MalcevMonoid.not_embeddable f⟩

end GroupApproximation
