import GroupApproximation.OrderableLaws.BiPreorder
import GroupApproximation.OrderableLaws.Ladder

/-!
# Groups of automorphisms of a complete linear order without long ladders

Let a finitely generated group act on a complete linear order `X` with largest point `⊤`, such that no point between some `x₀ < ⊤` and
`⊤` is fixed by the whole group.  If no two elements have a long ladder of fixed points, then the group maps onto `ℤ`
(`exists_hom_int_of_no_ladder`).

An element is *quiet* if it has fixed points as close to `⊤` as we like.  Without long ladders the quiet elements form a normal
subgroup (`exists_ladder`), and all others move every point near `⊤` in one direction.  This gives a total preorder that is
invariant from both sides.
-/

namespace GroupApproximation.OrderableLaws

variable {X : Type*} [CompleteLinearOrder X]

/-- The set of the common fixed points of the subgroup `J`. -/
def fixedBy (J : Subgroup (X ≃o X)) : Set X := {x | ∀ g ∈ J, g x = x}

theorem sInf_mem_fixedBy {J : Subgroup (X ≃o X)} {s : Set X} (hs : s ⊆ fixedBy J) : sInf s ∈ fixedBy J := by
  intro g hg
  rw [OrderIso.map_sInf, sInf_eq_iInf]
  exact biInf_congr fun x hx => hs hx g hg

theorem sSup_mem_fixedBy {J : Subgroup (X ≃o X)} {s : Set X} (hs : s ⊆ fixedBy J) : sSup s ∈ fixedBy J := by
  intro g hg
  rw [OrderIso.map_sSup, sSup_eq_iSup]
  exact biSup_congr fun x hx => hs hx g hg

theorem exists_ne_of_notMem {J : Subgroup (X ≃o X)} {x : X} (h : x ∉ fixedBy J) : ∃ g ∈ J, g x ≠ x := by
  by_contra hno
  exact h fun g hg => not_not.1 fun h1 => hno ⟨g, hg, h1⟩

theorem lt_top_iff_apply (g : X ≃o X) {x : X} : g x < ⊤ ↔ x < ⊤ := by
  have h := g.lt_iff_lt (x := x) (y := ⊤)
  rwa [OrderIso.map_top] at h

/-- One step of the ladder: from a fixed point `s` of `P` to the next fixed point `c` of `Q`. -/
theorem next_step {P Q : Subgroup (X ≃o X)} {x₀ s : X} (hQ : ∀ x < (⊤ : X), ∃ t, x ≤ t ∧ t < ⊤ ∧ t ∈ fixedBy Q)
    (hno : ∀ t, x₀ ≤ t → t < ⊤ → ¬ (t ∈ fixedBy P ∧ t ∈ fixedBy Q)) (hs : x₀ ≤ s ∧ s < ⊤ ∧ s ∈ fixedBy P) :
    ∃ a c : X, s < a ∧ a < c ∧ (x₀ ≤ c ∧ c < ⊤ ∧ c ∈ fixedBy Q) ∧ (∀ t, s ≤ t → t < c → t ∉ fixedBy Q) ∧
      ∀ t, a ≤ t → t ≤ c → t ∉ fixedBy P := by
  obtain ⟨hs0, hs1, hsP⟩ := hs
  obtain ⟨t₀, ht1, ht2, ht3⟩ := hQ s hs1
  -- the first fixed point of `Q` after `s`
  have hcQ : sInf {t | s ≤ t ∧ t ∈ fixedBy Q} ∈ fixedBy Q := sInf_mem_fixedBy fun t ht => ht.2
  have hsc : s ≤ sInf {t | s ≤ t ∧ t ∈ fixedBy Q} := le_sInf fun t ht => ht.1
  have hct : sInf {t | s ≤ t ∧ t ∈ fixedBy Q} < ⊤ := lt_of_le_of_lt (sInf_le ⟨ht1, ht3⟩) ht2
  have hcmin : ∀ t, s ≤ t → t < sInf {t | s ≤ t ∧ t ∈ fixedBy Q} → t ∉ fixedBy Q := fun t h1 h2 h3 =>
    absurd h2 (not_lt.2 (sInf_le ⟨h1, h3⟩))
  generalize sInf {t | s ≤ t ∧ t ∈ fixedBy Q} = c at hcQ hsc hct hcmin
  have hcP : c ∉ fixedBy P := fun h => hno c (le_trans hs0 hsc) hct ⟨h, hcQ⟩
  -- the last fixed point of `P` before `c`
  have hdP : sSup {t | t ≤ c ∧ t ∈ fixedBy P} ∈ fixedBy P := sSup_mem_fixedBy fun t ht => ht.2
  have hdc : sSup {t | t ≤ c ∧ t ∈ fixedBy P} ≤ c := sSup_le fun t ht => ht.1
  have hsd : s ≤ sSup {t | t ≤ c ∧ t ∈ fixedBy P} := le_sSup ⟨hsc, hsP⟩
  have hdmax : ∀ t, t ≤ c → t ∈ fixedBy P → t ≤ sSup {t | t ≤ c ∧ t ∈ fixedBy P} := fun t h1 h2 => le_sSup ⟨h1, h2⟩
  generalize sSup {t | t ≤ c ∧ t ∈ fixedBy P} = d at hdP hdc hsd hdmax
  have hdc' : d < c := lt_of_le_of_ne hdc fun e => hcP (e ▸ hdP)
  -- an element of `P` that moves `c` to the left; it does not pass `d`
  obtain ⟨g, hg, hgc⟩ : ∃ g ∈ P, g c < c := by
    obtain ⟨g, hg, hne⟩ := exists_ne_of_notMem hcP
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨g, hg, h⟩
    · refine ⟨g⁻¹, P.inv_mem hg, ?_⟩
      have h1 := (g⁻¹).lt_iff_lt.2 h
      rwa [RelIso.inv_apply_self] at h1
  have hdg : d < g c := by
    have h := g.lt_iff_lt.2 hdc'
    rwa [hdP g hg] at h
  exact ⟨g c, c, lt_of_le_of_lt hsd hdg, hgc, ⟨le_trans hs0 hsc, hct, hcQ⟩, hcmin, fun t h1 h2 h3 =>
    absurd (hdmax t h2 h3) (not_le.2 (lt_of_lt_of_le hdg h1))⟩

/-- **Ladders exist.**  If two groups both have fixed points as close to `⊤` as we like, but no common fixed points near `⊤`, then
there are ladders of every length, with one element of each of the two groups. -/
theorem exists_ladder (J : Bool → Subgroup (X ≃o X)) {x₀ : X} (hx₀ : x₀ < ⊤)
    (hJ : ∀ b, ∀ x < (⊤ : X), ∃ t, x ≤ t ∧ t < ⊤ ∧ t ∈ fixedBy (J b))
    (hno : ∀ t, x₀ ≤ t → t < ⊤ → ¬ ∀ b, t ∈ fixedBy (J b)) (M : ℕ) :
    ∃ (f : Bool → X ≃o X) (a s : ℕ → X), (∀ b, f b ∈ J b) ∧ Ladder f a s M := by
  classical
  have hno' : ∀ b, ∀ t, x₀ ≤ t → t < ⊤ → ¬ (t ∈ fixedBy (J (!b)) ∧ t ∈ fixedBy (J b)) := by
    intro b t h1 h2 h3
    apply hno t h1 h2
    intro b'
    by_cases hb : b' = b
    · rw [hb]; exact h3.2
    · rw [Bool.eq_not_iff.2 hb]; exact h3.1
  have hstep : ∀ (b : Bool) (s : X), ∃ a c : X, (x₀ ≤ s ∧ s < ⊤ ∧ s ∈ fixedBy (J (!b))) → s < a ∧ a < c ∧
      (x₀ ≤ c ∧ c < ⊤ ∧ c ∈ fixedBy (J b)) ∧ (∀ t, s ≤ t → t < c → t ∉ fixedBy (J b)) ∧
      ∀ t, a ≤ t → t ≤ c → t ∉ fixedBy (J (!b)) := by
    intro b s
    by_cases hs : x₀ ≤ s ∧ s < ⊤ ∧ s ∈ fixedBy (J (!b))
    · obtain ⟨a, c, h⟩ := next_step (hJ b) (hno' b) hs
      exact ⟨a, c, fun _ => h⟩
    · exact ⟨s, s, fun h => absurd h hs⟩
  choose A C hAC using hstep
  obtain ⟨s₀, hs1, hs2, hs3⟩ := hJ true x₀ hx₀
  let s : ℕ → X := fun n => Nat.rec s₀ (fun i x => C i.bodd x) n
  let a : ℕ → X := fun n => Nat.casesOn n s₀ fun i => A i.bodd (s i)
  have hsucc : ∀ i, s (i + 1) = C i.bodd (s i) := fun i => rfl
  have hasucc : ∀ i, a (i + 1) = A i.bodd (s i) := fun i => rfl
  have hinv : ∀ i, x₀ ≤ s i ∧ s i < ⊤ ∧ s i ∈ fixedBy (J (!i.bodd)) := by
    intro i
    induction i with
    | zero => exact ⟨hs1, hs2, hs3⟩
    | succ i ih =>
      rw [hsucc, Nat.bodd_succ, Bool.not_not]
      exact (hAC i.bodd (s i) ih).2.2.1
  have hfree : ∀ i, 0 < i → ∀ t, a i ≤ t → t ≤ a (i + 1) → t ∉ fixedBy (J i.bodd) := by
    intro i hi t h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
    have k1 := hAC r.bodd (s r) (hinv r)
    have k2 := hAC (r + 1).bodd (s (r + 1)) (hinv (r + 1))
    rcases le_total t (s (r + 1)) with h3 | h3
    · have h4 := k1.2.2.2.2 t h1 h3
      rwa [← Nat.bodd_succ] at h4
    · exact k2.2.2.2.1 t h3 (lt_of_le_of_lt h2 k2.2.1)
  have hord : ∀ i, s i < a (i + 1) ∧ a (i + 1) < s (i + 1) := fun i =>
    ⟨(hAC i.bodd (s i) (hinv i)).1, (hAC i.bodd (s i) (hinv i)).2.1⟩
  have hle : ∀ i, 0 < i → a i ≤ a (i + 1) := by
    intro i hi
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
    exact (lt_trans (hord r).2 (hord (r + 1)).1).le
  have hone : ∀ b, ∃ j ∈ J b, ∀ i ∈ (Finset.range M).filter (fun i => 0 < i ∧ i.bodd = b),
      j (a (i + 1)) < a i ∨ a (i + 1) < j (a i) := by
    intro b
    refine displace (J b) _ (fun i => a i) (fun i => a (i + 1)) fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.1 hi).2
    refine ⟨hle i hi1, fun t h1 h2 => ?_⟩
    have h3 := hfree i hi1 t h1 h2
    rw [hi2] at h3
    exact exists_ne_of_notMem h3
  choose f hf hfd using hone
  refine ⟨f, a, s, hf, ⟨fun i => (hord i).2, fun i => (hord i).1, fun i => (hinv i).2.2 _ (hf _), fun i hi hiM t h1 h2 => ?_⟩⟩
  exact ne_of_displaced (hfd i.bodd i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hiM, hi, rfl⟩)) h1 h2

/-! ### Quiet elements and the preorder -/

/-- The automorphism `g` has fixed points below `⊤` as close to `⊤` as we like. -/
def Quiet (g : X ≃o X) : Prop := ∀ x < (⊤ : X), ∃ t, x ≤ t ∧ t < ⊤ ∧ g t = t

/-- The automorphism `g` moves all points near `⊤` up. -/
def Up (g : X ≃o X) : Prop := ∃ x < (⊤ : X), ∀ t, x ≤ t → t < ⊤ → t < g t

theorem Quiet.one (h : ∃ x : X, x < ⊤) : Quiet (1 : X ≃o X) := fun x hx => ⟨x, le_rfl, hx, rfl⟩

theorem Quiet.inv {g : X ≃o X} (h : Quiet g) : Quiet g⁻¹ := fun x hx => by
  obtain ⟨t, h1, h2, h3⟩ := h x hx
  exact ⟨t, h1, h2, inv_fix h3⟩

theorem Up.mul {g h : X ≃o X} (hg : Up g) (hh : Up h) : Up (g * h) := by
  obtain ⟨x, hx, h1⟩ := hg
  obtain ⟨y, hy, h2⟩ := hh
  refine ⟨max x y, max_lt hx hy, fun t ht ht' => ?_⟩
  have h3 := h2 t (le_trans (le_max_right _ _) ht) ht'
  rw [RelIso.mul_apply]
  exact lt_trans h3 (h1 (h t) (le_trans (le_trans (le_max_left _ _) ht) h3.le) ((lt_top_iff_apply h).2 ht'))

theorem Up.conj {g : X ≃o X} (hg : Up g) (k : X ≃o X) : Up (k * g * k⁻¹) := by
  obtain ⟨x, hx, h1⟩ := hg
  refine ⟨k x, (lt_top_iff_apply k).2 hx, fun t ht ht' => ?_⟩
  have h2 : x ≤ k⁻¹ t := by
    have h := (k⁻¹).monotone ht
    rwa [RelIso.inv_apply_self] at h
  have h3 := k.lt_iff_lt.2 (h1 (k⁻¹ t) h2 ((lt_top_iff_apply k⁻¹).2 ht'))
  rwa [RelIso.apply_inv_self] at h3

theorem Quiet.conj {g : X ≃o X} (hg : Quiet g) (k : X ≃o X) : Quiet (k * g * k⁻¹) := by
  intro x hx
  obtain ⟨t, h1, h2, h3⟩ := hg (k⁻¹ x) ((lt_top_iff_apply k⁻¹).2 hx)
  refine ⟨k t, ?_, (lt_top_iff_apply k).2 h2, ?_⟩
  · have h := k.monotone h1
    rwa [RelIso.apply_inv_self] at h
  · rw [RelIso.mul_apply, RelIso.mul_apply, RelIso.inv_apply_self, h3]

theorem Up.not_quiet {g : X ≃o X} (hg : Up g) : ¬ Quiet g := by
  intro h
  obtain ⟨x, hx, h1⟩ := hg
  obtain ⟨t, h2, h3, h4⟩ := h x hx
  have h5 := h1 t h2 h3
  rw [h4] at h5
  exact absurd h5 (lt_irrefl _)

/-- An automorphism that is not quiet moves all points near `⊤` in one direction. -/
theorem up_or_up_inv {g : X ≃o X} (hg : ¬ Quiet g) : Up g ∨ Up g⁻¹ := by
  obtain ⟨x, hx, hno⟩ : ∃ x < (⊤ : X), ∀ t, x ≤ t → t < ⊤ → g t ≠ t := by
    by_contra hcon
    exact hg fun x hx => by
      by_contra h
      exact hcon ⟨x, hx, fun t h1 h2 h3 => h ⟨t, h1, h2, h3⟩⟩
  -- the direction at `x` is the direction at every later point
  have key : ∀ f : X ≃o X, (∀ t, x ≤ t → t < ⊤ → f t ≠ t) → x < f x → Up f := by
    intro f hf hfx
    refine ⟨x, hx, fun t h1 h2 => ?_⟩
    rcases lt_or_gt_of_ne (hf t h1 h2) with h | h
    · exfalso
      obtain ⟨N, hN⟩ := exists_pow_gt (b := t) hfx fun r h3 h4 => hf r h3 (lt_of_le_of_lt h4 h2)
      have h5 : ∀ n : ℕ, (f ^ n) t ≤ t := by
        intro n
        induction n with
        | zero => exact le_of_eq rfl
        | succ n ih =>
          rw [pow_succ, RelIso.mul_apply]
          exact le_trans ((f ^ n).monotone h.le) ih
      exact absurd (hN N le_rfl) (not_lt.2 (le_trans ((f ^ N).monotone h1) (h5 N)))
    · exact h
  rcases lt_or_gt_of_ne (hno x le_rfl hx) with h | h
  · right
    apply key
    · intro t h1 h2 h3
      apply hno t h1 h2
      have h4 := inv_fix h3
      rwa [inv_inv] at h4
    · have h1 := (g⁻¹).lt_iff_lt.2 h
      rwa [RelIso.inv_apply_self] at h1
  · exact Or.inl (key g hno h)

variable {H : Type*} [Group H] (φ : H →* (X ≃o X))

/-- No two elements of the image of `φ` have a ladder of length `M`. -/
def NoLadder (M : ℕ) : Prop := ∀ (f : Bool → X ≃o X) (a s : ℕ → X), (∀ b, f b ∈ φ.range) → ¬ Ladder f a s M

variable {φ}

/-- Without long ladders, finitely many quiet elements have common fixed points as close to `⊤` as we like. -/
theorem quiet_closure {M : ℕ} (hM : NoLadder φ M) (F : Finset H) (hF : ∀ h ∈ F, Quiet (φ h)) :
    ∀ x < (⊤ : X), ∃ t, x ≤ t ∧ t < ⊤ ∧ ∀ h ∈ F, φ h t = t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun x hx => ⟨x, le_rfl, hx, fun h hh => absurd hh (Finset.notMem_empty h)⟩
  | insert g F _ ih =>
    have ih' := ih fun h hh => hF h (Finset.mem_insert_of_mem hh)
    have hg := hF g (Finset.mem_insert_self g F)
    by_contra hcon
    obtain ⟨x₀, hx₀, hno⟩ : ∃ x₀ < (⊤ : X), ∀ t, x₀ ≤ t → t < ⊤ → ¬ ∀ h ∈ insert g F, φ h t = t := by
      by_contra h1
      exact hcon fun x hx => by
        by_contra h2
        exact h1 ⟨x, hx, fun t h3 h4 h5 => h2 ⟨t, h3, h4, h5⟩⟩
    let J : Bool → Subgroup (X ≃o X) := fun b => cond b (Subgroup.closure (φ '' (F : Set H))) (Subgroup.closure {φ g})
    have hfix : ∀ (S : Set (X ≃o X)) (t : X), (∀ y ∈ S, y t = t) → t ∈ fixedBy (Subgroup.closure S) := fun S t h y hy =>
      ((Subgroup.closure_le (K := fixer t)).2 h) hy
    have hrange : ∀ b, J b ≤ φ.range := by
      rintro (_ | _)
      · refine (Subgroup.closure_le _).2 ?_
        rintro _ rfl
        exact ⟨g, rfl⟩
      · refine (Subgroup.closure_le _).2 ?_
        rintro _ ⟨h, _, rfl⟩
        exact ⟨h, rfl⟩
    obtain ⟨f, a, s, hf, hl⟩ := exists_ladder J hx₀ (by
      rintro (_ | _) x hx
      · obtain ⟨t, h1, h2, h3⟩ := hg x hx
        refine ⟨t, h1, h2, hfix _ t ?_⟩
        rintro _ rfl
        exact h3
      · obtain ⟨t, h1, h2, h3⟩ := ih' x hx
        refine ⟨t, h1, h2, hfix _ t ?_⟩
        rintro _ ⟨h, hh, rfl⟩
        exact h3 h hh) (by
      intro t h1 h2 h3
      apply hno t h1 h2
      intro h hh
      rcases Finset.mem_insert.1 hh with rfl | hh
      · exact h3 false _ (Subgroup.subset_closure rfl)
      · exact h3 true _ (Subgroup.subset_closure ⟨h, hh, rfl⟩)) M
    exact hM f a s (fun b => hrange b (hf b)) hl

theorem quiet_mul {M : ℕ} (hM : NoLadder φ M) {g h : H} (hg : Quiet (φ g)) (hh : Quiet (φ h)) : Quiet (φ (g * h)) := by
  classical
  intro x hx
  obtain ⟨t, h1, h2, h3⟩ := quiet_closure hM {g, h} (by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hg
    · rw [Finset.mem_singleton.1 hk]; exact hh) x hx
  refine ⟨t, h1, h2, ?_⟩
  rw [map_mul, RelIso.mul_apply, h3 h (Finset.mem_insert_of_mem (Finset.mem_singleton_self h)), h3 g (Finset.mem_insert_self g _)]

/-- The elements that are not below `1`. -/
def Pos (φ : H →* (X ≃o X)) (h : H) : Prop := Up (φ h) ∨ Quiet (φ h)

theorem pos_mul {M : ℕ} (hM : NoLadder φ M) {g h : H} (hg : Pos φ g) (hh : Pos φ h) : Pos φ (g * h) := by
  by_cases hq : Quiet (φ (g * h))
  · exact Or.inr hq
  rcases hg with hg | hg <;> rcases hh with hh | hh
  · left; rw [map_mul]; exact hg.mul hh
  · -- `h` is quiet: look at a fixed point of `h`
    rcases up_or_up_inv hq with h1 | h1
    · exact Or.inl h1
    · exfalso
      obtain ⟨x, hx, h2⟩ := hg
      obtain ⟨y, hy, h3⟩ := h1
      obtain ⟨t, h4, h5, h6⟩ := hh (max x y) (max_lt hx hy)
      have h7 := h2 t (le_trans (le_max_left _ _) h4) h5
      have h8 := (φ (g * h)).lt_iff_lt.2 (h3 t (le_trans (le_max_right _ _) h4) h5)
      rw [RelIso.apply_inv_self, map_mul, RelIso.mul_apply, h6] at h8
      exact absurd h7 (not_lt.2 h8.le)
  · -- `g` is quiet: look at a fixed point of `g`
    rcases up_or_up_inv hq with h1 | h1
    · exact Or.inl h1
    · exfalso
      obtain ⟨x, hx, h2⟩ := hh
      obtain ⟨y, hy, h3⟩ := h1
      obtain ⟨t, h4, h5, h6⟩ := hg (max x y) (max_lt hx hy)
      have h7 := h2 t (le_trans (le_max_left _ _) h4) h5
      have h8 := (φ (g * h)).lt_iff_lt.2 (h3 t (le_trans (le_max_right _ _) h4) h5)
      rw [RelIso.apply_inv_self, map_mul, RelIso.mul_apply] at h8
      have h9 := (φ g).lt_iff_lt.2 h7
      rw [h6] at h9
      exact absurd h9 (not_lt.2 h8.le)
  · exact Or.inr (quiet_mul hM hg hh)

theorem pos_conj {g : H} (hg : Pos φ g) (k : H) : Pos φ (k * g * k⁻¹) := by
  rw [Pos, map_mul, map_mul, map_inv]
  rcases hg with hg | hg
  · exact Or.inl (hg.conj _)
  · exact Or.inr (hg.conj _)

theorem pos_or_pos_inv (g : H) : Pos φ g ∨ Pos φ g⁻¹ := by
  by_cases hq : Quiet (φ g)
  · exact Or.inl (Or.inr hq)
  · rcases up_or_up_inv hq with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (by rwa [map_inv]))

/-- **Without long ladders there is a homomorphism to `ℤ`.** -/
theorem exists_hom_int_of_no_ladder [Group.FG H] {M : ℕ} (hM : NoLadder φ M) {x₀ : X} (hx₀ : x₀ < ⊤)
    (hno : ∀ t, x₀ ≤ t → t < ⊤ → ∃ h, φ h t ≠ t) : ∃ χ : H →* Multiplicative ℤ, χ ≠ 1 := by
  classical
  have hone : Pos φ 1 := Or.inr (by rw [map_one]; exact Quiet.one ⟨x₀, hx₀⟩)
  letI : Preorder H :=
    { le := fun g h => Pos φ (g⁻¹ * h)
      le_refl := fun g => by
        show Pos φ (g⁻¹ * g)
        rw [inv_mul_cancel]; exact hone
      le_trans := fun a b c hab hbc => by
        show Pos φ (a⁻¹ * c)
        have h := pos_mul hM hab hbc
        rwa [mul_assoc, mul_inv_cancel_left] at h }
  have hle : ∀ g h : H, g ≤ h ↔ Pos φ (g⁻¹ * h) := fun g h => Iff.rfl
  haveI : MulLeftMono H := ⟨fun a b c hbc => by
    show Pos φ ((a * b)⁻¹ * (a * c))
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact hbc⟩
  haveI : MulRightMono H := ⟨fun a b c hbc => by
    show Pos φ ((b * a)⁻¹ * (c * a))
    have h := pos_conj hbc a⁻¹
    rwa [inv_inv, ← mul_assoc, mul_assoc, ← mul_inv_rev] at h⟩
  apply exists_hom_int
  · intro a b
    rcases pos_or_pos_inv (φ := φ) (a⁻¹ * b) with h | h
    · exact Or.inl h
    · right
      rw [mul_inv_rev, inv_inv] at h
      exact h
  · -- not all generators are quiet
    by_contra hall
    have hq : ∀ g : H, Quiet (φ g) := by
      intro g
      have h1 : ∀ k : H, Pos φ k⁻¹ := fun k => by
        have h2 : k ≤ 1 := not_not.1 fun h3 => hall ⟨k, h3⟩
        rwa [hle, mul_one] at h2
      rcases h1 g with h2 | h2
      · exfalso
        rcases h1 g⁻¹ with h3 | h3
        · rw [inv_inv] at h3
          have h4 := h2.mul h3
          rw [← map_mul, inv_mul_cancel, map_one] at h4
          exact h4.not_quiet (Quiet.one ⟨x₀, hx₀⟩)
        · rw [inv_inv] at h3
          have h4 := h3.inv
          rw [← map_inv] at h4
          exact h2.not_quiet h4
      · have h4 := h2.inv
        rwa [← map_inv, inv_inv] at h4
    obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG H)
    obtain ⟨t, h1, h2, h3⟩ := quiet_closure hM hfin.toFinset (fun h _ => hq h) x₀ hx₀
    obtain ⟨h, hh⟩ := hno t h1 h2
    have h4 : Subgroup.closure S ≤ (fixer t).comap φ := (Subgroup.closure_le _).2 fun k hk => h3 k (hfin.mem_toFinset.2 hk)
    rw [hS] at h4
    exact hh (h4 (Subgroup.mem_top h))

end GroupApproximation.OrderableLaws
