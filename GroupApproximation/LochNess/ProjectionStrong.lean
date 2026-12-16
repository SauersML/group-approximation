import GroupApproximation.LochNess.ProjectionParity

/-!
# From weak to strong projection axioms

LEMMAS about abstract groups, for the index two subgroup of the mapping class group of the Loch Ness
monster surface. Nothing here is about surfaces.

`WeakSystem` has the usual projection axioms (P0) to (P4) of Bestvina, Bromberg and Fujiwara, with
Behrstock's inequality. `WeakSystem.toStrong` changes the distances by at most `4 * c` and gets the strong
axioms. The statement is Theorem 4.1 of Bestvina, Bromberg, Fujiwara and Sisto (arXiv:1711.08722), with other
constants. The proof here is different: no forcing sequences, but one induction on the length of a chain.

`exists_index_two_of_twists` puts everything together, and `index_two_extends` passes from a subgroup
`H` to a group `C * H`.
-/

namespace GroupApproximation.LochNess.Twist

/-- Distance functions with the projection axioms (P0) to (P4). `d w x y` has a meaning only for
`x ≠ w` and `y ≠ w`. -/
structure WeakSystem (G W : Type*) [Group G] [MulAction G W] where
  /-- the distance of the projections of two elements to a third one -/
  d : W → W → W → ℕ
  /-- the projection constant -/
  c : ℕ
  symm : ∀ w x y, d w x y = d w y x
  tri : ∀ w x y z, x ≠ w → y ≠ w → z ≠ w → d w x z ≤ d w x y + d w y z
  self_le : ∀ w x, x ≠ w → d w x x ≤ c
  behr : ∀ w x z, w ≠ x → w ≠ z → x ≠ z → c < d w x z → d x w z ≤ c
  fin : ∀ x z, {w | w ≠ x ∧ w ≠ z ∧ c < d w x z}.Finite
  equiv : ∀ (g : G) (w x z : W), d (g • w) (g • x) (g • z) = d w x z

namespace WeakSystem

variable {G W : Type*} [Group G] [MulAction G W] (P : WeakSystem G W)

/-- One of `a`, `b` lies far out between the other one and `z`. -/
def Edge (z a b : W) : Prop :=
  a ≠ z ∧ b ≠ z ∧ a ≠ b ∧ (7 * P.c < P.d b a z ∨ 7 * P.c < P.d a b z)

theorem edge_symm {z a b : W} (h : P.Edge z a b) : P.Edge z b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- `v` is `z`, or it lies between `z` and all `X i` with `a ≤ i ≤ a + n`. -/
def Target (z : W) (X : ℕ → W) (a n : ℕ) (v : W) : Prop :=
  v = z ∨ (v ≠ z ∧ ∀ i, a ≤ i → i ≤ a + n → X i ≠ v ∧ 2 * P.c < P.d v (X i) z)

section Chain

variable {P}
variable {z : W} {X : ℕ → W} {N : ℕ}

theorem Target.ne {a n : ℕ} {v : W} (hz : ∀ i, i ≤ N → X i ≠ z) (h : P.Target z X a n v)
    (hN : a + n ≤ N) {i : ℕ} (h1 : a ≤ i) (h2 : i ≤ a + n) : X i ≠ v := by
  rcases h with h | ⟨-, h⟩
  · rw [h]
    exact hz i (by omega)
  · exact (h i h1 h2).1

theorem Target.shift {a n : ℕ} {v : W} (hz : ∀ i, i ≤ N → X i ≠ z) (h : P.Target z X a n v)
    (hN : a + n ≤ N) {i : ℕ} (h1 : a ≤ i) (h2 : i ≤ a + n) {p : W} (hp : p ≠ X i) :
    P.d (X i) p v ≤ P.d (X i) p z + P.c ∧ P.d (X i) p z ≤ P.d (X i) p v + P.c := by
  rcases h with h | ⟨hv, h⟩
  · rw [h]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · obtain ⟨h3, h4⟩ := h i h1 h2
    have hzi := hz i (by omega)
    have e := P.behr v (X i) z h3.symm hv hzi (by omega)
    have t1 := P.tri (X i) p z v hp hzi.symm h3.symm
    have t2 := P.tri (X i) p v z hp h3.symm hzi.symm
    rw [P.symm (X i) z v] at t1
    constructor <;> omega

theorem diam_le {a n : ℕ} {v : W} (hz : ∀ i, i ≤ N → X i ≠ z) (ht : P.Target z X a n v)
    (hN : a + n ≤ N)
    (h : ∃ m, a ≤ m ∧ m ≤ a + n ∧
      ∀ i, a ≤ i → i ≤ a + n → X i = X m ∨ 4 * P.c < P.d (X m) (X i) v) :
    P.d v (X a) (X (a + n)) ≤ 2 * P.c := by
  obtain ⟨m, m1, m2, hm⟩ := h
  have hmv := ht.ne hz hN m1 m2
  have key : ∀ i, a ≤ i → i ≤ a + n → P.d v (X i) (X m) ≤ P.c := by
    intro i h1 h2
    have hiv := ht.ne hz hN h1 h2
    by_cases e : X i = X m
    · rw [e]
      exact P.self_le _ _ hmv
    · have h := (hm i h1 h2).resolve_left e
      rw [P.symm v (X i) (X m)]
      refine P.behr (X m) v (X i) hmv (Ne.symm e) hiv.symm ?_
      rw [P.symm (X m) v (X i)]
      omega
  have k1 := key a le_rfl (by omega)
  have k2 := key (a + n) (by omega) le_rfl
  have t := P.tri v (X a) (X m) (X (a + n)) (ht.ne hz hN le_rfl (by omega)) hmv
    (ht.ne hz hN (by omega) le_rfl)
  rw [P.symm v (X (a + n)) (X m)] at k2
  omega

/-- Every chain has an element that lies between `v` and all other elements of the chain. -/
theorem exists_top (hz : ∀ i, i ≤ N → X i ≠ z) (hE : ∀ i, i < N → P.Edge z (X i) (X (i + 1))) :
    ∀ n a v, a + n ≤ N → P.Target z X a n v → ∃ m, a ≤ m ∧ m ≤ a + n ∧
      ∀ i, a ≤ i → i ≤ a + n → X i = X m ∨ 4 * P.c < P.d (X m) (X i) v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a v hN ht
  rcases n with _ | k
  · exact ⟨a, le_rfl, by omega, fun i h1 h2 => Or.inl (by rw [show i = a by omega])⟩
  have ht' : P.Target z X a k v :=
    ht.imp id fun h => ⟨h.1, fun i h1 h2 => h.2 i h1 (by omega)⟩
  obtain ⟨m, m1, m2, hm⟩ := ih k (by omega) a v (by omega) ht'
  have edge : ∀ i, a ≤ i → i ≤ a + k →
      6 * P.c < P.d (X (i + 1)) (X i) v ∨ 6 * P.c < P.d (X i) (X (i + 1)) v := by
    intro i h1 h2
    obtain ⟨-, -, e, h⟩ := hE i (by omega)
    have s1 := (ht.shift hz hN (i := i + 1) (by omega) (by omega) e).2
    have s2 := (ht.shift hz hN (i := i) (by omega) (by omega) e.symm).2
    rcases h with h | h
    · left
      omega
    · right
      omega
  have hWv : X m ≠ v := ht.ne hz hN m1 (by omega)
  have hyv : X (a + k + 1) ≠ v := ht.ne hz hN (by omega) (by omega)
  have hxv : X (a + k) ≠ v := ht.ne hz hN (by omega) (by omega)
  by_cases hyW : X (a + k + 1) = X m
  · refine ⟨m, m1, by omega, fun i h1 h2 => ?_⟩
    rcases Nat.lt_or_ge i (a + k + 1) with h | h
    · exact hm i h1 (by omega)
    · rw [show i = a + k + 1 by omega]
      exact Or.inl hyW
  by_cases h3 : 3 * P.c < P.d (X m) (X (a + k + 1)) v
  · -- the old top element is still the top element
    refine ⟨m, m1, by omega, fun i h1 h2 => ?_⟩
    rcases Nat.lt_or_ge i (a + k + 1) with h | h
    · exact hm i h1 (by omega)
    rw [show i = a + k + 1 by omega]
    right
    classical
    obtain ⟨j, j1, j2, j3, j4⟩ : ∃ j, m ≤ j ∧ j ≤ a + k ∧ X j = X m ∧
        ∀ i, j < i → i ≤ a + k → X i ≠ X m :=
      ⟨Nat.findGreatest (fun i => X i = X m) (a + k), Nat.le_findGreatest m2 rfl,
        Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun i => X i = X m) m2 rfl,
        fun i h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
    have big : ∀ i, j < i → i ≤ a + k + 1 → X i ≠ X m ∧ 3 * P.c < P.d (X m) (X i) v := by
      intro i h1 h2
      rcases Nat.lt_or_ge i (a + k + 1) with h | h
      · have h' := j4 i h1 (by omega)
        have h'' := (hm i (by omega) (by omega)).resolve_left h'
        exact ⟨h', by omega⟩
      · rw [show i = a + k + 1 by omega]
        exact ⟨hyW, h3⟩
    obtain ⟨p1, p2⟩ := big (j + 1) (by omega) (by omega)
    have p3 : 6 * P.c < P.d (X m) (X (j + 1)) v := by
      rcases edge j (by omega) j2 with h | h
      · rw [j3] at h
        have := P.behr (X (j + 1)) (X m) v p1 (ht.ne hz hN (by omega) (by omega)) hWv (by omega)
        omega
      · rwa [j3] at h
    have tW : P.Target z X (j + 1) (a + k - j) (X m) := by
      refine Or.inr ⟨hz m (by omega), fun i h1 h2 => ?_⟩
      obtain ⟨q1, q2⟩ := big i (by omega) (by omega)
      have := (ht.shift hz hN (i := m) m1 (by omega) q1).1
      exact ⟨q1, by omega⟩
    have d1 := diam_le hz tW (by omega) (ih (a + k - j) (by omega) (j + 1) (X m) (by omega) tW)
    rw [show j + 1 + (a + k - j) = a + k + 1 by omega] at d1
    have t := P.tri (X m) (X (j + 1)) (X (a + k + 1)) v p1 hyW hWv.symm
    omega
  · -- the new element is the top element
    have e := edge (a + k) (by omega) le_rfl
    have h5 : 5 * P.c < P.d (X (a + k + 1)) (X m) v := by
      by_cases hxW : X (a + k) = X m
      · rw [hxW] at e
        omega
      · have w1 : 4 * P.c < P.d (X m) (X (a + k)) v :=
          (hm (a + k) (by omega) le_rfl).resolve_left hxW
        have w2 := P.behr (X m) (X (a + k)) v (Ne.symm hxW) hWv hxv (by omega)
        have xy : X (a + k) ≠ X (a + k + 1) := (hE (a + k) (by omega)).2.2.1
        have t1 := P.tri (X m) (X (a + k)) (X (a + k + 1)) v hxW hyW hWv.symm
        rcases e with e | e
        · have w3 := P.behr (X m) (X (a + k + 1)) (X (a + k)) (Ne.symm hyW) (Ne.symm hxW) xy.symm
            (by rw [P.symm (X m) (X (a + k + 1)) (X (a + k))]; omega)
          have t2 := P.tri (X (a + k + 1)) (X (a + k)) (X m) v xy (Ne.symm hyW) hyv.symm
          rw [P.symm (X (a + k + 1)) (X (a + k)) (X m)] at t2
          omega
        · exfalso
          have t2 := P.tri (X (a + k)) (X (a + k + 1)) (X m) v xy.symm (Ne.symm hxW) hxv.symm
          have w3 := P.behr (X (a + k)) (X m) (X (a + k + 1)) hxW xy (Ne.symm hyW)
            (by rw [P.symm (X (a + k)) (X m) (X (a + k + 1))]; omega)
          omega
    have small := P.behr (X (a + k + 1)) (X m) v hyW hyv hWv (by omega)
    refine ⟨a + k + 1, by omega, by omega, fun i h1 h2 => ?_⟩
    rcases Nat.lt_or_ge i (a + k + 1) with h | h
    · by_cases hiy : X i = X (a + k + 1)
      · exact Or.inl hiy
      right
      by_cases hiW : X i = X m
      · rw [hiW]
        omega
      have h' := (hm i h1 (by omega)).resolve_left hiW
      have t1 := P.tri (X m) (X i) (X (a + k + 1)) v hiW hyW hWv.symm
      have w := P.behr (X m) (X (a + k + 1)) (X i) (Ne.symm hyW) (Ne.symm hiW) (Ne.symm hiy)
        (by rw [P.symm (X m) (X (a + k + 1)) (X i)]; omega)
      have t2 := P.tri (X (a + k + 1)) (X m) (X i) v (Ne.symm hyW) hiy hyv.symm
      omega
    · exact Or.inl (by rw [show i = a + k + 1 by omega])

end Chain

/-- `x` and `y` are joined by a chain of edges. -/
def Near (z : W) : W → W → Prop := Relation.ReflTransGen (P.Edge z)

variable {P}

theorem Near.symm {z x y : W} (h : P.Near z x y) : P.Near z y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head (P.edge_symm e) ih

theorem Near.exists_chain {z x y : W} (h : P.Near z x y) :
    ∃ (n : ℕ) (X : ℕ → W), X 0 = x ∧ X n = y ∧ ∀ i, i < n → P.Edge z (X i) (X (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b b' _ e ih =>
    obtain ⟨n, X, h0, hn, hE⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then X i else b', ?_, ?_, fun i hi => ?_⟩
    · change (if 0 ≤ n then X 0 else b') = x
      rw [if_pos (Nat.zero_le n), h0]
    · change (if n + 1 ≤ n then X (n + 1) else b') = b'
      rw [if_neg (by omega)]
    · change P.Edge z (if i ≤ n then X i else b') (if i + 1 ≤ n then X (i + 1) else b')
      rcases Nat.lt_or_ge i n with h | h
      · rw [if_pos (by omega), if_pos (by omega)]
        exact hE i h
      · rw [if_pos (by omega), if_neg (by omega), show i = n by omega, hn]
        exact e

theorem Near.le {z x y : W} (hx : x ≠ z) (h : P.Near z x y) : y ≠ z ∧ P.d z x y ≤ 2 * P.c := by
  obtain ⟨n, X, h0, hn, hE⟩ := h.exists_chain
  have hz : ∀ i, i ≤ n → X i ≠ z := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, h0]
      exact hx
    · have := (hE (i - 1) (by omega)).2.1
      rwa [show i - 1 + 1 = i by omega] at this
  have ht : P.Target z X 0 n z := Or.inl rfl
  have hd := diam_le hz ht (by omega) (exists_top hz hE n 0 z (by omega) ht)
  rw [Nat.zero_add, h0, hn] at hd
  refine ⟨?_, hd⟩
  rw [← hn]
  exact hz n le_rfl

variable (P)

/-- The corrected distance. -/
noncomputable def D (w x y : W) : ℕ :=
  sSup {n | ∃ x' y', P.Near w x x' ∧ P.Near w y y' ∧ P.d w x' y' = n}

theorem bound {w x y : W} (hx : x ≠ w) (hy : y ≠ w) :
    ∀ n ∈ {n | ∃ x' y', P.Near w x x' ∧ P.Near w y y' ∧ P.d w x' y' = n},
      n ≤ P.d w x y + 4 * P.c := by
  rintro n ⟨x', y', hx', hy', rfl⟩
  obtain ⟨a1, a2⟩ := hx'.le hx
  obtain ⟨b1, b2⟩ := hy'.le hy
  have t1 := P.tri w x' x y' a1 hx b1
  have t2 := P.tri w x y y' hx hy b1
  rw [P.symm w x' x] at t1
  omega

theorem le_D' {w x y x' y' : W} (hx : x ≠ w) (hy : y ≠ w) (h1 : P.Near w x x') (h2 : P.Near w y y') :
    P.d w x' y' ≤ P.D w x y :=
  le_csSup ⟨_, P.bound hx hy⟩ ⟨x', y', h1, h2, rfl⟩

theorem le_D {w x y : W} (hx : x ≠ w) (hy : y ≠ w) : P.d w x y ≤ P.D w x y :=
  P.le_D' hx hy Relation.ReflTransGen.refl Relation.ReflTransGen.refl

theorem D_le_of {w x y : W} {C : ℕ}
    (h : ∀ x' y', P.Near w x x' → P.Near w y y' → P.d w x' y' ≤ C) : P.D w x y ≤ C := by
  refine csSup_le ⟨_, x, y, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, rfl⟩ ?_
  rintro n ⟨x', y', h1, h2, rfl⟩
  exact h x' y' h1 h2

theorem D_le {w x y : W} (hx : x ≠ w) (hy : y ≠ w) : P.D w x y ≤ P.d w x y + 4 * P.c :=
  P.D_le_of fun x' y' h1 h2 => P.bound hx hy _ ⟨x', y', h1, h2, rfl⟩

theorem edge_smul (g : G) {z a b : W} (h : P.Edge z a b) : P.Edge (g • z) (g • a) (g • b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun h => h1 (smul_left_cancel g h), fun h => h2 (smul_left_cancel g h),
    fun h => h3 (smul_left_cancel g h), ?_⟩
  rw [P.equiv, P.equiv]
  exact h4

theorem near_smul (g : G) {z a b : W} (h : P.Near z a b) : P.Near (g • z) (g • a) (g • b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.tail ih (P.edge_smul g e)

/-- The corrected distances satisfy the strong projection axioms. -/
noncomputable def toStrong : ProjSystem G W where
  d := P.D
  t := 11 * P.c
  symm := by
    intro w x y
    refine congrArg sSup (Set.ext fun n => ⟨?_, ?_⟩)
    · rintro ⟨x', y', h1, h2, h3⟩
      exact ⟨y', x', h2, h1, (P.symm w y' x').trans h3⟩
    · rintro ⟨x', y', h1, h2, h3⟩
      exact ⟨y', x', h2, h1, (P.symm w y' x').trans h3⟩
  tri := by
    intro w x y z hx hy hz
    refine P.D_le_of fun x' z' h1 h2 => ?_
    have t := P.tri w x' y z' (h1.le hx).1 hy (h2.le hz).1
    have u1 := P.le_D' hx hy h1 (Relation.ReflTransGen.refl : P.Near w y y)
    have u2 := P.le_D' hy hz (Relation.ReflTransGen.refl : P.Near w y y) h2
    omega
  self_le := by
    intro w x hx
    refine P.D_le_of fun x' x'' h1 h2 => ?_
    have := (Near.le (h1.le hx).1 (Relation.ReflTransGen.trans h1.symm h2 : P.Near w x' x'')).2
    omega
  strong := by
    intro w x z hwx hwz hxz h y _
    have h' := P.D_le (w := w) hwx.symm hwz.symm
    have e : P.Edge z x w := ⟨hxz, hwz, hwx.symm, Or.inl (by omega)⟩
    refine congrArg sSup (Set.ext fun n => ⟨?_, ?_⟩)
    · rintro ⟨x', y', h1, h2, h3⟩
      exact ⟨x', y', Relation.ReflTransGen.head (P.edge_symm e) h1, h2, h3⟩
    · rintro ⟨x', y', h1, h2, h3⟩
      exact ⟨x', y', Relation.ReflTransGen.head e h1, h2, h3⟩
  fin := by
    intro x z
    refine (P.fin x z).subset ?_
    rintro w ⟨h1, h2, h3⟩
    have := P.D_le (w := w) h1.symm h2.symm
    exact ⟨h1, h2, by omega⟩
  equiv := by
    intro g w x z
    refine congrArg sSup (Set.ext fun n => ⟨?_, ?_⟩)
    · rintro ⟨x', z', h1, h2, h3⟩
      refine ⟨g⁻¹ • x', g⁻¹ • z', ?_, ?_, ?_⟩
      · simpa only [inv_smul_smul] using P.near_smul g⁻¹ h1
      · simpa only [inv_smul_smul] using P.near_smul g⁻¹ h2
      · rw [← P.equiv g, smul_inv_smul, smul_inv_smul]
        exact h3
    · rintro ⟨x', z', h1, h2, h3⟩
      exact ⟨g • x', g • z', P.near_smul g h1, P.near_smul g h2, (P.equiv g w x' z').trans h3⟩

end WeakSystem

/-- **The abstract criterion, from the weak axioms.** `a n`, `b n` are two elements of the `n`-th system
with "twists" `Ta n`, `Tb n` of unbounded effect. If the twists of different systems can be multiplied
infinitely often (`hprod`), the group has a subgroup of index two that contains every element fixing almost
all `b n`. -/
theorem exists_index_two_of_twists {G : Type*} [Group G] {W : ℕ → Type*} [∀ n, MulAction G (W n)]
    (P : ∀ n, WeakSystem G (W n)) (a b : ∀ n, W n) (hab : ∀ n, a n ≠ b n) (Ta Tb : ℕ → G)
    (ha : ∀ n, Ta n • a n = a n) (hb : ∀ n, Tb n • b n = b n)
    (ua : ∀ n R, ∃ m : ℕ, R < (P n).d (a n) (b n) (Ta n ^ m • b n))
    (ub : ∀ n R, ∃ m : ℕ, R < (P n).d (b n) (a n) (Tb n ^ m • a n))
    (hprod : ∀ f : ℕ → G, (∀ n, f n ∈ Subgroup.closure ({Ta n, Tb n} : Set G)) →
      ∃ F : G, ∀ n, F • b n = f n • b n) :
    ∃ K : Subgroup G, K.index = 2 ∧ ∀ h : G, (∃ N, ∀ n, N ≤ n → h • b n = b n) → h ∈ K := by
  have fixes : ∀ (n : ℕ) (T : G) (x : W n), T • x = x → ∀ m : ℕ, T ^ m • x = x := by
    intro n T x h m
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, h, ih]
  have moved : ∀ (n : ℕ) (T : G) (x y : W n), T • x = x → y ≠ x → ∀ m : ℕ, T ^ m • y ≠ x := by
    intro n T x y h hy m he
    apply hy
    apply smul_left_cancel (T ^ m)
    rw [he, fixes n T x h m]
  have h := fun n => (P n).toStrong.exists_many_levels (hab n) (ha n) (hb n)
    (fun R => (ua n R).imp fun m hm =>
      lt_of_lt_of_le hm ((P n).le_D (hab n).symm (moved n _ _ _ (ha n) (hab n).symm m)))
    (fun R => (ub n R).imp fun m hm =>
      lt_of_lt_of_le hm ((P n).le_D (hab n) (moved n _ _ _ (hb n) (hab n) m)))
    (k := 2 * n + 1) ⟨n, rfl⟩
  choose f hf L hL hL2 hF using h
  obtain ⟨F, hFf⟩ := hprod f hf
  obtain ⟨K, h1, -, h3⟩ := exists_index_two (fun n => (P n).toStrong) b L
    (fun n => by rw [hL n]; omega) hL2 F (fun n l hl => by rw [hFf n]; exact hF n l hl)
  exact ⟨K, h1, h3⟩

/-- A subgroup of index two of `H` that contains `C ∩ H` extends to the group `C * H`, if `C` is
normal. For the surface: `H` fixes a point, `C` is the group of homeomorphisms with compact support. -/
theorem index_two_extends {Γ : Type*} [Group Γ] (C H : Subgroup Γ) [hn : C.Normal]
    (hCH : ∀ γ : Γ, ∃ c ∈ C, ∃ h : H, c * h = γ) (K : Subgroup H) (hK : K.index = 2)
    (hC : ∀ h : H, (h : Γ) ∈ C → h ∈ K) :
    ∃ K' : Subgroup Γ, K'.index = 2 ∧ C ≤ K' ∧ ∀ h : H, (h : Γ) ∈ K' ↔ h ∈ K := by
  let K' : Subgroup Γ :=
    { carrier := {γ | ∃ c ∈ C, ∃ k : H, k ∈ K ∧ c * k = γ}
      one_mem' := ⟨1, C.one_mem, 1, K.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, k, hk, rfl⟩ ⟨c', hc', k', hk', rfl⟩
        refine ⟨c * (k * c' * (k : Γ)⁻¹), C.mul_mem hc (hn.conj_mem c' hc' k), k * k',
          K.mul_mem hk hk', ?_⟩
        rw [Subgroup.coe_mul]
        group
      inv_mem' := by
        rintro _ ⟨c, hc, k, hk, rfl⟩
        refine ⟨(k : Γ)⁻¹ * c⁻¹ * ((k : Γ)⁻¹)⁻¹, hn.conj_mem c⁻¹ (C.inv_mem hc) (k : Γ)⁻¹, k⁻¹,
          K.inv_mem hk, ?_⟩
        rw [Subgroup.coe_inv]
        group }
  have hCK : C ≤ K' := fun c hc => ⟨c, hc, 1, K.one_mem, by simp⟩
  have hHK : ∀ h : H, (h : Γ) ∈ K' ↔ h ∈ K := by
    intro h
    constructor
    · rintro ⟨c, hc, k, hk, he⟩
      have h1 : ((h * k⁻¹ : H) : Γ) ∈ C := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, ← he, mul_inv_cancel_right]
        exact hc
      have h2 := K.mul_mem (hC _ h1) hk
      rwa [inv_mul_cancel_right] at h2
    · exact fun hh => ⟨1, C.one_mem, h, hh, one_mul _⟩
  refine ⟨K', ?_, hCK, hHK⟩
  obtain ⟨s, hs⟩ := Subgroup.index_eq_two_iff.1 hK
  refine Subgroup.index_eq_two_iff.2 ⟨s, fun γ => ?_⟩
  obtain ⟨c, hc, h, rfl⟩ := hCH γ
  have e1 : c * (h : Γ) * (s : Γ) ∈ K' ↔ h * s ∈ K := by
    rw [mul_assoc, K'.mul_mem_cancel_left (hCK hc), ← Subgroup.coe_mul, hHK]
  have e2 : c * (h : Γ) ∈ K' ↔ h ∈ K := by
    rw [K'.mul_mem_cancel_left (hCK hc), hHK]
  rw [e1, e2]
  exact hs h

/-- **The whole abstract part in one statement.** For the surface: `Γ` is the group of orientation
preserving homeomorphisms, `C` those with compact support, `I` those isotopic to the identity, `H` the
stabilizer of a point, and `W n` the isotopy classes of circles around the point that belong to the
`n`-th ring. Then `Γ ⧸ I` is the mapping class group. -/
theorem exists_index_two_quotient {Γ : Type*} [Group Γ] (C I H : Subgroup Γ) [C.Normal] [I.Normal]
    (hCH : ∀ γ : Γ, ∃ c ∈ C, ∃ h : H, c * h = γ)
    {W : ℕ → Type*} [∀ n, MulAction H (W n)] (P : ∀ n, WeakSystem H (W n)) (a b : ∀ n, W n)
    (hab : ∀ n, a n ≠ b n) (Ta Tb : ℕ → H)
    (ha : ∀ n, Ta n • a n = a n) (hb : ∀ n, Tb n • b n = b n)
    (ua : ∀ n R, ∃ m : ℕ, R < (P n).d (a n) (b n) (Ta n ^ m • b n))
    (ub : ∀ n R, ∃ m : ℕ, R < (P n).d (b n) (a n) (Tb n ^ m • a n))
    (hprod : ∀ f : ℕ → H, (∀ n, f n ∈ Subgroup.closure ({Ta n, Tb n} : Set H)) →
      ∃ F : H, ∀ n, F • b n = f n • b n)
    (hC : ∀ h : H, (h : Γ) ∈ C → ∃ N, ∀ n, N ≤ n → h • b n = b n)
    (hI : ∀ γ ∈ I, ∃ c ∈ C, ∃ h : H, c * h = γ ∧ ∀ n, h • b n = b n) :
    ∃ K : Subgroup (Γ ⧸ I), K.index = 2 := by
  obtain ⟨K, h1, h2⟩ := exists_index_two_of_twists P a b hab Ta Tb ha hb ua ub hprod
  obtain ⟨K', k1, k2, k3⟩ := index_two_extends C H hCH K h1 fun h hh => h2 h (hC h hh)
  have hIK : I ≤ K' := by
    intro γ hγ
    obtain ⟨c, hc, h, rfl, hf⟩ := hI γ hγ
    exact K'.mul_mem (k2 hc) ((k3 h).2 (h2 h ⟨0, fun n _ => hf n⟩))
  refine ⟨K'.map (QuotientGroup.mk' I), ?_⟩
  rw [Subgroup.index_map_eq K' (QuotientGroup.mk'_surjective I)
    (by rw [QuotientGroup.ker_mk']; exact hIK)]
  exact k1

end GroupApproximation.LochNess.Twist
