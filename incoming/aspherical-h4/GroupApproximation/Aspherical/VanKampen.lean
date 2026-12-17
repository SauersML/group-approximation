import Mathlib

/-!
# Loops in a union of open sets are products of loops in the pieces

This is the easy half of the theorem of Seifert and van Kampen.

* `path_induction`: a statement about homotopy classes of paths from `x` holds for all of them if it
  holds for the constant path and is kept when a path that stays in one set of an open cover is
  added at the end.
* `loops A hx`: the classes of the loops at `x` that stay in `A`, a subgroup of `π₁(X, x)`.
* `iSup_loops`: let open sets `U i` cover `X`, let `x` lie in all of them, and let `U i ∩ U j` be
  path connected for `i ≠ j`.  Then the subgroups `loops (U i)` generate `π₁(X, x)`.  The sets
  `U i` themselves need not be connected.
* `sup_loops`: the case of two sets.
* `surjective_map_of_isSimplyConnected`: let `V` and `W` be open, and let `V ∩ W` be path connected.
  If `W` is simply connected, `π₁(V) → π₁(V ∪ W)` is onto.
* `simplyConnectedSpace_of_union`: if both are simply connected, then so is the union, under the
  same conditions.

The other half, which says when a loop is not contractible, is not needed in this generality and is
not proved here.
-/

namespace GroupApproximation.Aspherical

open Set Topology
open scoped unitInterval

noncomputable section

/-! ## Induction along a path -/

section Induction

variable {X ι : Type*} [TopologicalSpace X] {U : ι → Set X} {x : X}

/-- Only the values of a path count, not the name of its end. -/
theorem of_apply_eq {motive : ∀ b : X, Path.Homotopic.Quotient x b → Prop} {b c : X}
    {p : Path x b} {q : Path x c} (h : ∀ s, p s = q s)
    (hp : motive b (Path.Homotopic.Quotient.mk p)) : motive c (Path.Homotopic.Quotient.mk q) := by
  have hbc : b = c := p.target.symm.trans ((h 1).trans q.target)
  subst hbc
  have e : p = q := Path.ext (funext h)
  rw [← e]
  exact hp

/-- **Induction along a path.**  A statement about classes of paths from `x` holds for all of them
if it holds for the constant path and is kept when a path in one of the sets `U i` is added. -/
theorem path_induction {motive : ∀ b : X, Path.Homotopic.Quotient x b → Prop}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    (refl : motive x (Path.Homotopic.Quotient.mk (Path.refl x)))
    (step : ∀ (i : ι) (b c : X) (p : Path.Homotopic.Quotient x b) (q : Path b c),
      (∀ s, q s ∈ U i) → motive b p → motive c (p.trans (Path.Homotopic.Quotient.mk q)))
    {b : X} (p : Path.Homotopic.Quotient x b) : motive b p := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨t, t0, hmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i ↦ γ ⁻¹' U i) (fun i ↦ (hU i).preimage γ.continuous)
    (fun s _ ↦ mem_iUnion.mpr (hcov (γ s)))
  -- the path `γ` up to the time `s`
  let δ : ∀ s : I, Path x (γ s) := fun s ↦ (γ.subpath 0 s).cast γ.source.symm rfl
  have key : ∀ k, motive (γ (t k)) (Path.Homotopic.Quotient.mk (δ (t k))) := by
    intro k
    induction k with
    | zero =>
      refine of_apply_eq (motive := motive) (p := Path.refl x) (fun s ↦ ?_) refl
      change x = γ (Icc.convexComb 0 (t 0) s)
      rw [t0, Icc.convexComb_eq, γ.source]
    | succ k ih =>
      obtain ⟨i, hi⟩ := ht k
      have hk : t k ≤ t (k + 1) := hmono k.le_succ
      have h0 : ∀ s, (γ.subpath (t k) (t (k + 1))) s ∈ U i := fun s ↦ by
        have hs : Icc.convexComb (t k) (t (k + 1)) s ∈ Icc (t k) (t (k + 1)) :=
          ⟨Icc.le_convexComb hk s, Icc.convexComb_le hk s⟩
        exact hi hs
      have h1 := step i _ _ (Path.Homotopic.Quotient.mk (δ (t k)))
        (γ.subpath (t k) (t (k + 1))) h0 ih
      have h2 : ((δ (t k)).trans (γ.subpath (t k) (t (k + 1)))).Homotopic (δ (t (k + 1))) :=
        Path.Homotopic.pathCast (⟨Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))⟩ :
          ((γ.subpath 0 (t k)).trans (γ.subpath (t k) (t (k + 1)))).Homotopic
            (γ.subpath 0 (t (k + 1)))) γ.source.symm rfl
      have h3 : (Path.Homotopic.Quotient.mk (δ (t k))).trans
          (Path.Homotopic.Quotient.mk (γ.subpath (t k) (t (k + 1)))) =
            Path.Homotopic.Quotient.mk (δ (t (k + 1))) :=
        (Path.Homotopic.Quotient.mk_trans _ _).symm.trans (Path.Homotopic.Quotient.eq.mpr h2)
      rw [h3] at h1
      exact h1
  refine of_apply_eq (motive := motive) (p := δ (t n)) (fun s ↦ ?_) (key n)
  change γ (Icc.convexComb 0 (t n) s) = γ s
  rw [hn n le_rfl, Icc.convexComb_zero_one]

end Induction

/-! ## Three rules for classes of paths -/

section Rules

variable {X : Type*} [TopologicalSpace X] {x b c : X}

theorem trans_mk_cancel (p : Path.Homotopic.Quotient x b) (ρ : Path x b) (q : Path b c) :
    (p.trans (Path.Homotopic.Quotient.mk q)).trans
        (Path.Homotopic.Quotient.mk (ρ.trans q)).symm =
      p.trans (Path.Homotopic.Quotient.mk ρ).symm := by
  have h : (Path.Homotopic.Quotient.mk (ρ.trans q)).symm =
      (Path.Homotopic.Quotient.mk q).symm.trans (Path.Homotopic.Quotient.mk ρ).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
  rw [h, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

theorem trans_symm_change (p : Path.Homotopic.Quotient x b) (τ ρ : Path x b) :
    (p.trans (Path.Homotopic.Quotient.mk τ).symm).trans
        (Path.Homotopic.Quotient.mk (τ.trans ρ.symm)) =
      p.trans (Path.Homotopic.Quotient.mk ρ).symm := by
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk τ).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem trans_symm_trans (p : Path.Homotopic.Quotient x b) (τ : Path x b) :
    (p.trans (Path.Homotopic.Quotient.mk τ).symm).trans (Path.Homotopic.Quotient.mk τ) = p := by
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

end Rules

/-! ## The loops in the pieces generate -/

section Generate

variable {X ι : Type*} [TopologicalSpace X] {U : ι → Set X} {x : X}

/-- The class of a loop in the fundamental group. -/
def cls (γ : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)

theorem cls_eq_one {γ : Path x x} (h : γ.Homotopic (Path.refl x)) : cls γ = 1 :=
  Path.Homotopic.Quotient.eq.mpr h

theorem exists_cls (g : FundamentalGroup X x) : ∃ γ : Path x x, cls γ = g :=
  Path.Homotopic.Quotient.mk_surjective g.toPath

/-- A subgroup of the fundamental group that contains all loops in the sets `U i` is everything. -/
theorem mem_of_loops_mem (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i) (hx : ∀ i, x ∈ U i)
    (hc : ∀ i j, i ≠ j → IsPathConnected (U i ∩ U j)) (G : Subgroup (FundamentalGroup X x))
    (hG : ∀ (i : ι) (γ : Path x x), (∀ s, γ s ∈ U i) → cls γ ∈ G) (g : FundamentalGroup X x) :
    g ∈ G := by
  have key : ∀ (b : X) (p : Path.Homotopic.Quotient x b), ∃ (i : ι) (τ : Path x b),
      (∀ s, τ s ∈ U i) ∧
        FundamentalGroup.fromPath (p.trans (Path.Homotopic.Quotient.mk τ).symm) ∈ G := by
    intro b p
    refine path_induction (motive := fun b p ↦ ∃ (i : ι) (τ : Path x b), (∀ s, τ s ∈ U i) ∧
      FundamentalGroup.fromPath (p.trans (Path.Homotopic.Quotient.mk τ).symm) ∈ G) hU hcov ?_ ?_ p
    · obtain ⟨i, hi⟩ := hcov x
      refine ⟨i, Path.refl x, fun _ ↦ hi, ?_⟩
      rw [Path.Homotopic.Quotient.trans_symm]
      exact G.one_mem
    · rintro i b c p q hq ⟨j, τ, hτ, h⟩
      by_cases hij : i = j
      · have hq' : ∀ s, q s ∈ U j := fun s ↦ hij ▸ hq s
        refine ⟨j, τ.trans q, fun s ↦ ?_, ?_⟩
        · rw [Path.trans_apply]
          split_ifs
          · exact hτ _
          · exact hq' _
        · rw [trans_mk_cancel]
          exact h
      · have hb : b ∈ U i := by
          have h1 := hq 0
          rwa [q.source] at h1
        have hb' : b ∈ U j := by
          have h1 := hτ 1
          rwa [τ.target] at h1
        obtain ⟨ρ, hρ⟩ := (hc i j hij).joinedIn x ⟨hx i, hx j⟩ b ⟨hb, hb'⟩
        refine ⟨i, ρ.trans q, fun s ↦ ?_, ?_⟩
        · rw [Path.trans_apply]
          split_ifs
          · exact (hρ _).1
          · exact hq _
        · have hρ' : ∀ s, ρ.symm s ∈ U j := fun s ↦ (hρ (unitInterval.symm s)).2
          have h1 : cls (τ.trans ρ.symm) ∈ G := hG j _ fun s ↦ by
            rw [Path.trans_apply]
            split_ifs
            · exact hτ _
            · exact hρ' _
          have h2 := G.mul_mem h1 h
          rw [trans_mk_cancel, ← trans_symm_change p τ ρ]
          exact h2
  obtain ⟨i, τ, hτ, h⟩ := key x g.toPath
  have h1 := G.mul_mem (hG i τ hτ) h
  have h2 : cls τ * FundamentalGroup.fromPath
      (g.toPath.trans (Path.Homotopic.Quotient.mk τ).symm) = g := trans_symm_trans g.toPath τ
  rw [h2] at h1
  exact h1

/-- The inclusion of a set. -/
def incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The classes of the loops at `x` in the set `A`. -/
def loops (A : Set X) (hx : x ∈ A) : Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.map (incl A) ⟨x, hx⟩).range

theorem cls_mem_loops {A : Set X} (hx : x ∈ A) (γ : Path x x) (hγ : ∀ s, γ s ∈ A) :
    cls γ ∈ loops A hx := by
  let γ' : Path (⟨x, hx⟩ : A) ⟨x, hx⟩ :=
    { toFun := fun s ↦ ⟨γ s, hγ s⟩
      continuous_toFun := γ.continuous.subtype_mk hγ
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h : γ'.map (incl A).continuous = γ := Path.ext rfl
  exact MonoidHom.mem_range.mpr ⟨cls γ', congrArg Path.Homotopic.Quotient.mk h⟩

theorem exists_of_mem_loops {A : Set X} {hx : x ∈ A} {g : FundamentalGroup X x}
    (hg : g ∈ loops A hx) : ∃ γ : Path x x, (∀ s, γ s ∈ A) ∧ cls γ = g := by
  obtain ⟨p, rfl⟩ := MonoidHom.mem_range.mp hg
  obtain ⟨γ, rfl⟩ := exists_cls p
  exact ⟨γ.map (incl A).continuous, fun s ↦ (γ s).2, rfl⟩

/-- **The easy half of the theorem of Seifert and van Kampen**, for any number of open sets. -/
theorem iSup_loops (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i) (hx : ∀ i, x ∈ U i)
    (hc : ∀ i j, i ≠ j → IsPathConnected (U i ∩ U j)) : ⨆ i, loops (U i) (hx i) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ mem_of_loops_mem hU hcov hx hc _ (fun i γ hγ ↦
    le_iSup (fun i ↦ loops (U i) (hx i)) i (cls_mem_loops (hx i) γ hγ)) g

/-- **The easy half of the theorem of Seifert and van Kampen**, for two open sets. -/
theorem sup_loops {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) (hVW : V ∪ W = univ)
    (hc : IsPathConnected (V ∩ W)) (hxV : x ∈ V) (hxW : x ∈ W) :
    loops V hxV ⊔ loops W hxW = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦
    mem_of_loops_mem (U := fun b : Bool ↦ cond b V W) ?_ ?_ ?_ ?_ _ ?_ g
  · rintro (_ | _)
    · exact hW
    · exact hV
  · intro y
    have hy : y ∈ V ∪ W := by
      rw [hVW]
      exact mem_univ y
    rcases hy with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro (_ | _)
    · exact hxW
    · exact hxV
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · change IsPathConnected (W ∩ V)
      rw [inter_comm]
      exact hc
    · exact hc
    · exact absurd rfl h
  · rintro (_ | _) γ hγ
    · exact Subgroup.mem_sup_right (cls_mem_loops hxW γ hγ)
    · exact Subgroup.mem_sup_left (cls_mem_loops hxV γ hγ)

end Generate

/-! ## Consequences for maps -/

section Maps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {V W : Set X} {x : X}

theorem map_cls (f : C(X, Y)) (γ : Path x x) :
    FundamentalGroup.map f x (cls γ) = cls (γ.map f.continuous) := rfl

/-- If a map takes the loops in both pieces into a subgroup, then it takes all loops into it. -/
theorem map_mem_of_union (f : C(X, Y)) (hV : IsOpen V) (hW : IsOpen W) (hVW : V ∪ W = univ)
    (hc : IsPathConnected (V ∩ W)) (hxV : x ∈ V) (hxW : x ∈ W)
    (K : Subgroup (FundamentalGroup Y (f x)))
    (h : ∀ γ : Path x x, (∀ s, γ s ∈ V) ∨ (∀ s, γ s ∈ W) → cls (γ.map f.continuous) ∈ K)
    (g : FundamentalGroup X x) : FundamentalGroup.map f x g ∈ K := by
  have h1 : loops V hxV ⊔ loops W hxW ≤ K.comap (FundamentalGroup.map f x) := by
    refine sup_le (fun g hg ↦ ?_) fun g hg ↦ ?_
    · obtain ⟨γ, hγ, rfl⟩ := exists_of_mem_loops hg
      exact h γ (Or.inl hγ)
    · obtain ⟨γ, hγ, rfl⟩ := exists_of_mem_loops hg
      exact h γ (Or.inr hγ)
  rw [sup_loops hV hW hVW hc hxV hxW] at h1
  exact h1 (Subgroup.mem_top g)

/-- A set whose loops are contractible in the whole space gives the trivial subgroup. -/
theorem loops_eq_bot (hx : x ∈ W)
    (h : ∀ γ : Path x x, (∀ s, γ s ∈ W) → γ.Homotopic (Path.refl x)) : loops W hx = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  obtain ⟨γ, hγ, rfl⟩ := exists_of_mem_loops hg
  exact cls_eq_one (h γ hγ)

theorem loops_eq_bot_of_isSimplyConnected (hx : x ∈ W) (hW : IsSimplyConnected W) :
    loops W hx = ⊥ := by
  have := hW.simplyConnectedSpace
  refine (Subgroup.eq_bot_iff_forall _).mpr ?_
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim p 1]
  exact map_one _

/-- Let `V ∩ W` be path connected.  If every loop in `W` is contractible in `V ∪ W`, then
`π₁(V) → π₁(V ∪ W)` is onto. -/
theorem surjective_map_of_null (hV : IsOpen V) (hW : IsOpen W) (hVW : V ∪ W = univ)
    (hc : IsPathConnected (V ∩ W)) (hxV : x ∈ V) (hxW : x ∈ W)
    (h : ∀ γ : Path x x, (∀ s, γ s ∈ W) → γ.Homotopic (Path.refl x)) :
    Function.Surjective (FundamentalGroup.map (incl V) ⟨x, hxV⟩) := by
  have h1 := sup_loops hV hW hVW hc hxV hxW
  rw [loops_eq_bot hxW h, sup_bot_eq] at h1
  exact MonoidHom.range_eq_top.mp h1

/-- Let `V ∩ W` be path connected.  If `W` is simply connected, then `π₁(V) → π₁(V ∪ W)` is
onto. -/
theorem surjective_map_of_isSimplyConnected (hV : IsOpen V) (hW : IsOpen W) (hVW : V ∪ W = univ)
    (hc : IsPathConnected (V ∩ W)) (hxV : x ∈ V) (hxW : x ∈ W) (h : IsSimplyConnected W) :
    Function.Surjective (FundamentalGroup.map (incl V) ⟨x, hxV⟩) := by
  have h1 := sup_loops hV hW hVW hc hxV hxW
  rw [loops_eq_bot_of_isSimplyConnected hxW h, sup_bot_eq] at h1
  exact MonoidHom.range_eq_top.mp h1

/-- A path connected space is simply connected if its fundamental group at one point is trivial. -/
theorem simplyConnectedSpace_of_subsingleton [PathConnectedSpace X] (x : X)
    [Subsingleton (FundamentalGroup X x)] : SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun y γ ↦ ?_⟩
  have h : Subsingleton (FundamentalGroup X y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).injective.subsingleton
  exact Path.Homotopic.Quotient.eq.mp (h.elim (cls γ) (cls (Path.refl y)))

/-- **A union of two simply connected open sets with path connected intersection is simply
connected.** -/
theorem simplyConnectedSpace_of_union (hV : IsOpen V) (hW : IsOpen W) (hVW : V ∪ W = univ)
    (hc : IsPathConnected (V ∩ W)) (hV' : IsSimplyConnected V) (hW' : IsSimplyConnected W) :
    SimplyConnectedSpace X := by
  obtain ⟨x, hxV, hxW⟩ := hc.nonempty
  have : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← hVW]
    exact hV'.isPathConnected.union hW'.isPathConnected ⟨x, hxV, hxW⟩
  have h1 := sup_loops hV hW hVW hc hxV hxW
  rw [loops_eq_bot_of_isSimplyConnected hxV hV', loops_eq_bot_of_isSimplyConnected hxW hW',
    sup_bot_eq] at h1
  have h2 : ∀ g : FundamentalGroup X x, g = 1 := fun g ↦
    Subgroup.mem_bot.mp (by
      rw [h1]
      exact Subgroup.mem_top g)
  have : Subsingleton (FundamentalGroup X x) := ⟨fun g g' ↦ (h2 g).trans (h2 g').symm⟩
  exact simplyConnectedSpace_of_subsingleton x

end Maps

end

end GroupApproximation.Aspherical
