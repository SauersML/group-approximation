import GroupApproximation.Dye.Actions
import GroupApproximation.Dye.Digits

/-!
# Groups with the orbits of the odometer

`HasOdometerOrbits G` says that `G` has a free ergodic action on the `2`-adic integers with the
orbits of the odometer.  For all countably infinite amenable groups this follows from the theorems
of D. Ornstein and B. Weiss and of H. Dye, which are not used here.  Here it is proved for the
integers (`hasOdometerOrbits_int`) and for products of two such groups (`HasOdometerOrbits.prod`),
and so for all groups `ℤ ^ d` with `d ≥ 1` (`hasOdometerOrbits_int_pow`).

For products, write the digits of two `2`-adic integers alternately into one (`join`).  This
preserves the measure, and two points have digits that differ in finitely many places if and only if
this is true for both components.
-/

open Filter MeasureTheory Set

namespace NoQuantitativeDye

/-! ## Two sequences of digits in one -/

/-- The digits of the first sequence at the even places, those of the second at the odd ones. -/
def weave : (ℕ → Bool) × (ℕ → Bool) ≃ (ℕ → Bool) where
  toFun p n := if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)
  invFun c := (fun i ↦ c (2 * i), fun i ↦ c (2 * i + 1))
  left_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · exact (if_pos (by omega)).trans (congrArg p.1 (by omega))
    · exact (if_neg (by omega)).trans (congrArg p.2 (by omega))
  right_inv c := by
    funext n
    by_cases h : n % 2 = 0
    · exact (if_pos h).trans (congrArg c (by omega))
    · exact (if_neg h).trans (congrArg c (by omega))

theorem weave_even (p : (ℕ → Bool) × (ℕ → Bool)) (i : ℕ) : weave p (2 * i) = p.1 i :=
  congrFun (congrArg Prod.fst (weave.symm_apply_apply p)) i

theorem weave_odd (p : (ℕ → Bool) × (ℕ → Bool)) (i : ℕ) : weave p (2 * i + 1) = p.2 i :=
  congrFun (congrArg Prod.snd (weave.symm_apply_apply p)) i

theorem continuous_weave : Continuous weave := by
  refine continuous_pi fun n ↦ ?_
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (continuous_congr fun p ↦ weave_even p i).2 ((continuous_apply i).comp continuous_fst)
  · exact (continuous_congr fun p ↦ weave_odd p i).2 ((continuous_apply i).comp continuous_snd)

/-- Two `2`-adic integers in one, with alternating digits. -/
noncomputable def join : ℤ_[2] × ℤ_[2] ≃ₜ ℤ_[2] :=
  (digits.prodCongr digits).trans
    ((Continuous.homeoOfEquivCompactToT2 continuous_weave).trans digits.symm)

theorem digit_join (p : ℤ_[2] × ℤ_[2]) : digit (join p) = weave (digit p.1, digit p.2) :=
  digits.apply_symm_apply (weave (digit p.1, digit p.2))

theorem digit_join_even (p : ℤ_[2] × ℤ_[2]) (i : ℕ) : digit (join p) (2 * i) = digit p.1 i := by
  rw [digit_join, weave_even]

theorem digit_join_odd (p : ℤ_[2] × ℤ_[2]) (i : ℕ) :
    digit (join p) (2 * i + 1) = digit p.2 i := by
  rw [digit_join, weave_odd]

theorem sameTail_join (p q : ℤ_[2] × ℤ_[2]) : SameTail (digit (join p)) (digit (join q)) ↔
    SameTail (digit p.1) (digit q.1) ∧ SameTail (digit p.2) (digit q.2) := by
  constructor
  · intro h
    constructor
    · refine Set.Finite.subset
        (Set.Finite.preimage (f := fun i : ℕ ↦ 2 * i) (fun i _ j _ hij ↦ ?_) h) fun i hi ↦ ?_
      · have h1 : 2 * i = 2 * j := hij
        omega
      · change digit (join p) (2 * i) ≠ digit (join q) (2 * i)
        rw [digit_join_even, digit_join_even]
        exact hi
    · refine Set.Finite.subset
        (Set.Finite.preimage (f := fun i : ℕ ↦ 2 * i + 1) (fun i _ j _ hij ↦ ?_) h) fun i hi ↦ ?_
      · have h1 : 2 * i + 1 = 2 * j + 1 := hij
        omega
      · change digit (join p) (2 * i + 1) ≠ digit (join q) (2 * i + 1)
        rw [digit_join_odd, digit_join_odd]
        exact hi
  · rintro ⟨h1, h2⟩
    refine Set.Finite.subset ((Set.Finite.image (fun i : ℕ ↦ 2 * i) h1).union
      (Set.Finite.image (fun i : ℕ ↦ 2 * i + 1) h2)) fun n hn ↦ ?_
    have hn' : digit (join p) n ≠ digit (join q) n := hn
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [digit_join_even, digit_join_even] at hn'
      exact Or.inl ⟨i, hn', rfl⟩
    · rw [digit_join_odd, digit_join_odd] at hn'
      exact Or.inr ⟨i, hn', rfl⟩

theorem haar_pos_eq {n p : ℕ} (hp : p < 2 ^ n) : haar.real {x | pos n x = p} = (1 / 2) ^ n :=
  (measureReal_pos_eq measurePreserving_odometer (π := id) measurable_id odometer_apply n p).trans
    (if_pos hp)

theorem measurePreserving_join : MeasurePreserving join (haar.prod haar) haar := by
  refine measurePreserving_of_pos join.continuous.measurable fun n p ↦ ?_
  by_cases hp : p < 2 ^ n
  · obtain ⟨z, hz⟩ : ∃ z, pos n (join z) = p :=
      ⟨join.symm (p : ℤ_[2]), by
        rw [join.apply_symm_apply, pos_natCast, Nat.mod_eq_of_lt hp]⟩
    have h1 : {w | pos n (join w) = p} = {x | pos ((n + 1) / 2) x = pos ((n + 1) / 2) z.1} ×ˢ
        {y | pos (n / 2) y = pos (n / 2) z.2} := by
      ext w
      change pos n (join w) = p ↔
        pos ((n + 1) / 2) w.1 = pos ((n + 1) / 2) z.1 ∧ pos (n / 2) w.2 = pos (n / 2) z.2
      rw [← hz, pos_eq_iff, pos_eq_iff, pos_eq_iff]
      constructor
      · intro h
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have h2 := h (2 * i) (by omega)
          rwa [digit_join_even, digit_join_even] at h2
        · have h2 := h (2 * i + 1) (by omega)
          rwa [digit_join_odd, digit_join_odd] at h2
      · rintro ⟨h1, h2⟩ i hi
        obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
        · rw [digit_join_even, digit_join_even]
          exact h1 j (by omega)
        · rw [digit_join_odd, digit_join_odd]
          exact h2 j (by omega)
    rw [h1, measureReal_prod_prod, haar_pos_eq (pos_lt _ _), haar_pos_eq (pos_lt _ _),
      haar_pos_eq hp, ← pow_add]
    exact congrArg (fun k ↦ (1 / 2 : ℝ) ^ k) (by omega)
  · have h1 : {w | pos n (join w) = p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w (hw : pos n (join w) = p) ↦ hp (hw ▸ pos_lt n (join w))
    have h2 : {x | pos n x = p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x (hx : pos n x = p) ↦ hp (hx ▸ pos_lt n x)
    rw [h1, h2, measureReal_empty, measureReal_empty]

/-! ## Actions with the orbits of the odometer -/

theorem ae_mem_range_odometer : ∀ᵐ x ∂haar, ∀ y,
    y ∈ (Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x) ↔ SameTail (digit x) (digit y) := by
  filter_upwards [ae_sameTail_iff] with x hx y
  rw [hx y]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, odometer_zpow n x⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, odometer_zpow n x⟩

variable {G H : Type} [Group G] [Group H]

/-- A free action that preserves the measure and has the orbits of the odometer is ergodic. -/
theorem isFreeErgodic_of_orbits {σ : G →* Equiv.Perm ℤ_[2]}
    (hm : ∀ g, MeasurePreserving (σ g) haar haar) (hf : ∀ g, g ≠ 1 → ∀ᵐ x ∂haar, σ g x ≠ x)
    (ho : ∀ᵐ x ∂haar,
      (Set.range fun g ↦ σ g x) = Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x) :
    IsFreeErgodic haar σ where
  measurePreserving := hm
  free := hf
  ergodic s hs hinv := by
    have h1 : odometer ⁻¹' s ≤ᵐ[haar] s := by
      refine ho.mono fun x hx h ↦ ?_
      have h2 : odometer x ∈ Set.range fun g ↦ σ g x := by
        rw [hx]
        exact ⟨1, zpow_one_apply odometer x⟩
      obtain ⟨g, hg⟩ := h2
      have h3 : σ g x = odometer x := hg
      have h4 : x ∈ σ g ⁻¹' s := by
        rw [Set.mem_preimage, h3]
        exact h
      rw [hinv g] at h4
      exact h4
    exact (ergodic_odometer.ae_empty_or_univ_of_preimage_ae_le hs.nullMeasurableSet h1).imp
      ae_eq_empty.1 ae_eq_univ.1

/-- **The integers.** -/
theorem hasOdometerOrbits_int : HasOdometerOrbits (Multiplicative ℤ) := by
  have ho : ∀ᵐ x ∂haar, (Set.range fun g ↦ zpowersHom (Equiv.Perm ℤ_[2]) odometer.toEquiv g x) =
      Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x :=
    ae_of_all _ fun x ↦ Set.ext fun y ↦
      ⟨fun ⟨g, hg⟩ ↦ ⟨g.toAdd, hg⟩, fun ⟨n, hn⟩ ↦ ⟨Multiplicative.ofAdd n, hn⟩⟩
  refine ⟨zpowersHom _ odometer.toEquiv,
    isFreeErgodic_of_orbits (fun g ↦ ?_) (fun g hg ↦ ?_) ho, ho⟩
  · exact measurePreserving_zpow odometer measurePreserving_odometer g.toAdd
  · refine ae_of_all _ fun x hx ↦ hg ?_
    have h1 : (odometer.toEquiv ^ g.toAdd) x = x := hx
    rw [odometer_zpow, add_eq_left] at h1
    have h2 : g.toAdd = 0 := by exact_mod_cast h1
    exact Multiplicative.toAdd.injective h2

theorem HasOdometerOrbits.of_mulEquiv (e : G ≃* H) (h : HasOdometerOrbits H) :
    HasOdometerOrbits G := by
  obtain ⟨σ, hσ, hoσ⟩ := h
  have ho : ∀ᵐ x ∂haar, (Set.range fun g ↦ (σ.comp e.toMonoidHom) g x) =
      Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x :=
    hoσ.mono fun x hx ↦ (e.surjective.range_comp fun h ↦ σ h x).trans hx
  exact ⟨σ.comp e.toMonoidHom, isFreeErgodic_of_orbits (fun g ↦ hσ.measurePreserving (e g))
    (fun g hg ↦ hσ.free (e g) fun h ↦ hg (e.injective (h.trans (map_one e).symm))) ho, ho⟩

/-! ## Products -/

/-- Two actions, each on its own component. -/
def pairAction {X Y : Type} (σ : G →* Equiv.Perm X) (τ : H →* Equiv.Perm Y) :
    G × H →* Equiv.Perm (X × Y) where
  toFun g := Equiv.prodCongr (σ g.1) (τ g.2)
  map_one' := Equiv.ext fun x ↦ Prod.ext
    (congrArg (fun f : Equiv.Perm X ↦ f x.1) (map_one σ))
    (congrArg (fun f : Equiv.Perm Y ↦ f x.2) (map_one τ))
  map_mul' g h := Equiv.ext fun x ↦ Prod.ext
    (congrArg (fun f : Equiv.Perm X ↦ f x.1) (map_mul σ g.1 h.1))
    (congrArg (fun f : Equiv.Perm Y ↦ f x.2) (map_mul τ g.2 h.2))

/-- The product of two actions on the `2`-adic integers, again on the `2`-adic integers. -/
noncomputable def joinAction (σ : G →* Equiv.Perm ℤ_[2]) (τ : H →* Equiv.Perm ℤ_[2]) :
    G × H →* Equiv.Perm ℤ_[2] :=
  (Equiv.permCongrHom join.toEquiv).toMonoidHom.comp (pairAction σ τ)

theorem joinAction_join (σ : G →* Equiv.Perm ℤ_[2]) (τ : H →* Equiv.Perm ℤ_[2]) (g : G × H)
    (p : ℤ_[2] × ℤ_[2]) : joinAction σ τ g (join p) = join (σ g.1 p.1, τ g.2 p.2) :=
  congrArg (fun q : ℤ_[2] × ℤ_[2] ↦ join (σ g.1 q.1, τ g.2 q.2)) (join.symm_apply_apply p)

/-- **Products.** -/
theorem HasOdometerOrbits.prod (hG : HasOdometerOrbits G) (hH : HasOdometerOrbits H) :
    HasOdometerOrbits (G × H) := by
  obtain ⟨σ, hσ, oσ⟩ := hG
  obtain ⟨τ, hτ, oτ⟩ := hH
  have hJ : MeasurePreserving join.symm haar (haar.prod haar) :=
    MeasurePreserving.symm join.toMeasurableEquiv measurePreserving_join
  have hfst : MeasurePreserving (fun x ↦ (join.symm x).1) haar haar :=
    (measurePreserving_fst (μ := haar) (ν := haar)).comp hJ
  have hsnd : MeasurePreserving (fun x ↦ (join.symm x).2) haar haar :=
    (measurePreserving_snd (μ := haar) (ν := haar)).comp hJ
  have hm : ∀ g, MeasurePreserving (joinAction σ τ g) haar haar := fun g ↦
    measurePreserving_join.comp
      (((hσ.measurePreserving g.1).prod (hτ.measurePreserving g.2)).comp hJ)
  have hf : ∀ g, g ≠ 1 → ∀ᵐ x ∂haar, joinAction σ τ g x ≠ x := by
    intro g hg
    have h1 : ∀ x, joinAction σ τ g x = x →
        σ g.1 (join.symm x).1 = (join.symm x).1 ∧ τ g.2 (join.symm x).2 = (join.symm x).2 := by
      intro x hx
      obtain ⟨p, rfl⟩ := join.surjective x
      rw [joinAction_join] at hx
      have h2 : (σ g.1 p.1, τ g.2 p.2) = p := join.injective hx
      rw [join.symm_apply_apply]
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    by_cases h2 : g.1 = 1
    · have h3 : g.2 ≠ 1 := fun h ↦ hg (Prod.ext h2 h)
      have h4 := hsnd.quasiMeasurePreserving.ae (hτ.free g.2 h3)
      exact h4.mono fun x hx h ↦ hx (h1 x h).2
    · have h4 := hfst.quasiMeasurePreserving.ae (hσ.free g.1 h2)
      exact h4.mono fun x hx h ↦ hx (h1 x h).1
  have ho : ∀ᵐ x ∂haar, (Set.range fun g ↦ joinAction σ τ g x) =
      Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x := by
    have o1 := hfst.quasiMeasurePreserving.ae (oσ.and ae_mem_range_odometer)
    have o2 := hsnd.quasiMeasurePreserving.ae (oτ.and ae_mem_range_odometer)
    filter_upwards [o1, o2, ae_mem_range_odometer] with x h1 h2 h3
    obtain ⟨p, rfl⟩ := join.surjective x
    simp only [Homeomorph.symm_apply_apply] at h1 h2
    refine Set.ext fun y ↦ ?_
    obtain ⟨q, rfl⟩ := join.surjective y
    rw [h3 (join q), sameTail_join, ← h1.2 q.1, ← h2.2 q.2, ← h1.1, ← h2.1]
    constructor
    · rintro ⟨g, hg⟩
      have h5 : (σ g.1 p.1, τ g.2 p.2) = q :=
        join.injective ((joinAction_join σ τ g p).symm.trans hg)
      exact ⟨⟨g.1, congrArg Prod.fst h5⟩, ⟨g.2, congrArg Prod.snd h5⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), (joinAction_join σ τ (a, b) p).trans (congrArg join (Prod.ext ha hb))⟩
  exact ⟨joinAction σ τ, isFreeErgodic_of_orbits hm hf ho, ho⟩

/-- **The groups `ℤ ^ d` with `d ≥ 1`.** -/
theorem hasOdometerOrbits_int_pow (d : ℕ) :
    HasOdometerOrbits (Multiplicative (Fin (d + 1) → ℤ)) := by
  induction d with
  | zero =>
    exact hasOdometerOrbits_int.of_mulEquiv
      (AddEquiv.toMultiplicative (AddEquiv.funUnique (Fin 1) ℤ))
  | succ d ih =>
    have e : (Fin (d + 1 + 1) → ℤ) ≃+ ℤ × (Fin (d + 1) → ℤ) :=
      (Fin.consLinearEquiv ℤ fun _ : Fin (d + 1 + 1) ↦ ℤ).symm.toAddEquiv
    exact (hasOdometerOrbits_int.prod ih).of_mulEquiv
      ((AddEquiv.toMultiplicative e).trans (MulEquiv.prodMultiplicative ℤ (Fin (d + 1) → ℤ)))

end NoQuantitativeDye
