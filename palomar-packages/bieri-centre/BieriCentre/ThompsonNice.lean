/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Mirror
public import BieriCentre.Thompson

/-!
# Thompson's group moves its break points freely enough

* `thompsonNice`: `Nice thompson omegaSet`.
* `thompsonMirror`: the mirror `x ↦ 1 - x`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

/-- The properties of `F` and `Ω`. -/
lemma thompsonNice : Nice thompson omegaSet where
  inv _ hb _ hx := omega_inv hb hx
  left _ hc E hE := omega_left hc E hE
  trans S S' hS hS' hc := omega_trans S S' hS hS' hc

/-- The mirror. -/
def rho : ℚ ≃ ℚ where
  toFun x := 1 - x
  invFun x := 1 - x
  left_inv x := sub_sub_cancel 1 x
  right_inv x := sub_sub_cancel 1 x

lemma thompsonMirror : Mirror thompson omegaSet rho where
  anti _ _ h := sub_lt_sub_left h 1
  invol x := sub_sub_cancel 1 x
  mem _ hx := omega_mirror hx
  conj _ hb := thompson_mirror hb

end BieriCentre
