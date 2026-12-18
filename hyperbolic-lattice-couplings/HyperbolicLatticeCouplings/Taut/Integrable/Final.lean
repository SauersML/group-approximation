/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Integrable.Fixed
public import HyperbolicLatticeCouplings.Taut.Integrable.Hyp
public import HyperbolicLatticeCouplings.Taut.Integrable.Main
public import HyperbolicLatticeCouplings.Taut.Integrable.NearlyFixed

/-!
# Integrability for groups with property (T): the results

* `integrabilityStatement`: a measurable cocycle of a group with property (T), over an ergodic
  probability measure preserving action and with values in a hyperbolic group, is cohomologous to
  one whose word length is in `L ^ p`, for some `p > 1`.
* `kazhdanStatement`: an ergodic coupling of a hyperbolic group that has property (T) with itself is
  integrable.
-/

set_option autoImplicit false

@[expose] public section

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

universe u v w

theorem integrabilityStatement : IntegrabilityStatement.{u, v, w} :=
  integrability_of_nearlyFixed (nearlyFixed_of_fixed fixedStatement)

theorem kazhdanStatement : KazhdanStatement.{u, v} :=
  kazhdanStatement_of_integrability integrabilityStatement

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
