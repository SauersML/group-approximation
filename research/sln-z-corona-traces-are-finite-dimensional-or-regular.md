---
rg: 2
id: sln-z-corona-traces-are-finite-dimensional-or-regular
kind: claim
title: A matrix corona representation of SL_4(Z) with block SL_2(Z) norm below four has limit traces vanishing off the centre, also on almost invariant corners
distinct_from:
  sl4z-corona-representations-have-block-sl2-norm-four: that asks for norm four in every corona representation and is open; this describes what a counterexample must look like.
  sl4z-block-sl2-norm-four-unless-unipotent-spectrum-is-full: that shows a counterexample has full unipotent spectrum; this shows that all its normalized limit traces vanish off the centre, for the whole space and for every almost invariant corner.
---
Let `d ≥ 3`, `G = SL_d(Z)` with centre `C`, and let `φ_n : G -> U(k_n)` satisfy `‖φ_n(gh) − φ_n(g)φ_n(h)‖ -> 0` for all
`g, h`, in operator norm. Let `π : C*(G) -> Q_k = prod M_(k_n) / sum M_(k_n)` be the induced map. Let `P_n ∈ M_(k_n)` be nonzero
projections with `‖[P_n, φ_n(g)]‖_F / ‖P_n‖_F -> 0` for every `g`, for example `P_n = 1`. Here `‖·‖_F` is the Frobenius norm.

**Dichotomy.** At least one of the following holds.
- **(A)** Some irreducible finite-dimensional unitary representation `ρ` of `G` factors through `π`, so
  `‖π(x)‖ ≥ ‖ρ(x)‖` for all `x ∈ C*(G)`.
- **(B)** `Tr(P_n φ_n(g)) / rank(P_n) -> 0` for every `g ∈ G \ C`.

**Consequence for the crux.** Let `d = 4`, let `z = S + S^-1 + T + T^-1` for the block `SL_2(Z)`, and suppose `‖π(z)‖ < 4`. Then:
1. (B) holds for every such sequence `(P_n)`. In particular `Tr(φ_n(g)) / k_n -> 0` for every `g ≠ ±1`.
2. `rank(P_n) -> ∞` for every such sequence.
3. `π` weakly contains the representation of `G` induced from some character of `C`. So `‖π(z)‖ ≥ κ`, where `κ` is the norm of
   `z` in the regular representation.

Every unital map from `C*(SL_4(Z))` to a matrix corona comes from such a sequence `(φ_n)`, because unitaries of the corona lift to
unitaries. So 1 to 3 are necessary conditions on every counterexample to `sl4z-corona-representations-have-block-sl2-norm-four`.
They are not sufficient: nontrivial irreducible representations of `SL_4(Z/pZ)`, for primes `p -> ∞`, satisfy 1 and have norm 4.

**What it does not say.** It does not decide the crux. Matrix models of `C*_r(SL_4(Z))`, if they exist, satisfy 1 to 3.
The proof is a short application of Bekka's classification of characters; no novelty is claimed.
