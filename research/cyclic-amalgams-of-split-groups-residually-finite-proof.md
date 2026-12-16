---
rg: 2
id: cyclic-amalgams-of-split-groups-residually-finite-proof
kind: route
title: Cut the cycle into two chains along a free product that is a retract of both, and use that amalgams over a common retract inherit the residual property
target: cyclic-amalgams-of-split-groups-residually-finite
requires: []
---
Each class `C` in the target is closed under subgroups, quotients and finite direct products. So if `V` is residually `C` and
`x_1, ..., x_s` are nontrivial elements of `V`, there is one normal subgroup `N` of `V` with `V/N` in `C` that contains no `x_j`: intersect
one such subgroup for each `x_j`. A subgroup `E` of `V` is a *retract* if there is a homomorphism `V -> E` that is the identity on `E`.

## 1. Amalgams over a common retract

**Lemma 1.** Let `V` and `V'` be residually `C` with a common subgroup `E`, and let `rho : V -> E`, `rho' : V' -> E` be retractions. Then
`W = V *_E V'` is residually `C`.

*Step 1: reduction to vertex groups in `C`.* Let `w` in `W` be nontrivial. The maps `rho` and `rho'` agree on `E`, so they define a retraction
`W -> E`. If `w` is in `E`, then `w` survives in `E`, which is a quotient of `W` and residually `C`, and we are done. Otherwise `w = g_1 ... g_s`
with `s >= 1` and letters alternately from `V` minus `E` and `V'` minus `E`. For a letter `g_j` in `V` put `m_j = g_j rho(g_j)^(-1)`; it is
nontrivial since `g_j` is not in `E`. In the same way `m_j = g_j rho'(g_j)^(-1)` for the letters in `V'`. Choose a normal subgroup `N` of `V` with
`V/N` in `C` that contains none of the `m_j` in `V`, and a normal subgroup `N'` of `V'` with `V'/N'` in `C` that contains none of the `m_j` in `V'` (the whole group, if there are none). Put

`R = N ∩ N' ∩ E`, `N_1 = N ∩ rho^(-1)(R)`, `N_1' = N' ∩ rho'^(-1)(R)`.

`R` is normal in `E`, and `E/R` embeds in `V/N x V'/N'`, so it is in `C`. `N_1` is normal in `V`, and `V/N_1` embeds in `V/N x E/R`, so it is in
`C`. For `e` in `E` we have `rho(e) = e`, so `N_1 ∩ E = N ∩ R = R`. As `rho(N_1) <= R`, `rho` induces a retraction of `V/N_1` onto
`E/R`. The same holds for `V'` and `N_1'`. So `W` maps onto the amalgam `W_1 = (V/N_1) *_(E/R) (V'/N_1')`.

No letter `g_j` in `V` lies in `E N_1`: if `g_j = e n` with `e` in `E`, `n` in `N_1`, then `m_j = e n rho(n)^(-1) e^(-1)`, and `n` is in `N`,
`rho(n)` is in `R <= N`, so `m_j` is in `N`, a contradiction. The same holds for `V'`. So the image of `w` in `W_1` is a reduced word of
length `s >= 1`, and it is nontrivial. It remains to prove the lemma for `W_1`.

*Step 2: vertex groups in `C`.* Let `P`, `P'` be in `C` with a common retract `F` and retractions `q`, `q'`, and let `W_1 = P *_F P'`. Let
`S = { (x, x') in P x P' : q(x) = q'(x') }`. It is in `C`. The homomorphisms `P -> S`, `x -> (x, q(x))`, and `P' -> S`, `x' -> (q'(x'), x')`, agree on
`F` and are injective. So they define `sigma : W_1 -> S`, injective on `P` and on `P'`. Its kernel `D` meets every conjugate of `P` and `P'` trivially, so it acts
freely on the Bass--Serre tree of `W_1` and is a free group. The group `W_1/D` is in `C`. Let `w` in `W_1` be nontrivial. If `w` is not in `D`, it survives in
`W_1/D`. Let `w` be in `D`. We look for a characteristic subgroup `D_1` of `D` that does not contain `w` and for which `W_1/D_1` is in `C`; `D_1`
is then normal in `W_1`.

* *Solvable or amenable groups.* Free groups are residually solvable, so some derived subgroup `D_1 = D^(n)` does not contain `w`. The group `W_1/D_1` is an
  extension of `W_1/D` by the solvable group `D/D_1`.
* *Finite groups.* `P` and `P'` are finite, so `W_1` is finitely generated, `D` has finite index, and `D` is finitely generated. `D` is residually finite. Take a
  subgroup of `D` of finite index `d` that does not contain `w`, and let `D_1` be the intersection of all subgroups of `D` of index `d`. There are finitely many, so
  `D_1` has finite index; it is characteristic.
* *Finite `p`-groups.* As before `D` is finitely generated, and free groups are residually finite `p`-groups. Take a normal subgroup of `D` of index `p^e` that
  does not contain `w`, and let `D_1` be the intersection of all normal subgroups of `D` of index `p^e`. There are finitely many, so `D/D_1` embeds in a finite
  product of `p`-groups, and `W_1/D_1` is a finite `p`-group. ∎

## 2. Chains

Let `alpha_i : G_i -> A_i` and `beta_i : G_i -> B_i` be the two components of `pi_i`. So `alpha_i` is a retraction onto `A_i` that kills `B_i`, and `beta_i` is a
retraction onto `B_i` that kills `A_i`. For consecutive indices, renumbered `1, ..., l`, let

`V_l = G_1 *_(B_1 = A_2) G_2 * ... *_(B_(l-1) = A_l) G_l`

(gluing by `phi_1, ..., phi_(l-1)`).

**Lemma 2.** `V_l` is residually `C` for `l >= 1`. For `l >= 2` the natural map `A_1 * B_l -> V_l` is injective and its image is a retract of `V_l`.

*Proof.* `B_l` is a retract of `V_l`: use `beta_l` on `G_l` and the trivial map on the other `G_i`. These maps agree on the glued subgroups, because `beta_l` kills
`A_l`. For the first statement use induction on `l`. `V_1 = G_1`. For `l >= 2`, `V_l` is the amalgam of `V_(l-1)` and `G_l` over `B_(l-1) = A_l`, which is a
retract of `V_(l-1)` as just shown, and a retract of `G_l` by `alpha_l`. Apply Lemma 1.

Let `l >= 2`. Define `tau : V_l -> A_1 * B_l` by `alpha_1` on `G_1`, `beta_l` on `G_l`, and the trivial map on the other `G_i`. On each glued subgroup the two maps
in question are trivial, since `alpha_1` kills `B_1` and `beta_l` kills `A_l`. So `tau` is defined. The composition `A_1 * B_l -> V_l -> A_1 * B_l` is the identity on
`A_1` and on `B_l`, so it is the identity. ∎

## 3. Proof of Theorem 1

Let `V` be the chain `G_1, G_2` and `V'` the chain `G_3, ..., G_k`, which has `k - 2 >= 2` groups. By Lemma 2, `V` contains `A_1 * B_2` as a retract, and `V'` contains
`A_3 * B_k` as a retract. Let `E = A_1 * B_2`, and embed `E` in `V'` by `phi_2 : B_2 -> A_3` and `phi_k^(-1) : A_1 -> B_k`. Comparing presentations,
`Gamma = V *_E V'`: `phi_1` is used in `V`, `phi_3, ..., phi_(k-1)` in `V'`, and `phi_2`, `phi_k` in `E`. By Lemmas 1 and 2, `Gamma` is residually `C`. The groups `G_i` embed
in `V` or `V'`, and these embed in `Gamma`. ∎

## 4. Proof of Corollary 2

`Hbar_k(G,phi)` is the group `Gamma` of Theorem 1 for `k` copies of `G`, and `Hig_k(G,phi)` is its semidirect product with a cyclic group of order `k`
(Section 1 of arXiv:1712.07191). Let `H = Hig_k(G,phi)`, `Gamma = Hbar_k(G,phi)`, and let `g` in `H` be nontrivial. If `g` is not in `Gamma`, it survives in the cyclic group `H/Gamma`, which is in `C` in each case considered. If
`g` is in `Gamma`, take a normal subgroup `M` of `Gamma` with `Gamma/M` in `C` and `g` not in `M`. The intersection `M_1` of the conjugates of `M` in `H` is an intersection of at most `k` of them, so
`Gamma/M_1` is in `C`, and `H/M_1` is an extension of the cyclic group of order `k` by `Gamma/M_1`. So `H/M_1` is in `C` if `C` is the class of finite, solvable or amenable groups,
and also for finite `p`-groups if `k` is a power of `p`. Residually amenable groups are sofic. ∎

## 5. Proof of Proposition 3

Let `C_i` be the factor `Z/6` of `G_i = A_i x B_i x C_i`. Map `G_1` and `G_2` to `C_1 * C_2` by the projections to `C_1` and to `C_2`, and the other `G_i` trivially. All `A_i` and
`B_i` go to `1`, so this defines a homomorphism from `Gamma = Hbar_k(G,phi)` to `C_1 * C_2`. The natural map `C_1 * C_2 -> Gamma` followed by it is the identity. So `Gamma` contains the free product
`C_1 * C_2`. Let `u` in `C_1` have order `2` and `v` in `C_2` have order `3`. The commutator `[u,v]` is nontrivial in `C_1 * C_2`. In a nilpotent group two elements of
coprime finite orders commute. So `[u,v]` is trivial in every nilpotent quotient of `Gamma`, and of every group that contains `Gamma`, such as `Hig_k(G,phi)`. ∎
