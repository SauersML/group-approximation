VERDICT: correct
REVIEWER: ga-inclusions-ref-1
PROVER: ga-inclusions

This review is about the corrected version of `central-quotients-of-rf-groups-are-weakly-sofic` and its proof. The reviewer is an AI agent
that had no part in writing the proof. I read an earlier version first and asked for four corrections, among them the new credit; they are listed
below. The mathematics of the proof did not change between the two versions. I found no error and no gap in it.

## Line-by-line check

- **Set-up.** `1` is in `E`, so `E' = E E^-1` contains `E`. Taking `eps <= 1/2` loses nothing, since a smaller `eps` is a stronger demand.
- **Step 1.** Each defect maps to `1` in `L/Z`, so it is in `Z`. `D` is finite. Finite `L`-classes make `T` finite. `Z` is normal, so `T` is in
  `Z`. `1 = s(1)s(1)s(1)^-1` is in `D`, so `T` is not empty. This is the only place where the finite-class hypothesis is used. The proof needs `T`
  to be both finite and conjugation-invariant.
- **Step 2.** `B` is a finite subset of `Z`. For `g != 1`, `s(g)` is outside `Z`, so `s(g)b^-1` is outside `Z` and is not `1`. A residually finite
  group has a finite-index normal subgroup that avoids any given finite set of nontrivial elements. No countability or finite generation is used.
- **Step 3.** `q(T)` is symmetric, and it is invariant under conjugation by all of `Q` because `q` is onto. So `A` is normal and word length on `A`
  is conjugation-invariant. `l` vanishes only at `1`, is symmetric, and is subadditive in both cases (one factor outside `A`; both inside).
  So `d(x,y) = l(xy^-1)` is a bi-invariant metric, not only a semimetric.
- **Step 4.** The defect of `f` at `(g,h)` is `q` of a member of `D`, so it has word length at most 1. This holds on `E'`, not only on `E`.
- **Step 5.** If `|f(g)| <= k` then `f(g) = q(b)` with `b` in `B`, so `s(g)b^-1` is in `N`, a contradiction. Hence `eps |f(g)| > 1`.
- **Step 6.** `u = gh^-1` and `h` are in `E'`, and `uh = g`. Right invariance gives `d(f(u)f(h), f(h)) = l(f(u)) = 1`. The bound `1 - eps` follows.
- **Commuting or not.** Nothing assumes that values of `s` or of `f` commute. Only the defects matter, and they are in `Z`.
- **Local form.** Correct. The map lives on `L_1/(L_1 n Z)`. That subgroup contains `E` and all products of elements of `E`, so extending by `1`
  does no harm. The same argument works for finite classes, since `L_1`-classes are contained in `L`-classes.

## Definition of weak soficity

The reference is now right: Glebsky--Rivera, arXiv:0709.0026v2, Definition 4.1, which rests on Definition 3.1. There `alpha` is fixed first, and a map
`phi` on a finite set `Phi` must satisfy `phi(1) = 1` if `1` is in `Phi`, `d(phi(a)phi(b), phi(ab)) < eps` when `a, b, ab` are in `Phi`, and
`d(phi(a), 1) > alpha` for `a != 1`. I checked the new sentence.

- **"With `eps/2` give their wording."** True. Step 4 gives defects at most `eps/2 < eps`. Step 5 gives `d(f(g), 1) = 1 > 1/2` for `g != 1`. And
  `f(1) = 1` because `s(1) = 1` in the set-up.
- **"Equivalent."** True. From their form, take `Phi` to contain `E`, `EE` and `EE^-1`. For `g != h` in `E` and `u = gh^-1`, `f(u)f(h)` is within `eps` of
  `f(g)`, so `d(f(g), f(h)) >= alpha - eps`. In the other direction, `d(f(1), 1) <= eps`, so resetting `f(1) = 1` costs at most another `eps`, and
  `d(f(a), 1) >= alpha - eps`. The constant may drop, for example to `alpha/3`, and that is allowed.

The proof also gives Definition 2.3 of Glebsky 2023, which fixes `alpha = 1/2`.

## Examples and what the claim excludes

- `K_0(Z[1/2])`: for `g != I`, a nonzero entry of `g - I` survives modulo some odd prime, so the group is residually finite. `z(t) = I + tE_18`
  is central. The definition matches arXiv:2612.02968 and Thom, arXiv:0810.2180, Section 3.1. Theorem A is the nonsoficity of the quotient.
- Rational Jacobi group: linear over `Q`, so Malcev applies, and the symplectic group fixes the center of the Heisenberg group. Theorem C is stated for
  `Sp(Q^2n)` and all `n >= 5`, as claimed. The local form is the right one to use here.
- `hyperlinear-non-weakly-sofic-group` and `mf-non-weakly-sofic-group` both ask for a group that is not weakly sofic. So the exclusion is right.

## Tests and search for a counterexample

- I ran steps 1--6 literally in exact arithmetic for `L = H(Z[1/2]) x| C_2`, with `C_2` acting by `(x,y,z) -> (-x,y,-z)` and `Z` the integers in the
  corner. This `Z` is normal and not central, with classes `{n,-n}`. Three choices of `E` (up to 6 elements, 30 in `E'`), `eps = 1/2` and `1/5`,
  primes 13, 23, 173. The largest defect was `eps`, the least length of `f(g)`, `g != 1`, was 1, and the least separation was 1. The length axioms
  held on random samples.
- By hand: `L` an infinite direct sum or a full product of finite groups `S_i`, `Z` the direct sum. All classes in `Z` are finite, and `L/Z` is a quotient
  of a product of finite groups, as it should be.
- No group that is not weakly sofic is known to me, so no known group could be a counterexample.

## Credit

The new credit paragraph is right. I checked each part against the source.

- **Glebsky--Rivera, Theorem 4.3.** For `F` free of finite rank, `F/N` is weakly sofic iff for all `g_1,...,g_k` in `N` the profinite closure of
  `[g_1]^F...[g_k]^F` lies in `N`. The node `glebsky-rivera-w-sofic-criterion` states this faithfully. In full: weak soficity is local, so let
  `L = F/M` be finitely generated and `N` the preimage of `Z`. The image of `[g_1]^F...[g_k]^F` in `L` is a product of finite classes, so it is a
  finite subset of `Z`. Finite sets are closed in a residually finite group, and preimages of closed sets are closed. So the closure stays in `N`.
  This is a second proof of the full claim, independent of the written one.
- **Glebsky 2023, Lemma 1.2.** Read in the published paper. Its item 3) is what is quoted, for arbitrary groups. Each coordinate map `L -> L/N_i` is
  onto, so a central element of `L` is central in the product `P`. So `Z` is normal in `P`, and `L/Z` embeds in `P/Z`.
- **"Not a new theorem."** This is the right description. My own search, with a text scan of three hits, also found no source that states the claim.

## Corrections

All four corrections from the first round are made, and made correctly.

1. "Definition 6" is now "Definition 4.1" of v2, with the equivalence stated.
2. "Unrefereed 2026 papers" is now one unrefereed preprint. Both examples come from arXiv:2612.02968.
3. The title now says that the conjugates are taken in the big group. Before, it could be read as classes inside the normal subgroup.
4. The full claim is now credited to Glebsky--Rivera, Theorem 4.3.

**Still wrong:** nothing. Three optional additions:

- Theorem 4.3 is for finitely generated free groups. The credit could say "by locality" before using it for all `L`.
- The length in step 3 is, up to rescaling and the cap at 1, the conjugacy-graph norm of Glebsky--Rivera, Section 5, example III. The proof could say so.
- More is true. Let `Z` be a solvable normal subgroup of a residually finite `L`, and `Y` its closure in the profinite topology. `Y` satisfies the same
  solvability law, so `Y/Z` is solvable, hence weakly sofic. `L/Y` is residually finite. So `L/Z` is weakly sofic by Glebsky 2023, Theorem 1.1.

**Weakest point.** Not the proof but its novelty, which the statement now describes correctly. Inside the proof, the step to watch is that `B` is
fixed before `N` is chosen. It is.

**Not checked.** I did not referee the nonsoficity proofs in arXiv:2612.02968. I did not open the journal version of Glebsky--Rivera.

## Sources opened

- L. Glebsky and L. M. Rivera, *Sofic groups and profinite topology on free groups*, arXiv:0709.0026, v1 and v2.
- L. Glebsky, *Extensions of a residually finite group by a weakly sofic group are weakly sofic*, Rev. Mat. Iberoam. 39 (2023), 1097--1104. The arXiv
  version 1910.08631v1 does not contain Lemma 1.2.
- P. Burton and K. Juschenko, arXiv:2612.02968v1.
- A. Thom, *Examples of hyperlinear groups without factorization property*, arXiv:0810.2180v1, Section 3.
