VERDICT: correct
REVIEWER: ga-hyperbolic-referee-5
PROVER: ga-hyperbolic

## What was checked and how

By reading and by redoing each step by hand. Nothing was computed. I read the statement, the proof, the three required claims (with the proof
of the stability one), the citation route behind the Olshanskii claim, the two claims or routes quoted in "Meaning" and in the front matter,
and `kazhdan-hyperbolic-hs-stability-kills-hyperlinearity`. I opened no other review.

**Preliminaries.** The locality statement is true with one uniform `delta`, also when the dimensions `d_n` are bounded or when an element goes
to a scalar different from 1: replace `pi` by a high tensor power of `pi + 1` (direct sum), whose trace has modulus `< 1` off the identity.
The other direction takes `F_n` exhausting the group and `eps = 1/n`. (F1) is formal. (F2) is right: a finite product suffices because `F` is
finite, and the approximating map is composed with the product homomorphism.

**(1) => (2).**
- `L = G_0 * T` is hyperbolic and non-elementary. Edge stabilizers are trivial, so a nontrivial finite `F` has exactly one fixed vertex, and
  whatever normalizes `F` fixes it. `T` fixes only its own vertex, so `F <= T`, and `F = 1`. This gives `E(T) = 1`. `E(L)` is a finite group
  normalized by `T`, so it is trivial too.
- `R = Rad(L)` is normal and nontrivial, by (F2) for `G_0` and (F1) for the inclusion. It is infinite since `E(L) = 1`. It is not virtually
  cyclic, since the stabilizer of a pair of limit points is virtually cyclic. `E(R)` is invariant under conjugation by `L`, so it lies in
  `E(L) = 1`.
- Olshanskii's hypotheses hold: `L` is non-elementary hyperbolic, `T` and `R` are non-elementary, all three `E`'s are 1, and both indices are 1.
- `Q = phi(R) <= Rad(Q)` gives (2). `Q` is infinite because it is non-elementary, and it has (T) as a quotient of `T`.
- `R` may be infinitely generated. The theorem as quoted puts no finiteness condition on the subgroups. If one is wanted, it costs nothing:
  finitely many infinite-order `x_i` in `R`, two of them independent, already have trivial intersection of the `E(x_i)`, and the subgroup they
  generate can replace `R`. I checked this substitute.

**(2) => (3).** An asymptotic representation gives a homomorphism into `U(M)` for each nonprincipal ultrafilter, with no condition on the
dimensions. The image is countable, so it is hyperlinear, so the homomorphism is trivial. If `||pi_n(g) - 1||_2` did not tend to 0, some
nonprincipal ultrafilter would contain the bad infinite set of indices. So convergence is along the full sequence, and the trivial
representations of the same dimension show strict stability.

**(3) => (4).** Immediate, with `D_n = d_n`, for both versions of flexibility.

**(4) => (1).** The required claim assumes only `D_n >= d_n`, so it covers both versions. Its proof is right: if `rho_n(g) = 1`, the compression
is the identity, against the separation; then Malcev applies to the finitely generated image.

**Last section.** Correct. A residually finite image of a group with no nontrivial finite quotient is trivial, so `rho_n = 1`, the compression is
the identity of `U(d_n)`, and every asymptotic representation tends to 1. This holds for both versions of flexibility, hence for strict
stability. The maps `s_n . f` are an asymptotic representation of `Q`, because any two given elements lie in `F_n` for large `n`. The
contradiction with `delta` is right. Property (T), hyperbolicity and "infinite" are not needed there.

**Consistency.** Becker--Lubotzky exclude strict stability for infinite *hyperlinear* Kazhdan groups. The group in (3) is not hyperlinear, so there
is no conflict.

**"Meaning" and front matter.** The arXiv page and the HTML text of arXiv:2610.24836 confirm a torsion-free nonsofic hyperbolic group. That text
does not mention hyperlinearity outside its bibliography. The contents list of the OpenAI repository has the non-residually-finite hyperbolic
group as family 252, dated 23 September 2026. I confirmed that these results are stated there; I did not referee them, and the theorem does not
use them. The route to Kazhdan groups without finite quotients is right. The hyperlinear version of the soficity claim does give (1) <=> (2)
here, by taking its host to be Kazhdan. The contrapositive is right.

## Weakest point

The one deep input is Olshanskii's simultaneous-surjection theorem. The repository read it in a restatement by Minasyan, not in the original
paper, and I did not read the original either. After that, the locality fact with a uniform `delta` is used twice and has no reference. It is
standard and true.

## Small issues, none affecting the verdict

1. "Only (4) asks for formally less" is loose. As existence statements (1) also asks for less than (2). Say "Of the two stability
   statements, only (4) asks for formally less".
2. Front matter: "only the equivalence with Hilbert--Schmidt stability, (3) and (4), is new" should say new relative to that claim. No
   literature survey is recorded.
3. (F2): locality is stated for countable groups, but the target hyperlinear groups may be uncountable. Replace them by the images of `K`.
4. "Since `L >= T` normalizes `E(L)`" is terse. The reason is that `E(L)` is a finite subgroup normalized by `T`, so it lies in `E(T)`.
5. A sentence could say that `R` need not be finitely generated and that the theorem allows this.
6. A reference for locality and amplification would help.
7. The last section could say that "flexibly stable" there covers strict stability and both flexible versions.
8. The OpenAI link goes to the top of a large repository. Naming family 252 would make it checkable.
