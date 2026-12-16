# How much energy does a mistake cost?

New branch. Written 2026-12-16. *Proved here* means a written proof in this repository, checked by AI agents, by no human expert. *Known* means a cited theorem.

![Lifted energy per dimension against the mean squared defect on logarithmic scales: at most x for finite groups, the square root of x for Z^2, and 1/log(1/x)^2 for BS(1,2)](energy-curves.svg)

## The picture

Put a charged particle on the lattice `Z^2`. Without a magnetic field its lowest energy is zero. Turn on a weak field: the lowest energy goes up, in proportion to the field. This is the lowest Landau level. One cannot remove it by choosing another gauge.

Now take two unitary matrices that almost commute, `u v = q v u` with `q` close to 1. They are almost a representation of `Z^2`, and the small phase `q` is a magnetic field. If there were commuting matrices nearby, the particle would have states of almost no energy. The Landau level says that there are none near enough.

The same works for every group. An almost representation twists the Laplacian of the group, as a field twists the Laplacian of the lattice. A true representation leaves the lowest energies at zero. A mistake lifts them. **How much energy does a mistake of a given size cost?** If the cost is always at most like the square of the mistake, almost representations can be repaired. If a mistake can cost more, some cannot.

## The definition

Let `Gamma = <S | R>` and let `phi` send the generators to unitary `k x k` matrices. The twisted Laplacian is

    Delta_phi = sum_(s in S) |1 - conj(phi(s)) (x) s|^2      in M_k (x) C*(Gamma).

The **energy** `E(phi)` is the largest trace of a Hermitian `k x k` matrix `Y` with `Y (x) 1 <= Delta_phi`. It is also the least squared error, summed over the generators, when an isometry carries `phi` into a true representation, possibly a larger one: the smallest `sum_s ||Psi(s) W - W phi(s)||^2`. (This is not the distance to a compression of a true representation, which can be much smaller.)
Let `D(phi)` be the sum of `||phi(r) - 1||^2` over the relators, with `||x||^2 = tr x^* x`. The **energy function** `e(x)` is the largest energy per dimension when `D(phi)/k <= x`.

## First theorems (proved here)

1. **An exact criterion** ([page](../../research/frobenius-stability-is-a-ground-state-trace-bound.md)). A finitely presented group is Frobenius stable, that is, every almost representation is near a true one in the norm `(tr x^* x)^(1/2)`, exactly when `E(phi) <= C D(phi)` for all `phi` with small `D(phi)`.
2. **Energy functions** ([page](../../research/energy-functions-of-z2-and-bs12.md)). For small `x`, up to constant factors,

   | group | `e(x)` | what lifts the energy |
   |---|---|---|
   | free groups, without relators | `0` | nothing |
   | finite groups | at most `x` | |
   | `Z^2` | `x^(1/2)` | the lowest Landau level |
   | surface groups of genus `g >= 2` | `x^(1/2)`, with the constant `tan(pi/(4g))` ([page](../../research/surface-groups-have-square-root-energy-function.md)) | area enclosed by a closed walk of `4g` steps |
   | `BS(1,2) = <a, t : t a t^(-1) = a^2>` | `1/log(1/x)^2` | a wave that has to be at two scales at once |

3. **Slow repair.** So in the normalized norm small mistakes in `BS(1,2)` cannot be repaired at any polynomial rate: a defect `d` can need a change of order `1/log(1/d)` (same page). Abelian groups have a polynomial rate for permutations, by Becker and Mosheiff.
4. **Witnesses one can write down** ([page](../../research/bs12-explicit-matrix-below-the-twisted-laplacian.md)). For `BS(1,2)` an explicit sequence of matrices `Y` breaks the criterion. The second cohomology of this group is zero in every finite-dimensional unitary representation, so none of these cohomology groups sees the obstruction. The twisted Laplacian does.
5. **Finite-dimensional cohomology is not enough for finitely generated groups** ([page](../../research/fd-cohomology-does-not-decide-frobenius-stability.md)). A finitely generated group can have the same finite-dimensional unitary representations and cohomology as the trivial group and still not be stable. The example is not finitely presented.
6. **Surface groups: the more handles, the cheaper the mistake** ([page](../../research/surface-groups-have-square-root-energy-function.md)). For the surface group of genus `g` the energy function is `tan(pi/(4g)) x^(1/2)`, up to an error of order `x^(3/4)`. For the torus the constant is 1, in genus two about 0.41, and for many handles about `pi/(4g)`.

   ![Three polygons with the same sum of squares of the sides: a square of area 1 for the torus, a regular octagon of area 2.41 for genus 2, a regular 12-gon of area 3.73 for genus 3](surface-polygons.svg)

   Suppose that the relation holds up to a small phase. Then the relation is a closed walk of `4g` steps. Up to sign, the phase is twice the area that the walk encloses, and the energy per dimension is half the sum of the squares of the steps, both up to smaller errors. No walk does better than the regular `4g`-gon, and for the same sum of squares it encloses more than a square. Other mistakes of the same size cost no more, to first order. For `g >= 2` one might expect the hyperbolic plane here, but in a weak field it has no Landau levels, and its energies stay above a positive bound. The representations used here, which are cheapest to first order, come from motions of a flat plane.

## Open problems

1. **Which functions occur?** `e` is concave, and it does not depend on the presentation, up to constants and a linear term. Is there a group with `e` strictly between `x` and `x^(1/2)`, for example `x^(3/4)`? For the Dehn function there is such a gap, between linear and quadratic. We are not continuing this problem.
2. **Is linear the same as stable?** If `e(x) <= C x`, the group is Frobenius stable. Is the converse true? A yes would be strong: it would imply that the stable groups constructed by De Chiffre, Glebsky, Lubotzky and Thom, which are not residually finite, are not hyperlinear (our sketch, not refereed).
3. **Other relations, other polygons.** For a surface group the constant is the answer to a question about polygons: how much area can a closed walk of `4g` steps enclose, if the sum of the squares of the steps is given? Is there such a question for other groups with one relation, for example when the relation is a product of commutators in which letters occur several times? A square root is not the rule: `BS(1,2)` has one relation, and its energy function has another order.
4. **`SL_3(Z)`.** Is it Frobenius stable ([open claim](../../research/sl3z-is-frobenius-stable.md))? Compute lower energies in the representations of `SL_3(Z/m)`.
5. **Two sizes of mistake at once.** Suppose that all second cohomology with unitary coefficients vanishes, and that `phi(r)` tends to 1 in the operator norm for each relator. Does the energy per dimension tend to zero? This is a weak form of a conjecture of Bachner, Dogon and Lubotzky (Conjecture 1.8 in [arXiv:2508.17392](https://arxiv.org/abs/2508.17392)), who ask for true representations of the same size. We are not continuing this problem.

## Who could use it

- **Physics.** For clock and shift matrices the twisted Laplacian of `Z^2` is the Hofstadter model. Other groups give models of a particle in a field on other lattices, and `E` is a total energy that cannot be gauged away.
- **Numerical linear algebra.** Given matrices that almost satisfy some equations, are there exact solutions nearby? `Y` is a certificate that there are none with squared distance below its trace, and finding it is a semidefinite problem once the representations of the group are under control.
- **Quantum information.** Tests of quantum devices ask how close a strategy that almost wins is to an ideal one. When the test comes from a group, `e` is a bound of this kind, with larger ideal strategies allowed.

## What was known

That `Z^2` is not stable: Voiculescu, and in this norm De Chiffre, Glebsky, Lubotzky and Thom ([arXiv:1711.10238](https://arxiv.org/abs/1711.10238)), who also proved that vanishing second cohomology in all unitary representations gives stability of finitely presented groups. Going to a larger space and averaging over amenable groups are standard tools. Rates of stability: Becker and Mosheiff ([arXiv:1811.00578](https://arxiv.org/abs/1811.00578)) for permutations; Dogon, Levit and Vigdorovich ([arXiv:2407.11608](https://arxiv.org/abs/2407.11608)) and Dogon and Vidick ([arXiv:2607.20135](https://arxiv.org/abs/2607.20135)) in the normalized norm. The best dilation of almost commuting pairs of this kind: Gerhold and Shalit ([arXiv:1902.10362](https://arxiv.org/abs/1902.10362)). The Laplacian of a group and its spectral gap are classical; we have not found it twisted by an almost representation for this purpose, in web searches on 2026-12-16.

## Attempts

- *Repair in two norms (problem 5), not continued, not refereed.* One can correct `phi` by a cochain that is small in the norm `(tr x^* x)^(1/2)`. Its operator norm is not controlled, so the next defect is not either. Cutting off the part with large operator norm costs few dimensions, but it makes a new defect at the cut, of the same total size. To revive it: a cut that is almost invariant under the group.
- *Finitely presented groups and finite-dimensional cohomology.* See the Attempts on [this page](../../research/frobenius-stability-forces-degree-two-gap.md).
