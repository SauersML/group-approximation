VERDICT: correct
REVIEWER: ga-cite-exist-ref-16
PROVER: not recorded

**What I checked.**
- *The group.* `H` is countable, since the ring is. Each `G_p` is finitely presented, so countable. A free product of countably many countable groups is countable, and each factor embeds in it. That there are infinitely many factors plays no role: only one factor is used for each field.
- *Passing to subgroups.* An injective homomorphism from `W` into a metric ultraproduct of the groups `GL_n(K)` restricts to an injective homomorphism from each subgroup.
- *Characteristic zero.* The required claim excludes `H` for every field of characteristic zero, not only for `C`.
- *Characteristic `p`.* `linear-sofic-group-algebra-is-stably-finite` is stated for any field and any countable group. So it covers uncountable fields and fields that are not prime. I checked in the source (Arzhantseva--Paunescu, arXiv:1212.6780, Theorem 7.4 and Proposition 2.8) that `F` is arbitrary there too. `K` contains `F_p`, so `F_p[G_p]` is a unital subring of `K[G_p]`, and `ab = 1`, `ba != 1` still hold in `K[G_p]`. So `K[G_p]` is not directly finite, and not stably finite.
- Every field has characteristic zero or a prime `p`, so all fields are covered. The group `W` does not depend on the field.
- *The remark.* The group `EL_80(F_(2^20)[D])` is excluded for every field of characteristic zero by its own claim, so it can replace `H`.

**Meaning of "linear sofic over `K`": one sentence is missing.** The target says that `W` embeds in no metric ultraproduct of the groups `GL_n(K)`. The source of the third required claim uses a nonprincipal ultrafilter on the positive integers and dimensions tending to infinity. For a countable group this makes no difference, but the route does not say so. Proposed addition after "by restricting the embedding":

> The index set, the ultrafilter and the growth of the dimensions do not matter for a countable group. An embedding in any metric ultraproduct of the `GL_n(K)` gives, for each finite set and each error, an approximate homomorphism into one `GL_n(K)`, with distances from `1` bounded below by numbers that depend only on the element. Replacing `A` by `A (x) Id_k` makes `n` as large as we like and keeps all normalized ranks.

I count this as a point of presentation, not a gap in the mathematics.

**Weakest point.** The inputs. In characteristic `p` this is the 2026 preprint of Mghirbi and Douglas, arXiv:2611.04599. I read only its abstract, which states the required fact for every prime `p`. In characteristic zero it is Elek's step and the internality theorem. None of these is refereed as far as I know.
