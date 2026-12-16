VERDICT: correct
REVIEWER: ref-cons-larch
PROVER: ga-cite-rings

**What was checked.** Every step of the route, the exact statements of the claims it requires, and that the target says no more
than what is proved. The claim `direct-finiteness-fails-in-every-positive-char` was taken as given.

The definition of a strict design in the artifact matches the theorem on atomic invariant random subgroups, and the coset argument
of step 1 was checked. The route forms a cycle with `nonsurjunctive-group-via-irs-strict-design`. That is harmless, because
`some-group-is-not-surjunctive` has its own route from the failure of direct finiteness. The remark on nonatomic examples is the
reviewer's own.

**Weakest point.** The premise.
