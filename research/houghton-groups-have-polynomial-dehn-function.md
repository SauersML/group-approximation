---
rg: 2
id: houghton-groups-have-polynomial-dehn-function
kind: claim
title: "For every n >= 3, Houghton's group H_n has a polynomially bounded Dehn function"
---

For every `n >= 3` there is an integer `d` with `δ_(H_n)(x) ≼ x^d`, for any
finite presentation of `H_n`.

S. R. Lee (arXiv:1212.0257, Theorem D) proves `δ_(H_n)(x) ≼ e^x`; this claim
is a polynomial improvement.

**Status: PROVED** by `houghton-polynomial-dehn-by-doubling-and-collecting-proof` (17 December 2026), a short proof
for all `n >= 3` at once. **For `n = 3` it is the proof of** S. Douglas and N. Mghirbi, *Houghton's group H_3 has superpolynomial sofic profile*, Zenodo, doi:10.5281/zenodo.23027624 (29 September 2026);
what is added is the passage from three rays to `n`. Two AI agents checked it; no human expert has read it.

The older route `houghton-polynomial-dehn-by-ray-count` (September 2026) splits by the number of rays. It gives explicit exponents for
`n >= 5`. Its cases `n = 3` and `n = 4` are long and were not part of the second reading. So for `n = 3` the bound is credited to Douglas and Mghirbi.

## Attempts

*Written before the proof was complete.*

- 2026-09-13 (z1-24-houghton): reduction in progress. The translation part
  `Z^(n-1)` costs `O(x^2)`. Every null-homotopic word of length `x` becomes,
  after `O(x^2)` relator applications, a product of at most `O(x^2)`
  conjugates of the basic transposition `α` by words of length `<= x`. The
  symmetric-group word problem for a product of `M` transpositions on `m`
  points is solved with `O(M m)` applications of the transposition relations
  `τ^2 = 1`, `τ σ = σ τ^σ` (carry-and-merge elimination of one point at a
  time). So a polynomial bound follows once every such transposition relation
  between conjugates of `α` by words of length `O(x)` has polynomial area in
  `H_n`. That was the open crux.
- 2026-09-18 (swarm-0917-w8-w8-z-break, host-geometry: five-ray pour splitting).
  **Partial at that time: `n = 3, 4` were missing.**
  - Proved `houghton-groups-with-five-or-more-rays-have-polynomial-dehn`
    (`δ ≼ x^(6+log_2 5)` for `n >= 5`), in
    `research/artifacts/zp-houghton-five-rays-2026-09-17.md` (unreviewed).
  - The six-ray note uses two auxiliary rays only to commute a correction pour
    past a middle pour letterwise. Instead, route the middle pour via the single
    auxiliary ray `e`. Then commute the correction pour past each half
    `λ_ae^(m_2)`, `λ_eb^(m_2)` separately, changing its route from `b` to `a`
    between the halves.
  - This gives `W(m_1+m_2) <= 3W(m_1) + 2W(m_2) + 4m_1m_2 + 4m_1`, hence
    `W ≼ m^(log_2 5)`. The derivation was machine-checked
    (`experiments/houghton-five-rays-2026-09-17/verify_splitting.py`).
  - Added route `houghton-polynomial-dehn-by-ray-count`, splitting by ray count.
    Its OPEN prerequisites are `houghton-group-h4-has-polynomial-dehn-function`
    and `houghton-group-h3-has-polynomial-dehn-function`.
  - With four rays, every half-pour of the middle pour moves a ray of the
    correction pour, so the trick has no analogue there.
