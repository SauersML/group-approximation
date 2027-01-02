# Design

Compared theorems: fixed and random starts of linear growth, and the rules
`L + V` (equilibrium and corner). Exclusion in equilibrium is only a step.

## First: the steps the audit depends on (owner priority)

1. Massey's criterion, `Order/Massey.lean` (`massey_keepsOrder`).
2. Rings on a window, connecting words, `Order/Rings.lean`.
3. [FR] Lemma 3: a small perturbation keeps order. The strong move is
   `B = M^N - 1`, `M` the average of no move, up ring and down ring over the
   sites of the window: finitely many words, symmetric, positive in a class.
4. [FR] Lemmas 1, 2 and the error-free inequality (2.1); the squeeze (4.1).
5. The analytic step (Vitali, contraction on a strip): port of
   `GroupApproximation/Growth/Analytic` from main.
6. [RM] Lemma 4 is already proved in Lean on main (`Growth/Compare`,
   `Growth/Words`); port with the rest of `Growth/`.

Neither lemma repeats the gap of Quastel and Sarkar (audit of 1 January 2027).

## Rest

Then: port of `Growth/` and `GrowthGivenExclusion/` (from one exclusion
process to all rules, proved on main given the limit of TASEP), the
generalisation to `L + M B`, exclusion as `L + V` (`Growth/Loops`), the
process of the Challenge (Harris), from test functions to laws, Donsker
(track D), and TASEP to the KPZ fixed point (track T, Matetski-Quastel-Remenik,
arXiv:1701.00018).
