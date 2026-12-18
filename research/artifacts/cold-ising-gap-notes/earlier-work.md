# Was somebody there before us? Earlier work for "the cold Ising gap in dimension 3 is at least a power of the logarithm"

18 December 2026. A search by an AI agent, another one than the author, for the claim page `cold-ising-gap-in-dimension-3-is-at-least-a-power-of-log`. "New" always means: new as far as this search saw. The proof was not checked here. "The page" is an earlier version of the claim page; what was asked for is in the version here.

## In short

- **The question is quoted correctly, word for word.** It is question 1 of two at the end of Section 3.2 in Caputo, Martinelli, Simenhaus, Toninelli [1].
- **We found nobody who improved c/L in dimension 3**, neither at temperature zero nor with β growing like log L, among the 53 papers that cite [1] and in the searches below.
- **We found nobody who treats the same operator under another name with this result.** The relatives (melting crystal, lozenge tilings, XXZ) have another ground state or lack the loss of energy.
- **The page should say more about what was expected.** Order 1, not a power of the logarithm, is what the droplet models predict for d = 3: a theorem on a toy model in [2], and a finite gap in [3]. So the theorem comes close to the expected order, but it isn't the expected order.

## Statement by statement

| Statement | Verdict | Where |
|---|---|---|
| Gap ≥ c (log L)^(-C) for β ≥ C log L, d = 3 | **New as far as seen** | Before: c/L, [1], Section 9.1. The better order is asked there |
| Gap ≤ 1 | Trivial | One single spin as test function |
| D_0(g) ≥ c (log L)^(-19) Σ g², temperature zero | **New as far as seen** | The same operator is U_∞ in [1], Section 9.1, with the bound c/L |
| Section 0: from β to temperature zero, blocks of equal energy, killed process | **Known** | [1], Section 9.1 (the pages say so) |
| Section 1: ideals stay ideals and never lose energy | **Known** in substance | [1], Section 4.1, "dynamics of discrete monotone sets" |
| Lemma 1: touching planes from all directions cover a fixed area | **Known idea** from another field, new use as far as seen | The Alexandrov–Bakelman–Pucci method, see below |
| Lemma 2: a hexagon's limit shape as local barrier | **Known tool**, this use with two touching planes not found | Laslier, Toninelli [4]; later Aggarwal, Toninelli [5] |
| Lemmas 3 to 5 and the sum over all scales | **New as far as seen** | |

## 1. The question in [1]

Section 3.2, after Theorem 3 and its remark: "The proof that gap ≥ c/L for β ≥ C log L extends easily to the three-dimensional model (cf. Section 9.1) but, as we discuss in a moment, there is no reason to believe that this is the correct behavior of the spectral gap in d = 3." Then, as the first of "two interesting questions which are left open":

> What is the order of magnitude of the spectral gap in dimension d = 3? One expects it to be much larger than in dimension d = 2, possibly of order (log L)^{-c} for some c > 0, or even of order 1 [BM, Sec. 7], [FH].

The page leaves out only the two references, and it names them in the next sentence. Read in the arXiv version, not in the journal (Comm. Pure Appl. Math. 64 (2011), 778–831).

## 2. After 2010

- **Dimension 3 at temperature zero or β ≥ C log L:** nothing on the gap. Lacoin, arXiv:1102.3466, has the time until all minus spins are gone for d ≥ 4. Lacoin's arXiv:1210.2597 discusses d = 3 and says that a shape theorem is far away. Lacoin, Simenhaus and Toninelli (arXiv:1112.3160, 1306.4507) treat dimension 2. In none of them does a gap for d = 3 appear.
- **Fixed β, dimension 3:** the general bound is still of the type exp(−L^{1+o(1)}) for large β (Sugimine 2002), as quoted in Lubetzky, Martinelli, Sly, Toninelli, arXiv:1012.1271. Gheissari and Sinclair, arXiv:2106.11296, start from a random or plus state, which is another question.
- **Dimension 2, fixed β:** polynomial mixing since November 2026, Ganguly and Gheissari, arXiv:2611.31180. It cites [1]; we saw nothing on the gap in dimension 3 in it.
- **What was expected:**
  - Bodineau and Martinelli [2], Section 7, model the volume of a droplet by a birth and death process and *prove* for this model: the inverse gap has the order N for d = 2 and is **bounded for every d ≥ 3**. For the Ising model itself they say that their test function gives nothing for d > 2.
  - Tang, Nakanishi and Langer [3], for spherical droplets that don't interact: the rates of relaxation are "continuous from zero" for d = 2, **"continuous with a finite gap for d = 3"**, discrete for d ≥ 4. (Abstract only.) They say this agrees with Huse and Fisher.
  - Martinelli and Toninelli, arXiv:0905.3040, are more careful: a bounded inverse gap is "believed to occur also in Z^d in large enough (≥ 4?) dimension".

## 3. The same operator under other names

- **Quantum melting crystal** (Dijkgraaf, Orlando, Reffert, arXiv:0803.1927). For q < 1 they conjecture for plane partitions, from numerical work, the gap J(q^{1/2} + q^{-1/2} − 2), the same as in dimensions 1 and 2. **At q = 1 this is 0.** It is the gap above the ground state of "add a box, remove a box", without killing. Our operator charges for every flip that lowers the energy, and has no ground state of energy zero except the empty droplet. No contradiction and no overlap. Araujo, arXiv:2009.06812, still calls the conjecture open.
- **Biased plane partitions** (Caputo, Martinelli, Toninelli, arXiv:0903.5079): a gap that doesn't depend on the size, for every fixed bias. At bias zero it says nothing.
- **Lozenge tilings with fixed boundary** (dimers at the Rokhsar–Kivelson point): there the inverse gap is expected to have the order N² ([5], introduction), since nothing is ever lost. The best known mixing times are N^{2+o(1)}: arXiv:1101.4190, 2207.01444, and since May 2026 the whole hexagon [5].
- **XXZ ferromagnet with a (111) interface in dimension 3:** the gap has the order L^{-2} (Bolina, Contucci, Nachtergaele, Starr, arXiv:math-ph/9908018; Caputo, Martinelli, arXiv:cond-mat/0106523; both from abstracts). Particles are conserved there; another operator.
- **Quantum Ising model in a weak transverse field:** the flips are the neutral ones, but the charge is missing. We found only dimension 2 (arXiv:2203.09495, 2209.08992) and a general statement on fragmentation (arXiv:2111.05586). Nothing on dimension 3.
- **Mean curvature motion of the 3d Ising model:** open as a limit theorem, as far as we saw.

## 4. The touching planes

"Every bounded set is touched by planes from all directions, and the directions cover a fixed area" is the first step of the Alexandrov–Bakelman–Pucci estimate. Cabré's proof of the isoperimetric inequality rests on it (survey: arXiv:1507.04563), and Hamamuki carried it over to lattices (Discrete Comput. Geom. 2014, doi 10.1007/s00454-014-9617-2). One search for this method together with particle systems or spectral gaps found nothing. A reader from analysis will recognise it at once, so it is better to name it.

## Who must be cited, and with which sentence

Must (the pages have [1] already):

1. **[2] and [3]:** "Order 1 is what droplet models predict in dimension 3: for the birth and death process of Bodineau and Martinelli the inverse gap is bounded for every d ≥ 3, and Tang, Nakanishi and Langer find a finite gap for independent spherical droplets. We don't reach this order."
2. **[1], Section 9.1, for the operator:** "The quadratic form D_0 is the operator U_∞ of [1], for which they prove the bound c/L."
3. **[4]:** "That the limit shape of a hexagon can be fitted to a given slope and curvature, and used as a local barrier, is due to Laslier and Toninelli."

Should:

4. **The touching planes:** "That the touching planes of a bounded set cover all directions is the starting point of the Alexandrov–Bakelman–Pucci method; here it is used on all scales at once."
5. **[5]:** "For lozenge tilings of a hexagon the mixing time N^{2+o(1)} is due to Aggarwal and Toninelli."
6. **The melting crystal, more exactly:** "They conjecture the gap J(q^{1/2} + q^{-1/2} − 2), which vanishes at q = 1."

## What was searched, and what stayed closed

- Papers that cite [1] (53 entries), arXiv:1101.4190 (39), [2] (26), arXiv:1102.3466 (7), arXiv:0903.5079 (5), arXiv:0803.1927 (29), arXiv:0905.3040 (33), from Semantic Scholar, by title. In about fifteen of them the text was searched for gaps and for dimension 3.
- arXiv by subject (twelve queries), Hexagon (six words), about fifteen web searches.
- Read at the source: [1] (Sections 3 and 9.1), [2] (main results, Section 7), arXiv:0803.1927 (the conjecture), [5] (introduction).
- **Not opened:** Huse and Fisher 1987, Ogielski 1987, Tang and others 1989 (abstract only), Sugimine 2002, the journal version of [1], the Oberwolfach reports 29/2011 and 52/2013, theses. OpenAlex and MathSciNet were not asked.
- Titles don't show a remark inside a paper. The likeliest place for something overlooked is a talk or a thesis from the group around [1].

## Sources

1. P. Caputo, F. Martinelli, F. Simenhaus, F. Toninelli, "Zero" temperature stochastic 3D Ising model and dimer covering fluctuations, Comm. Pure Appl. Math. 64 (2011), 778–831, arXiv:1007.3599.
2. T. Bodineau, F. Martinelli, Some new results on the kinetic Ising model in a pure phase, J. Stat. Phys. 109 (2002), 207–235, arXiv:math-ph/0202013.
3. C. Tang, H. Nakanishi, J. S. Langer, Droplet model for autocorrelation functions in an Ising ferromagnet, Phys. Rev. A 40 (1989), 995–1003, doi 10.1103/PhysRevA.40.995.
4. B. Laslier, F. Toninelli, Lozenge tilings, Glauber dynamics and macroscopic shape, arXiv:1310.5844.
5. A. Aggarwal, F. Toninelli, Mixing times for Glauber dynamics of lozenge tilings of the hexagon, arXiv:2605.26664 (26 May 2026).
