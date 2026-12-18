# Numbers for the gap of the cold Ising model in dimension 3

*18 December 2026. By one AI agent. No person has read it. The same agent also read the proof by hand (last section), so this isn't independent of that reading.*

**In short.** Inside the ellipse, 10 % away from its edge, the bound for the Hahn functions holds up to M = 7680 without growth that the test can see. The second half of Lemma 2 holds in balance in every case tried, up to rho = 64. Nothing else computed here speaks against the theorem, and nothing here proves it.

**What no test here reaches.** The page needs K_1 large and then l so large that theta is small. No list or determinant reaches those sizes with the page's constants. The tests show how the errors depend on theta and rho, not the constants.

*Exact* = from a complete list of states or from determinants, up to rounding. *Simulated* = with a statistical error.

## 1. The bound for the Hahn functions, and the means

**Computed (exact).** Hexagons with sides a, b, c, M = a+b+c, eleven shapes, on many lines each. Bulk = the inscribed ellipse shrunk by a fixed share about its centre. F = M^(1/2) times the largest |phi_n|, |phi_(n-1)|; H = largest |x-y| |K(x,y)|; E = M times the largest error of the density K(x,x).

First run, M = 60, 120, 240, 480:

| | shrunk by 30 % | shrunk by 10 % |
|---|---|---|
| F | 2.33, 2.35, 2.35, 2.34 | 3.14, 3.20, 3.03, 3.00 |
| H | 0.69, 0.73, 0.72, 0.74 | 1.20, 1.28, 1.34, 1.34 |
| E | 1.82, 1.95, 1.87, 1.93 | 3.99, 5.51, 5.35, 4.92 |

- *Marked by the rule set before that run:* H and E at 10 % count as growing (slope over the four sizes above the limit). Last line of the output: "NOT AS WANTED: H grows, room 0.1, slope 0.056; E grows, room 0.1, slope 0.087".
- *Second run, with a new rule written down before any number beyond M = 480 existed:* only M >= 240 counts; the last doubling may add 3 % to F and H and 5 % to E; from M = 240 on, F may grow by 10 % in all, H by 8 %, E by 12 %. The reason for leaving out M = 60 and 120 (the strip along the ellipse is one to three places wide there) was seen only after the first run. Result: within the rule at 10, 20 and 30 %.

| shrunk by 10 % | M = 240, 480, 960, 1920 | 3840, 7680 | last doubling | since 240 |
|---|---|---|---|---|
| F | 3.03, 3.01, 2.99, 2.98 | 2.99, 2.99 | -0.2 % | -1.5 % |
| H | 1.34, 1.34, 1.35, 1.37 | | +1.3 % | +2.5 % |
| E | 5.04, 4.84, 5.11, 5.01 | | -1.9 % | -0.7 % |

  At 20 and 30 % no value rises by more than 1.9 % in the last doubling or 4.1 % since M = 240; both are values of H, which still rises a little. The lines through the hexagons are at the same relative places for every M. Last line of the output: "ALL AS WANTED". A run of the first program up to the same sizes, on slightly different lines, also stays within the new rule; there H at 10 % rises by 5.5 % since M = 240.
- H can't keep growing while F is bounded: by the formula of Christoffel and Darboux H <= 2 (kappa_n/M) F^2, and kappa_n/M is about 0.204 at all sizes. This remark is by the author of the proof. It says nothing about E.
- *Variance:* the largest variance of the number of lozenges in an interval of length up to 2M^(1/2) grows by 0.036 per doubling of M. A free field gives (log 2)/(2 pi^2) = 0.035.
- *Checks:* weight, kernel and kappa_n agree with complete lists of tilings on 42 lines in 12 small hexagons, up to 6e-16. In whole numbers, for all sides up to 7: the formula for the ellipse on the proof page is of degree two and touches all six sides.
- *Planted errors, all caught:* a wrong weight; exponent 0.6 instead of 0.5; a density off by M^(-0.8); a shift forgotten; all places instead of the bulk; the points included where the ellipse touches the hexagon. There F grows with a power of about 0.27. So the bulk has to keep a distance from the ellipse, as the page demands.

**What it can't show.** Powers below about M^0.04 in F and H and below about M^0.07 in E can't be seen, nor a factor like log log M. Eleven shapes were tried; whether the constants are uniform in the shape beyond these stays open here.

## 2. The second half of Lemma 2, in balance

**Computed (exact).** Random surfaces over a disk of radius rho with a given boundary, by determinants: mean heights and the full law of the height at the centre. Boundary = the saddle of the proof page, with a and b from the surface tension; then boundary = the wedge, the lower of two planes that meet over a line through the centre. Drop = how far the mean surface at the centre lies below the planes.

- *First run:* stopped by a mistake in the program (a row with a single place). Before that, nine small disks agreed with complete lists up to 7e-16. The output has no last line of its own, it ends with "ValueError: zero-size array to reduction operation minimum which has no identity".
- *Second run:* no result. At rho = 32 about twenty cases gave chances outside [0,1], so digits were lost. Last line: "NOT AS WANTED: chance outside [0,1]: ...".
- *Third run, with more digits and a rule for growth written down before the program existed.* Cases: D = theta rho = 2, 4, 8; four directions of the plane, three angles, up to 17 rows at the same relative places for each rho. Worst case over directions and angles:

| | D | rho = 16 | rho = 32 | rho = 64 | allowed: value; rise per doubling; rise from 16 to 64 |
|---|---|---|---|---|---|
| boundary = saddle: largest distance of the mean surface from the saddle, over half the radius | 2 / 4 / 8 | 0.075 / 0.095 / 0.197 | 0.081 / 0.081 / 0.119 | 0.062 / 0.067 / 0.065 | 0.30; 0.05; 0.08 |
| the same over the whole disk (rounding the boundary alone gives up to 1/2) | 2 / 4 / 8 | 0.496 / 0.499 / 0.500 | 0.500 / 0.500 / 0.499 | 0.500 / 0.499 / 0.500 | 0.65; 0.10; 0.15 |
| boundary = wedge: mean surface above the saddle, at most | 2 / 4 / 8 | 0.406 / 0.371 / 0.564 | 0.394 / 0.362 / 0.280 | 0.412 / 0.364 / 0.245 | 0.75; 0.10; 0.15 |
| boundary = wedge: (b/2) D q_3 minus the drop at the centre | 2 / 4 / 8 | -0.046 / -0.174 / -0.259 | -0.056 / -0.135 / -0.281 | -0.046 / -0.133 / -0.277 | 0.10; 0.05; 0.08 |

  *One number rises at both steps by more than 0.001:* the last row at D = 4, from -0.174 over -0.135 to -0.133. That is 0.039 in one doubling (0.05 allowed) and 0.041 in all (0.08 allowed). It stays below zero.

  Heights are counted in steps along (1,1,1), and 1/2 is added for rounding down. The drop is larger than (b/2) D q_3 in every case, without the constant that Lemma 2 allows. The chance that the surface at the centre still reaches the planes falls with D: at rho = 64 it is at most 0.52, 0.44, 0.30 for D = 2, 4, 8. Last line of the output: "ALL AS WANTED".
- *Digits:* in 20 regions the numbers were computed again with 69 and 120 digits and with other weights that must give the same chances. Largest difference 2e-15. At rho = 32 this was done for five regions, three rows each; at rho = 64 only for every eighth chance on the middle row of two regions. All 132 cases passed the stops: no chance outside [0,1], and every row reaches its given height at the far end up to 1e-13. Fifteen small disks agree with complete lists up to 4e-14.
- *Planted errors, all caught:* a and b exchanged (then the mean at the centre is off by about |a-b| D q_3, as the formula says); theta so large that no surface lies below the saddle; the old way of calculating, which loses digits.

**What it can't show.** Growth slower than about 0.07 log rho, or growth that starts beyond rho = 64. The time a block needs, except on disks of radius up to 2.6; beyond that the proof relies on published theorems.

## 3. The price of a corner (exact)

Smallest value of the form for plane partitions in a cube of side R, steps out of the cube included. Exponent = local power of 1/R between neighbouring sides.

| | values | exponents |
|---|---|---|
| space, R = 1 to 5 | 0.6972, 0.5614, 0.4962, 0.4583, 0.4338 | 0.31, 0.30, 0.28, 0.25 |
| plane, R = 1 to 10 | 0.5858, 0.3982, 0.3013, 0.2422, 0.2025, 0.1740, 0.1525, 0.1357, 0.1223, 0.1113 | 0.56 rising to 0.90 |

In the plane the price is known to be of order 1/R, so there the exponent has to go to 1. In space it falls. **What it can't show:** whether the price in space goes to a constant or falls like a power of the logarithm.

*Simulated:* plane, R = 24: 0.049, exponent 0.94. In space a first simulation showed the price rising with the cube from R = 6 on. That is impossible, since the smallest value can only fall when the cube grows; those values aren't used. A second simulation, led by a trial function, was run with three trial functions; the result must not depend on them. It agrees with the exact values for R = 1 to 5. R = 6: 0.416 to 0.417 for all three, exponent about 0.22. R = 8 and 10: 0.396 to 0.400 and 0.383 to 0.392, so there the trial function still matters, and these are rough values only.

## 4. Closed droplets

- *All sets of sites in a box (exact):* the smallest price is 1 in every box listed, in the plane up to 5 x 5 and in space up to 2 x 3 x 4 and 2 x 2 x 6. It belongs to a single site. So these lists decide nothing about large droplets.
- *Only states that neutral flips join to the full box:*

| | exact | simulated |
|---|---|---|
| plane | side 2, 3, 4, 5: 1.551, 1.426, 1.205, 1.041 | side 5, 6, 8, 12, 16: 1.042, 0.919, 0.743, 0.547, 0.431 |
| space | side 2, 3: 3.561, 4.001; 2 x 3 x 3: 4.195; 2 x 3 x 4: 4.263; 2 x 2 x 6: 4.120 | side 4, 5, 6: 3.80 to 3.81, 3.64 to 3.66, 3.52 to 3.58 |

  The simulated values in space are from the second simulation; the range is over the three trial functions. Wherever an exact value is known, too few copies gave too high a value, not too low, so I trust the lower end more. At sides 2 and 3 it agrees with the exact values. The first simulation gave 3.85 and 3.84 at sides 4 and 5, which is too high. The simulated values in the plane are from the first simulation; up to side 5 it is within 0.3 % of the exact ones, and beyond that they weren't checked by a second method.

In the plane the price falls from side 3 on, with an exponent that rises to about 0.8 at side 16. In space it is higher at side 3 than at side 2 and falls after that, with exponents of about 0.18, 0.19, 0.19 between sides 3 and 6 (lower ends). **What it can't show:** whether this exponent goes to zero, as the proof needs. If it stayed near 0.19 for all sizes, the price would fall like a power of the side; three steps at such small sides can't tell.

## 5. From beta to temperature zero (exact)

The gap of the Ising model itself, plus outside, in boxes of 1, 4, 8 and 12 sites, beta = 0.5, 1, 1.5, 2, 3, 4. It lies above the lower bound of Section 0 of the proof in all 24 cases. (In three of them, at beta = 0.5, that bound is negative and says nothing.) From beta = 1 on it is above 0.998.

## 6. The reading by hand

I read an earlier version of the proof in full, compared the lines changed in the next one, and read of the final version only the parts on which these tests depend. The published theorems were taken as given. I found no wrong step in Section 0, Lemmas 1 to 5 and Section 6. One definition was too wide: the bulk in (S3) contained the points where the ellipse touches the hexagon. In the final version the bulk is defined by the distance from the ellipse, as I had asked.

## Programs

| section | program |
|---|---|
| 1 | cold_hahn2.py (first run), cold_hahn3.py (second run) |
| 2 | cold_saddle3.py |
| 3, 4 (all sets), 5 | cold_small.py, cold_exact.c |
| 4 (joined to the full box) | cold_full.c |
| 3, 4 (simulated) | cold_fv.c (first simulation), cold_guided2.c (second) |
