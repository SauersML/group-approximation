# A test of the exponents 1/3 and 2/3 by simulation: forecast, written before the run

**State on 17 December, afternoon. The simulation does not decide yet between 1/3 and 2/5.**

* In the direct test of the estimate behind the upper bound, the relative neighbourhood graph is about 3.5 standard errors away from a plain 2/5. For the Gabriel graph the test decides nothing. A 2/5 with a slowly fading correction is not excluded for either network.
* The fitted powers are about 0.30 for the length and 0.65 for the straying, at distances up to about 2400. Both are below the 1/3 and 2/3 of the theorem, outside our own forecast, and also not the 0.40 and 0.70 of 2019.
* One of the signs that we had named beforehand as speaking against the theorem has occurred. So a reader who had not seen the proof before read all of it: no error was found, and no step that these results contradict.
* A second program, which shares no code with the first, gives the same values within the standard errors.
* A second test and a run at larger distances follow. Their forecasts and rules are at the end of this page.

Everything from here on is in the order in which it was written; later parts say so.

17 December 2026. When this file is published, the program has not been run at all. The next steps are a comparison with the definitions on small maps, timings, and then the full run. If the comparison shows a fault in the program, the correction is listed at the end of this page. The forecast stays as it is.

## Why
`shortest-routes-in-proximity-networks-have-kpz-exponents` proves that the length of the shortest route between towns at distance `r` has standard deviation of order `r^(1/3)`, and that the route strays by `r^(2/3)`. A published simulation of the same networks and the same standard deviation reports `0.40 +- 0.01` and `0.70 +- 0.01`: A. P. Kartun-Giles, M. Barthelemy and C. P. Dettmann, *Shape of shortest paths in random spatial networks*, [Phys. Rev. E 100, 032315](https://doi.org/10.1103/PhysRevE.100.032315) (2019).

The theorem gives no bound for how large `r` has to be. So the two do not contradict each other as long as the simulated distances are too short. Whether they are is tested here.

## What was simulated in 2019
* Networks of our class: Delaunay triangulation (density 4), Gabriel graph and relative neighbourhood graph (density 6). Also others that are not in our class.
* Quantities: standard deviation of the length; mean of the largest distance of the route from the straight line.
* Two towns are added at the two ends. 2000 maps for each distance, distances in steps of 3 from about 10 to at most 1000. In units of the mean spacing this is about 25 to 2450 for the Gabriel graph.
* One pure power `a r^b` is fitted over all distances by least squares, without a correction term. No local slopes are shown.

## Which correction would make 1/3 look like 2/5
Write `sd = A r^(1/3) (1 - b r^(-1/3))`. The local slope is 0.40 where the correction is 1/6. An average slope of 0.40 between 25 and 2450 needs `b = 0.9`; a local slope of 0.40 at `r = 1000` needs `b = 1.7`. A correction that fades like `r^(-2/3)` would leave a slope near 1/3 at `r = 1000` and could not explain the fit. So the explanation needs a slowly fading correction with a coefficient of order one. This is possible, since short routes are almost straight chains, whose slope is 1/2. It is not certain.

## The run
Density 1. Gabriel graph and relative neighbourhood graph on the same points, with towns added at `(0,0)` and `(r,0)`. Strip of half-width `2 r^(2/3) + 20`; the clearance of every route from the border is recorded.

**The border.** In a finite box two towns near the border can be joined because part of the region between them lies outside. Such roads are long and straight, and routes may be drawn to them. So only roads whose region lies inside the box are kept; these are roads of the network in the whole plane. For `r = 256, 512, 1024` the strip is also compared, on the same maps, with a box so large that it contains the ellipse of all points through which a route of the found length could pass. There the result is certainly that of the whole plane. The number of maps in which the strip changes the length is reported. The study of 2019 used a box of height "equal to the mean deviation" plus six standard deviations; whether its border played a role we cannot see.

**Numbers of maps.** Main run: 20000 for each `r` up to 2048, 10000 for 4096, 4000 for 8192, 2000 for 16384. This gives a standard error of about 0.013 for the last slope between `r` and `4r`, and 0.008 for the slope between 2048 and 16384. Control and box of 2019: 2000 for each distance. Large box: 2000 for each of the three distances. Start from a line: 400, 100 and 40 maps for `n = 1024, 4096, 16384`. The maps are numbered and done in ten rounds, each with a tenth of the maps of every part. If the computing time does not allow all rounds, we say how many were done and give the larger errors; no finished map is left out.

1. **Main run.** `r = 16, 32, ..., 16384`: a factor of 1024, and 6.7 times farther than in 2019. Independent maps for each distance. Slopes between `r` and `4r`, with standard errors.
2. **Control.** Their range: distances 10, 22, ..., 994 at density 6, which is `r = 24 ... 2435` here, 2000 maps for each, one pure power fitted by least squares over all of them, as in 2019.
   **The same with the box of 2019.** Same distances and numbers of maps, but the box as we read its description: `r/20` beyond each end, full height equal to the mean largest distance plus six standard deviations, so half of that on each side, and the roads along the border are left in. For this height the mean and the standard deviation of the largest distance are taken from 200 separate maps in the wide strip at each of `r = 24, 98, 392, 1568`, with one pure power fitted to each of the two, for each network on its own. We do not have the program of 2019; if its box was twice as high, or its border was treated in another way, this run does not describe it.
3. **Start from a line.** This tests the estimate itself on which the proof of the upper bound rests. Let `V(y)` be the distance from a whole line to the place at height `y` on a parallel line at distance `n`. The proof says that the mean of `(V(y+b) - V(y))^2` is at most a constant times `b`, for all `b` and `n`. The exponents 2/5 and 7/10 would need the power `8/7` of `b` instead: divided by `b`, a growth by the factor `16^(1/7) = 1.49` from `b = 16` to `b = 256`. Distances `n = 1024, 4096, 16384`. The proof uses a map that is changed a little near the two lines; here the network is unchanged.
4. **Sideways steps.** The same with a start from one town, on the maps of the main run: `d_b` is the change of the length when the end moves sideways by `b`, for `b = 1, 2, 4, ... <= r^(2/3)`.

## Forecast
Main run, for the Gabriel graph; each entry within 0.03:

| slope between | sd of length | mean largest distance from the segment |
|---|---|---|
| 16 and 64 | 0.42 | 0.75 |
| 64 and 256 | 0.39 | 0.71 |
| 256 and 1024 | 0.365 | 0.69 |
| 1024 and 4096 | 0.35 | 0.68 |
| 4096 and 16384 | 0.34 | 0.67 |

The direction is the real forecast, for both networks: slopes go down, and the last ones are nearer to 1/3 and 2/3 than to 2/5 and 7/10.
* Control: the pure power is between 0.36 and 0.41 for the length and between 0.68 and 0.71 for the distance.
* Box of 2019: routes are drawn to the border when `r` is large. A route along the border is nearly a sum of independent pieces, so its length varies more, like `r^(1/2)`, and is closer to normal. I expect the pure power for the length to be higher than in the control, by 0.02 to 0.08, and more than 10 per cent of the routes at the largest third of the distances to come within 2 of the border. I am much less sure of this than of the rest: if roads along the border are hardly faster than those inside, nothing happens.
* Start from a line, `n = 16384`: divided by `b`, the mean square grows by less than a factor 1.15 from `b = 16` to `b = 256`, and for fixed `b` it changes by less than 5 per cent from `n = 4096` to `n = 16384`.
* Sideways steps: for fixed `b` the variance of `d_b` stops growing with `r`. For `r = 4096` and more, the slope in `b` between 16 and 64 is within 0.05 of 1.
* Second test, from the means alone: if `E D_r - mu r` is a constant plus `a r^(1/3)`, then `2 E D_r - E D_2r` is a constant plus `0.74 a r^(1/3)`. Its increments from one `r` to the next then grow by the factor `2^(1/3) = 1.26` and not by `2^(2/5) = 1.32`. The theorem gives only the upper bound here, and I do not expect this test to separate the two values; it is reported in any case.
* Comparison with the large box: the strip changes the length in fewer than 1 of 100 maps.
* Not part of the theorem: the skewness of the length moves from about 0 towards -0.22, the value of the Tracy-Widom law of the unitary ensemble with reversed sign.

## What would speak against the theorem
Strictly, no simulation can refute it. The constants in the proof are not explicit, and by a rough estimate of a reader they are so large that the theorem says nothing about any distance one can simulate. But if the numbers behave as follows, an error in the proof becomes more likely:
* The slope of the standard deviation between 2048 and 16384 is above 0.37 by more than three standard errors in one of the networks, or the slopes do not go down over the last three spans.
* Start from a line: divided by `b`, the mean square keeps growing in `b` like `b^(1/7)` up to `b = 256` at `n = 16384`, or keeps growing with `n` at fixed `b`, by more than three standard errors.

Then the proof is read again and the page says so. If neither the control nor the box of 2019 gives about 2/5, we have no explanation for the result of 2019, and we say that too. If only the box does, the cause is the border and not the range. All numbers are published, whatever they are.

## Files
The program as it was when this forecast was published:
* [`routes.cpp`](routes.cpp), sha256 `af651ac1786e7f6dbbe5cde31fa3bdb6a0b132e7e3d51f59cac9c6696a0265ac`
* [`slopes.py`](slopes.py), sha256 `0aea450537ce83c0de5982d21652a637f9c69d73c4bee7fcb231c3df150097c9`
* [`tasks.py`](tasks.py), sha256 `49d516f44035c99a2f48326c20e36305e231e127ed80f0d11702de756ae7001c`
* [`run.sh`](run.sh), sha256 `0676c6935ffb42dc6e8cacb8efe2629829fbba76e8c693a5b412fbafc041064c`

## Changes after the forecast was published
* `run.sh` only: the work can be divided into parts, a call goes on where an earlier one stopped, a task that was cut off is done again completely, and the new call `now` does the start from a line first, then the control and the box of 2019. The other three files are unchanged, and so are the maps, their numbers and their random numbers. New sha256 of `run.sh`: `563dd6ab218245c562d7e06badd74cbff575ba5fcff1beaab1f061ebd861cbe5`.
* Small test before the run, 17 December: no error in the comparison with the definitions. In 2000 maps with `r = 256` for each network no route came nearer than 34 to the border (half-width 101). One map with both networks takes 87 seconds at `r = 16384`, about 2 microseconds for each town.

## Results of 17 December: start from a line, control, box of 2019
Two runs of `run.sh now`. The start from a line is complete (400, 100 and 40 maps). Control and box have 200 to 600 maps for each distance instead of 2000, because the time ran out. The main run and the large box have not been done yet. Tables: [`results/`](results/).

| | forecast | Gabriel graph | relative neighbourhood graph |
|---|---|---|---|
| line, `n = 16384`: mean square divided by `b`, factor from `b = 16` to `b = 256` | below 1.15 (2/5 needs 1.49) | 0.52 +- 0.03 | 0.59 +- 0.04 |
| line: change from `n = 4096` to `n = 16384` at fixed `b` | below 5 per cent | `b = 16`: +4 per cent; `b = 256`: +98 per cent | `b = 16`: 0 per cent; `b = 256`: +41 per cent |
| control: pure power for the length | 0.36 to 0.41 | 0.297 +- 0.006 | 0.298 +- 0.006 |
| control: pure power for the largest distance | 0.68 to 0.71 | 0.648 +- 0.004 | 0.655 +- 0.005 |
| box of 2019: pure power for the length | 0.02 to 0.08 above the control | 0.306 +- 0.006 | 0.309 +- 0.006 |
| box of 2019: routes within 2 of the border, largest third of the distances | more than 10 per cent | 6.7 per cent | 7.8 per cent |

**What failed.** Only the first line came out as forecast, and it says less than we had thought. The factor 1.49 for 2/5 holds only while `b` is small against `n^(2/3)`, here 645, and `b = 256` is not small: there the quotient falls for 2/5 too. In the range of 2019 the powers are below 1/3 and 2/3, not above.

**2019.** Neither the control nor the box gives about 2/5. So we have no explanation for the result of 2019; the two simulations disagree. A second program, `second.py`, which shares no code with `routes.cpp`, now computes the same quantities, to see whether our values depend on the program.

**One of the signs named above has occurred.** For large `b` the mean square divided by `b` grows with `n` at fixed `b` by more than three standard errors (Gabriel graph: 4, 5 and 8 standard errors at `b = 64, 128, 256`; relative neighbourhood graph: 4 at `b = 256`). As announced, the proof is being read again. The bound itself is not violated: the values stay below the one at `b = 1`. Our explanation, found only after the result: for `b` near `n^(2/3)` the quotient has to fall, so `n` should be compared at fixed `b/n^(2/3)`. The first run is not precise enough for that: from `n = 4096` to `n = 16384` at `b/n^(2/3) = 0.40` the quotient changes by the factor 1.01 +- 0.07 for the Gabriel graph and 0.88 +- 0.06 for the relative neighbourhood graph, where 2/5 and 7/10 would give 1.14. The mean square also contains a part that does not grow with `b` (about 0.54 and 1.54, estimated from `b = 16` and `b = 32`); with it one expects 1.08 and 1.10 for 2/5, and 0.95 and 0.96 for 1/3. So such a growth is excluded for the second network only, by about 3.5 standard errors; the Gabriel graph decides nothing. The second test below is made for this comparison.

**Corrections (after the result).** In the control, 1/3 and 2/3 with a correction factor `1 + b r^(-1/3)` or `1 + b r^(-2/3)` fit at least as well as a pure power with a free exponent, for the largest distance clearly better. With `r^(-2/3)` the value 2/5 for the length is excluded. With `r^(-1/3)` it is not: `r^(2/5) (1 + 3.3 r^(-1/3))` fits the Gabriel graph about as well. Which of the two corrections is right for these networks is not proved.

## Second program: result (17 December, afternoon)
`second.py` shares no code with `routes.cpp` and takes triangulation and shortest routes from SciPy. The values of `routes.cpp` were on this page before it ran.

| network, `r` | maps, second and first program | standard deviation of the length | largest distance |
|---|---|---|---|
| Gabriel, 24 | 2000, 200 | 0.519 +- 0.008 and 0.537 +- 0.032 | 1.87 and 1.90 |
| Gabriel, 54 | 2000, 400 | 0.631 +- 0.010 and 0.600 +- 0.021 | 3.06 and 3.03 |
| Gabriel, 230 | 1000, 400 | 0.964 +- 0.023 and 0.951 +- 0.033 | 7.39 and 7.54 |
| Gabriel, 965 | 300, 200 | 1.41 +- 0.06 and 1.57 +- 0.07 | 18.6 and 19.0 |
| relative neighbourhood, 24 | 2000, 200 | 1.15 +- 0.02 and 1.24 +- 0.06 | 2.70 and 2.73 |
| relative neighbourhood, 54 | 2000, 400 | 1.36 +- 0.02 and 1.34 +- 0.04 | 4.31 and 4.27 |
| relative neighbourhood, 230 | 1000, 400 | 2.00 +- 0.04 and 2.12 +- 0.08 | 10.4 and 10.8 |
| relative neighbourhood, 965 | 300, 200 | 3.09 +- 0.11 and 3.24 +- 0.16 | 26.8 and 26.5 |

With the mean length and the start from a line (`n = 1024`, `b = 1` to `64`) these are 38 comparisons. None differs by more than two standard errors of both programs together; the largest difference is 1.8. No limit for this had been fixed beforehand. So a fault in one of the programs does not explain our values, as far as this comparison can see: one standard error of both together is 4 to 6 per cent for the standard deviation and 2 to 3 per cent for the largest distance. It says nothing about distances above 965, and it does not decide between 1/3 and 2/5. The disagreement with 2019 stays unexplained. All values, also for the Delaunay triangulation, are in [`results/second.txt`](results/second.txt).

## Second test, written before its run
**What.** Start from a line, program `routes.cpp` unchanged, new maps with numbers from 100000 on. `E(b,n)` is the mean of `(V(y+b) - V(y))^2`, and `G(b,n) = (E(b,n) - E(b/2,n)) / (b/2)`. In `G` a part of `E` that does not grow with `b` cancels (a reader's suggestion). Since `8^(2/3) = 4`, the pairs `(b,n)` and `(4b,8n)` have exactly the same `b/n^(2/3)`. We measure `R = G(4b,8n) / G(b,n)` for

* `n = 512 -> 4096`, `b = 16, 32` (1000 and 400 maps),
* `n = 1024 -> 8192`, `b = 16, 32` (1000 and 200 maps),
* `n = 2048 -> 16384`, `b = 32, 64` (1000 and 240 maps),

for both networks. The tasks are in `ratio.sh`, the evaluation is `ratio.py`. This plan was changed before its run: the first version, published on the same day, compared `E(b,n)/b` itself, where the constant part can hide a growth, had half as many maps for `n = 16384`, and let both networks count in the same way. The results for `n = 1024, 4096, 16384` of the first run are known; the new maps are independent of them.

**What the exponents say.** With 1/3 and 2/3, `R` tends to 1. With 2/5 and 7/10 and no correction, `R` is at least `4^(1/7) = 1.219`, because `G` falls with `b`.

**Forecast.** Every `R` lies between 0.80 and 1.10. The standard error for the largest pair is between 0.03 and 0.05.

**What we will conclude.** Only the largest pair counts, `n = 2048 -> 16384`.

* *Gabriel graph,* `b = 32` and `64`. "Growth" means: `R` is above 1 by more than three standard errors for both. "1.219 excluded" means: `R` is below 1.219 by more than three standard errors for both.
* *Relative neighbourhood graph,* only `b = 64`. "Growth" means: `R` is above 1 by more than three standard errors. An `R` near 1 is not used against 2/5. In the first run (`n = 16384`) `G` falls there from 0.323 at `b = 8` to 0.284 at `b = 32`, faster than the growth of `b/n^(2/3)` explains, so a local part may still be present. It makes `R` too small and would favour our own claim. In the Gabriel graph `G` falls only from 0.092 to 0.088, about as much as expected.

`ratio.py` prints the case.

* **A. No growth, 1.219 excluded for the Gabriel graph, and none of the three `R` is above 1 by more than two standard errors.** For the Gabriel graph the data fit 1/3 and 2/3, and a plain 2/5 is excluded. For the relative neighbourhood graph this test then says nothing.
* **B. Growth in the Gabriel graph only, with 1.219 excluded: between the two.** Neither law without a correction is right at these distances. This counts as a sign against the theorem, not as support for 2/5, and the upper bound is read once more. If `R` falls towards 1 from the first pair to the last, a fading correction is a possible explanation, and we call it no more than that. If it stays or rises, we say that the simulation speaks against the theorem.
* **C. Growth in the Gabriel graph with 1.219 not excluded, or growth in the relative neighbourhood graph.** The simulation speaks for 2/5 and against the theorem. The page says so until the contradiction is explained.
* **D. Everything else,** for example an `R` that is above 1 by 2.5 standard errors. Undecided, and not used as support for 1/3. Then we add maps once, 720 more for `n = 16384` with the next numbers, evaluate all of them together by the same rules, and stop. If the case is D again, the answer is that this test cannot decide.

**Reported, but not part of the rule,** because its value in the first run is known: Gabriel graph, `n = 16384`, `G(32)/G(8)`. The first run gave 0.96, as expected for 1/3; a plain 2/5 would give about 1.17.

**What this test cannot see.** If 2/5 came with the slow correction above, `R` would lie between about 0.86 and 0.98 for these `n`, as for 1/3. Only larger distances help against that. For the main run, slope of the standard deviation between 2048 and 16384 (standard error about 0.008), continued from the fits to the control:

| | 1/3 with `r^(-1/3)` | 1/3 with `r^(-2/3)` | 2/5 with `r^(-1/3)` |
|---|---|---|---|
| Gabriel graph | 0.318 | 0.328 | 0.348 |
| relative neighbourhood graph | 0.314 | 0.326 | 0.343 |

So we now expect 0.31 to 0.33 there. In both networks the slope should be larger than in the control. The first forecast for the main run said 0.34 and falling slopes; it stays above as it was written, and by the control it is probably wrong.

## Main run, changed before its start (17 December, afternoon)
**What changes.** Nothing of the main run has been looked at yet, except that its first 200 maps at `r = 1024` are also maps of the control. The control and the first test have shown that the comparison between two distances is too weak, so the maps are divided in another way, for about the same computing time:

| `r` | 16 to 128 | 256, 512, 1024 | 2048 | 4096 | 8192 | 16384 |
|---|---|---|---|---|---|---|
| maps, first plan | 20000 each | 20000 each | 20000 | 10000 | 4000 | 2000 |
| maps now | 20000 each | 80000 each | 20000 | 10000 | 4000 | 4000 |

In exchange `run.sh full` no longer contains the control and the start from a line; both have been run with the numbers given above. The large box stays. Program, numbers of maps and random numbers are as before; `tasks.py` and one line of `run.sh` change.

**Evaluation,** `laws.py FILE...`: over all distances `r >= 256`, for each network, `A r^p (1 + b r^(-q))` with `p = 1/3` and `p = 2/5` for the standard deviation of the length, and `q = 1/3` or `2/3`, whichever fits better. Let `D` be the smallest chi-square for 2/5 minus the smallest for 1/3. The largest distance from the segment is evaluated in the same way with 2/3 and 7/10 and reported, but the length decides.

**The lower limit is fixed.** It is 256. Only if in a network neither law fits there with one correction (chi-square above the value that is exceeded with probability 0.001), 512 is used for this network, and if neither fits there, 1024. The first limit with a good fit counts, also if another one would look better. If there is none, the outcome is III. The tables for all three limits are published in any case. With 1024 this run separates the two laws by only 2 to 3 standard errors, even if one correction is enough, so III is then the likely outcome.

**Forecast.** With both corrections free this run separates 1/3 from 2/5 by only 1.8 standard errors; what follows holds if one correction is enough. If the fits to the control continue, `D` is about 35 for the Gabriel graph and about 30 for the relative neighbourhood graph. The slope of the standard deviation between 2048 and 16384 lies between 0.31 and 0.33 (standard error 0.006).

**What we will conclude.**
* **I.** `D` is at least 9 in both networks and the fit with 1/3 is good (chi-square below the value that is exceeded with probability 0.001): the data are for 1/3 and against 2/5, as long as one correction is enough.
* **II.** `D` is at most -9 in one of the networks and the fit with 2/5 is good: the data are for 2/5 and against the theorem. The page says so until the contradiction is explained.
* **III.** Everything else: undecided. This includes the case that neither law fits with one correction.
* A slope between 2048 and 16384 below 0.296 in one of the networks would be a sign against the lower bound, whatever `D` is: by the control it has to rise there.

On made-up data with these numbers of maps, a true 1/3 gave the right answer for one network in at least 198 of 200 cases, a true 2/5 in 183 (Gabriel graph) and 143 (relative neighbourhood graph) of 200; the rest was undecided or missed the limit 9.

**What this cannot decide.** If both corrections, `r^(-1/3)` and `r^(-2/3)`, are present with free coefficients, then, as said in the forecast, 1.8 standard errors are not enough for a verdict. A difference of more than 4 would need five to seven times the computing time and a distance of 32768. `laws.py` prints this fit too.

**The signs named in the first forecast** stay as they were written. One of them, "the slopes do not go down over the last three spans", will probably occur: by the control we now expect slopes that rise towards 1/3. We had expected the opposite direction.
