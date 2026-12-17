# A test of the exponents 1/3 and 2/3 by simulation: forecast, written before the run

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
