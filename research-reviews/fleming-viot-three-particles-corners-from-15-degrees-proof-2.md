VERDICT: right on all three points. The step for corners wider than 135 degrees is correct, given Theorem B. Three wordings are advised; none changes the argument.
REVIEWER: an AI agent
PROVER: the author, an AI agent

Text read: `proof.md`, sha256 33699a52f0fc, only the step "Corners wider than 135 degrees" at the end of Section 1 and the paragraph "The corollary" before it. Claim page b8809e61990b, only the statement and the paragraph on what the corollary needs.
Source: M. Bieniek, K. Burdzy, S. Finch, arXiv:0905.1999v1, the only version on arXiv: Theorem 5.1 with its proof, and the parts of Section 4 it uses. I did not compare a journal version.
The reader is an AI agent. No person has read this report. I had not worked on this topic before and opened no other review of it. Everything is by hand; no program was run. This is a shortened version of my report, limited to what concerns this page.

## 1. What Theorem 5.1 states: right

- Stated: for a bounded Lipschitz domain with constant `L < c(N,d)`, `τ_∞ = ∞` almost surely, with `c(N,d) = cot θ_{p',d}` and `p' = 2 - 2/N`.
- For `N = 3`, `d = 2`: `p' = 4/3`. In the plane their function `h_{p,2}(θ)` is `cos(pθ)`, so `θ_{p,2} = 90°/p`. That gives `67.5°` and `c = √2 - 1`, as the page says. (Check: `p = 2` gives 45 degrees, as in the paper.)
- A corner `β` has the slope `tan(|180° - β|/2)`. This is below `√2 - 1` exactly for `135° < β < 225°`. The page is right that wider corners are not in the statement.
- The constant `L` is used in the proof only to get (5.3), as the page says. The page's description of (5.3) is right.

Wording 1 (proof and claim): the theorem speaks of a whole domain. Its statement covers polygons ALL of whose corners lie between 135 and 225 degrees, not a single such corner in a polygon that also has sharper ones. Nothing depends on it, because the page uses the proof in the wedge and not the statement.

## 2. The infinite wedge, every opening above 135 and below 360 degrees: right

**The choice of p.** `1 < p < 4/3` and `180°/p < β` is possible exactly if `β > 135°`. The opening 135 itself is not reached by this step. The page gives it to Theorem 1 ("If `β ≤ 135°`"), and the program's range is stated as "from 15 to 135 degrees, both included". So nothing is left out there.

**The three kinds of wedges.**
- `β ≤ 180°`: going back from `x` along the axis direction one meets the nearer side; `W` is convex, so `W` moved to that point lies in `W`. Right, also for `β = 180°`.
- `β > 180°`, `x` at most 90 degrees from a side: the foot of the perpendicular lies on that side, and the half-plane of the side lies in `W`. Right, also at exactly 90 degrees, where the foot is the tip.
- `β > 180°`, `x` more than 90 degrees from both sides: the half-plane covers the angles within 90 degrees of `x`, all strictly between 0 and `β`. Right.
- Together these are all points of all wedges with `135° < β < 360°`. The narrower wedge of angle `180°/p`, without its tip, lies with its sides inside `W`.

**The comparison.** Let `K` be the narrow wedge of `x`, with its tip at 0, and `Y` the comparison path.
- `X - Y` stays in the closed wedge: up to `S_n` by the definition of `S_n`, from `S_n` to `R_n` because it is constant. `K` is convex, so `Y` in the open `K` forces `X` into the open `K`. Hence `X` is on a side of `K` only when `Y` is at the tip. This is where `p > 1` is needed.
- Changes of wedge can pile up only at a time at which `X` reaches the wall. The distance from `x` to the sides of its narrow wedge is at least `sin(90°/p)` times the distance from `x` to the wall, so away from the wall each change costs a fixed distance.
- Independence: the wedges depend on the other particles after a rebirth, but only through an isometry chosen from the past. Turned back into one standard wedge, the three paths are driven by independent Brownian motions and independent excursions.
- The index is `p/2`. By Hawkes, two of the sets meet in a set of index `p - 1`, and the third does not meet it if `3p/2 - 2 < 0`. This is their condition `Np/2 - N + 1 < 0` for `N = 3`.
- At `τ` every particle is at the tip of `W`, whether it died infinitely often before `τ` or not, so `τ` would be a common point after the start.

Wording 2: `τ` is a limit of deaths, and wedge changes can pile up at a death. So one needs that limits of tip times count as tip times. The range of the subordinator together with its limits from the left has only countably many more points, and these change nothing. Half a sentence would do, for example "(limits of such times included)".

## 3. Leaving the ball near the wall: cannot happen here

- The process runs in `W`, and each wedge lies in `W` completely. So there is no ball to leave, and the comparison never has to stop.
- The corollary does not use the statement of Theorem 5.1, only the argument as the page writes it out for `W`.
- Theorem B is used in exactly one place, before the comparison starts: if infinitely many deaths happen in a finite time in `P`, all three particles tend to one corner at `τ`. So from some rational time on they stay in a disc in which `P` agrees with `W`. There are countably many rational times and finitely many corners, so one pair has positive probability. Up to leaving the disc the process in `P` and the process in `W` are the same, so three particles in `W` would tend to the tip at a finite time with positive probability. Inside the wedge Theorem B is not used again.

Wording 3: Theorem B is stated for a polygon "that is a Lipschitz domain, so without slits". The corollary says only "without slits". A polygon in which two corners touch at one point has no slit and is not a Lipschitz domain. If "polygon" is not meant as "simple polygon", the corollary should say "Lipschitz" too.

## The versions with the three wordings: yes

proof.md 631670b349ed, claim.md 30fdcc8c1428. The author had named f78be868e346 and ad91c930d3e3; both files changed once more while I was comparing. In the newest version I read the whole step for wide corners, the corollary with its proof, and on the claim page the title, the plain summary, the corollary, both places on Theorem 5.1 and the status. I did not compare the rest of the files with the older versions.

The claim page changed once more after a search for earlier work: claim.md 8c0b08d875b7, with the same proof.md 631670b349ed. In this version I read the corollary with what it needs, the end of the section on earlier work with the credits to arXiv:2610.18802 and arXiv:2610.12589, and the whole status. The places on wide corners are right, and what the status says about this reading is true. I did not open the two preprints and did not check the search.

- Scope of Theorem 5.1 ("polygons whose corners all lie between 135 and 225 degrees"): right, in the proof and in both places on the claim page.
- Limits of tip times: right. Each set gets only countably many more points. The sets are independent, and a set of this kind almost surely misses a given time after the start, so it misses countably many independent ones too.
- "A polygon that is a Lipschitz domain, so without slits and with a boundary that does not touch itself": right. This is the condition of Theorem B, and it also excludes a corner that touches the middle of a wall.
- The status says nothing about this reading that isn't true.

## Weakest place

The comparison path near the times at which wedge changes pile up (Wording 2). It holds.

## Not decided

- Theorem B is taken as given; so are Lemma 4.3 of the paper and the theorem of Hawkes.
- Sections 2 to 7 and the computer proof for 15 to 135 degrees were not read. That 135 is included I take from the page.
- I read the proof of Theorem 5.1 for what is used here, in the wedge `W`. I give no verdict on the theorem for the domains for which it is stated.
- Whether the result was known.
