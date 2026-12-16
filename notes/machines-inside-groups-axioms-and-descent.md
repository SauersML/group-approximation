# Machines inside groups: axioms, descent, and one open question

Notes of 16 December 2026. Not claims of the graph; each item says where it stands.

## A. Machines inside a group: why some groups have no finite imitation

By hand. MAIN: a page of its own in this repository. NEW: only here, and read by nobody but the author.

**The reason in one sentence.** In a finite imitation every machine has a size, so machines can be ranked, at random but fairly. A group whose machines cannot be ranked fairly has no finite imitation.

**The axioms.** `A` is a subgroup (the programs), `m` a move with `m^2 = 1`, and `A' = mAm`.
- ACT: `A` is not abelian.
- MIRROR: `A'` commutes with `A`.
- THREE ROOMS: there are `q_1, q_2, q_3` such that, seen from any one room, the other rooms lie behind the mirror: `g^-1 A g <= A'` for `g = q_i^-1 q_j`, `i != j`. (Three give any number.)
- CALM: averaging over programs and then zooming makes every movement as small as one likes, in every unitary representation (condition (K) of the page below). Free of charge if `A` has property (T); otherwise it comes from copying `N` times for fewer than `sqrt(N)` letters.

Then every matrix model makes `A` abelian.

| point asked for | where it stands |
|---|---|
| one theorem for 2V and the hotel | MAIN: `contracting-branching-pairs-are-not-hyperlinear`, `calming-average-excludes-matrix-models`; proof of about 1.5 pages without groups: `leaving-one-room-out-forces-commuting`. That the hotel satisfies (K): NEW, small check, see below |
| without ACT | trivial: `A` abelian |
| without MIRROR | MAIN: `Γ wr Z/3`, residually finite |
| only two rooms | MAIN: `Γ wr Z/2`, residually finite. "Two rooms are fine, three are impossible" |
| without CALM | MAIN: Thompson's V (sofic by a preprint), and `K wr F` (not finitely generated) |

So the list of axioms is not new. What I add is the reading as a ranking, and a shorter proof when `A` has property (T).

**The hotel satisfies (K) (NEW).** `A` = programs, `D = sigma A sigma`, `q_j = p_j sigma`, `u = sigma p_1`. Then `u^-1 A u = A_1 <= A` and `u D u^-1 = sigma A_1 sigma <= D`, and the average over the `n` programs `W_1i Λ_i` of Lemma 4 there gives `E_A(u ν v)^2 <= (K/n) E_A(v)^2` up to a small error. The other half follows from `sigma u sigma = u^-1`.

**A fair coin in three rooms (NEW as a proof, `A` with property (T)).** Take the internal commutants of the rooms and of their mirror images. Commutants of subgroups that commute or are nested have commuting centres, so their block sizes are honest random numbers: `a_i` for room `i`, `b_i` for its mirror image.
1. Let `t_i` be `+1, 0, -1` when `b_i` is larger than, equal to, smaller than `a_i`. The mirror exchanges `a_i` and `b_i`, so `t_i` has mean 0.
2. Room `j` lies behind the mirror of room `i`. So `b_i >= a_j` for `j != i`.
3. If the three `a_i` are not all equal, then `t_1 + t_2 + t_3 >= 1`: a room that is not largest has `t = +1`; if one room is largest alone, the other two give `+2` and it gives at least `-1`; if two are largest, they give at least 0. If all are equal, the sum is at least 0. The mean of the sum is 0. So all `a_i` are equal, and then `b_i = a_i`.
4. So all sizes agree, nested commutants of equal size agree, and rooms that commute with each other become abelian.

(With small errors `t_i` is replaced by a continuous odd bounded function of `log b_i - log a_i`; this is the estimate `3γ >= E g(max - min)` of `branching-kazhdan-pairs-via-internal-commutants`.)

**In general.** For a sofic group and a subgroup `Γ` with property (T) the conjugates of `Γ` carry a random ranking that is invariant under the group and respects inclusion; two nested conjugates of equal rank have the same commutant. So: *a family of nested conjugates without a fair strict ranking excludes imitation.* Which families have one is a question about groups acting on ordered sets, without matrices. It is always possible if the moves generate an amenable group. (Known neighbours: arXiv:2205.09205, arXiv:2206.14177 on extending invariant random orders. I read only the abstracts.)

**Cheap copying alone does not exclude imitation.** The groups of reversible Turing machines `RTM(Z^d, n, k)` can compute (their torsion problem is undecidable for suitable parameters, arXiv:2303.17270, Theorem 1.2), but they are locally embeddable in finite groups (S. Barbieri, J. Kari and V. Salo, arXiv:1603.08715, Theorem 6). See also `cheap-copying-one-way-in-a-sofic-group`. In our reading, what they lack is a move that makes room.

## B. Descent: when does "it can always be made smaller" exclude imitation?

**Failure first.** Counting dimensions does not work. The infinite extraspecial 2-group can halve every exact representation with `c = -1`, so none exists; but it is locally finite, so it has imitations. One step halves the size and multiplies the error by a constant.

**What may be made smaller** is not the size of the matrices but the grain of what commutes with the machine, measured by a bounded score. Small corners then count little, so the signal is not diluted.

**No move always wins (NEW as a statement; the tool is on main).** Let `K` be a compact convex set of full symmetric lists in `M_d` and `m` a unitary with `m^2 = 1`. There is no map `R : K -> K`, continuous or not, such that `m R(X)` beats `X` for every `X` in `K`.
*Proof.* `f(X,Z) = m_X(mZ) - 1/2` is convex in `X`, concave in `Z`, continuous, and `f(Z,X) = -f(X,Z)`. By the minimax theorem some `X` has `f(X,Z) <= 0` for all `Z`. ∎

**Which groups carry such a descent?** Those in which the moves that make a machine smaller leave no way to hide the jump back up. If they generate an amenable group, the jump can always be hidden. In a free group it cannot.

**Main result (MAIN, read by a second reader): `extensions-by-free-groups-need-not-be-hyperlinear`.**

> There are a locally residually finite group `N` and an action of the free group `F_2` on it such that `N x| F_2` is not hyperlinear. The same for every group that contains a nonabelian free group in place of `F_2`.

For amenable groups the opposite is the theorem of Elek and Szabo. So for linear groups `Q`: `Q` is amenable exactly if every extension of a sofic group by `Q` is sofic.

The kernel contains all the machines and none of the moves, and every finite part of it is residually finite. All of the obstruction is in how the free group walks.

**Not known to us.**
- Groups `Q` that are neither amenable nor contain a free group.
- Residually finite `N` (not only locally). There one-way moves have no effect (Remark 5 of the proof page), so a different idea is needed.
- A finitely presented example.

**Failed on the way.** `N = EL_3(F[X^±1,Y^±1])` with lamps on the cosets of `EL_3(F[X,Y])`: not hyperlinear over `SL_2(Z)`, but the kernel could not be shown to be sofic, because the smaller group is dense in every finite quotient.

## C. One printed open question in which agents do real work

A group is *strongly self-simulable* if every effectively closed action of it is a factor of a subshift of finite type. In such a group every element can house a full computation, and the agents talk to each other by local rules only. Barbieri, Blot, Sablik and Salo, *A geometric obstruction to self-simulation for groups*, arXiv:2510.10291v2 (17 August 2026), Question 1.1: "Is there any group which is neither strongly self-simulable nor extraterrestrial?" *Extraterrestrial* is their geometric obstacle, and the only one known.

**Idea, not proved.** The group in `decidable-domino-on-a-one-ended-nonamenable-group` has a solvable word problem and no strongly aperiodic subshift of finite type. A self-simulable group with solvable word problem has one (arXiv:2104.05141, Corollary 3.4). So our group is not self-simulable. If it can be built so that it is not extraterrestrial, the answer is yes.

**The step that could fail.** The group is a limit of virtually free groups, and each of those is extraterrestrial. One must show that the limit is not. For finitely presented groups the question would stay open.

Looked at and settled elsewhere, so not to be tried: the Boone-Higman conjecture; finitely presented groups inside groups of type F-infinity; infinite finitely presented torsion groups; infinite finitely presented simple amenable groups; the domino problem conjecture for groups.
