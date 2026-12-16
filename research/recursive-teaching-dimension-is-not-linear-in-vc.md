---
rg: 2
id: recursive-teaching-dimension-is-not-linear-in-vc
kind: claim
title: "Some finite concept classes of VC dimension d have recursive and non-clashing teaching dimension at least c d^2 (Hanneke and Shaeiri)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Steve Hanneke and Amirreza Shaeiri, [*Refuting the RTD, NCTD, and Stable Sample Compression Conjectures*](https://arxiv.org/abs/2612.23478), arXiv 2612.23478v1, 15 December 2026, Theorems 1 and 2.

**Statement.** A concept class is a finite family of subsets of a finite set. The teaching dimension of a member is the least number of points whose labels single it out within the class; the recursive teaching dimension is the largest number needed when the members that are easiest to teach are removed first, again and again. There is `c > 0` such that for every large `d` there is a class of VC dimension `d` in which every member has teaching dimension at least `c d^2`. So its recursive teaching dimension is at least `c d^2`. The paper proves the same bound for its non-clashing teaching dimension, which is never larger than the recursive one. Every stable sample compression scheme for it keeps at least on the order of `d^2` examples of some sample, although a scheme that is not stable needs only on the order of `d`.

**The question it answers.** That the dimension is at most linear in `d` was proposed by Simon and Zilles for recursive teaching, and by Kirkpatrick, Simon and Zilles for non-clashing teaching. The upper bound of order `d^2` for the recursive teaching dimension is due to Hu, Wu, Li and Wang, so the order is exact. The sample compression conjecture itself, without stability, stays open.

**What it gives us.** No page here uses it yet.
