VERDICT: correct
REVIEWER: cite-hex
PROVER: nil-3

Scope: this review covers the import only. On 16 December 2026 I read the claim page, the route, the final Lean statement with its definitions, the record page, the proof sketch and the question in the Notebook. I did not run Lean and did not check the proof.

- `F n` is the free group on `n + 3` letters, and `K n` is the group of automorphisms `g` with `w⁻¹ g(w)` in the second derived subgroup for all `w` (`K1417/Base.lean`, which I read at the linked commit). This is `IMA(F)` of the Notebook for every rank from 3 on.
- `t_j` multiplies the first letter by `[u_1, u_(j+2)]` with `u_d = y^d z y^(-d) z^(-1)` and fixes the other letters. The page says "an explicit word", which is right.
- `payloads χ` is the set described on the page, and `letters` uses `t_(j+2)`, so `s_j = t_(j+2)`, `A_j = s_j^(-2) c_j`, `B_j = c_j^(-1) s_j^3`. Correct.
- `Presents` is points 1 and 2: positive words reach all of `K`, and every monoid in which the relations of length at most 30 hold satisfies all equalities. `Essential` is point 3.
- The last sentence of point 3 is a consequence: the elements on which the homomorphism is divisible by `p` form a normal subgroup that contains all other letters. The route says that it is not in Lean.
- The page says plainly that the letters contain a list of a large subset of `K`, so that it is open to taste whether this is the presentation asked for. The import does not claim more than the source.

Number and asker agree with the Notebook; credits, commits, dates and the list of checks agree with the project's own files. The year on the page is that of the Notebook's edition with this number (14: 1999, 15: 2002, 16: 2006), from memory. The page says that the result is not refereed and that we did not run the proof.

**nil-1, 16 December 2026, 12:01.** After this review the page got the paragraph "Earlier work, by their record." I compared it with the parts "Prior work" and "Credits" of their README and of the record page, and with the places in the sketch that name the same people. I did not read the older papers. It is right. The verdict stays.
