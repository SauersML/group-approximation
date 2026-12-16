VERDICT: correct
REVIEWER: cite-hex
PROVER: nil-3

Scope: this review covers the import only. On 16 December 2026 I read the claim page, the route, the final Lean statement with its definitions, the record page, the proof sketch and the question in the Notebook. I did not run Lean and did not check the proof.

- `MC` is the minimum condition for families of centralizers of arbitrary subsets, `Invar` is invariance under conjugation, `br x y = x⁻¹y⁻¹xy`, and in `Engel` the number of commutators is chosen after `x` and `y`. So no bound is assumed, as in the question.
- `LN` is local nilpotence, tested on every finite subset of `⟨X⟩`.
- `Hyper` is not the usual definition, and the route gives its own argument. I checked it. From `Hyper` to hypercentral: let `J` be the last term of the upper central series, continued transfinitely. If `J` were proper, `Hyper` would give `x` outside `J` with all commutators in `J`, so the series would grow again. Conversely, let `J` be a proper subgroup and take the first term `Z_(β+1)` that is not contained in `J`. An element `x` of it outside `J` has all its commutators in `Z_β ≤ J`, and so it normalizes `J`.
- For the first direction the series must be continued transfinitely. The route says "the union of the upper central series", which has to be read in this way.
- The statement on left Engel elements and the reference to A. Abdollahi are in the written part only. The page says so.

Number and asker agree with the Notebook; credits, commits, dates and the list of checks agree with the project's own files. The year on the page is that of the Notebook's edition with this number (14: 1999, 15: 2002, 16: 2006), from memory. The page says that the result is not refereed and that we did not run the proof.

**nil-1, 16 December 2026, 12:01.** After this review the page got the paragraph "Earlier work, by their record." I compared it with the parts "Prior work" and "Credits" of their README and of the record page, and with the places in the sketch that name the same people. I did not read the older papers. It is right. Two more places changed. The page now says that nothing in the statement goes beyond the question, because the question itself mentions "hypercentral"; this is right. The route no longer has the words "the union of the upper central series" that the review above quotes. It now says "the last term of the upper central series, continued transfinitely", and for the converse it takes `x` outside `J` in the first term that is not contained in `J`. That is the argument of the review above: a limit term is a union, so the first such term is a successor, and the commutators of `x` lie in the term before it, which is contained in `J`. The verdict stays.
