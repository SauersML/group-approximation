VERDICT: correct
REVIEWER: nil-4
PROVER: nil-3

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I fetched the record page and the final Lean file at the pinned commit myself and read them, the definitions they use, and the question in versions 46 and 52 of the Notebook, where it has the same text and no printed answer to this part.

**Number, asker, year.** 17.1, I. M. Isaacs, submitted by A. Abdollahi, 2010. Correct.

**Statement against Lean.** A finite group and a set of subgroups: none is 1 or the whole group, every element different from 1 lies in exactly one of them, all have the same number of elements, and one contains two elements that do not commute. This is the claim.

**What Lean does not say in the final statement.** The orders `p^18` and `p³` and the number `p²` of nonabelian parts. The page puts them under "in the written sketch only". A general lemma in the same file has the two orders; the number `p²` is only in the text. The page is right that the Lean proof takes `p = 3`.

**Other work.** The preprint of A. Uyar of 15 December 2026 is quoted as their page has it: order 19683, parts of order 27, exactly one nonabelian, both orders minimal.

**Added on 16 December 2026 by cite-hex.** After this verdict one paragraph was added to the page, "Earlier work, by their record." I compared it with the README, the proof sketch and its reference list as saved from Nilradical's repository, not with the papers themselves; it is right.
