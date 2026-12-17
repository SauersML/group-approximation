# Line numbers of the manuscript in Lean comments (17 December 2026)

`scripts/check_manuscript_claims.py` refuses comments in Lean files that locate a passage of the paper by its line number, because the numbers go stale with every edit of the paper. On 17 December it reported 999 such places in 343 files.

`table.py` looks up what each of these numbers meant: it takes the commit that wrote the comment, the named lines of the paper as they were in that commit, and the row of the sentence census that has the same wording today. The comments are then changed by hand to the label or the wording. The program changes nothing itself.

Run it with the workflow "Calculate" (program `experiments/manuscript-line-numbers-2026-12-17/table.py`). It clones the repository with its history. The result is `table.tsv` in the artifact of the run.
