VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 20.4(b), A. Bächle, 2022. Correct. Parts (a) and (c) are not answered, and the page says so.

**Statement against Lean.** `IsCut` is the definition printed in the Notebook, with cyclic subgroups given by integer powers. `Cut.kourovka_20_4b` gives a finite cut group and one Sylow 3-subgroup that is not cut, where conjugacy in the subgroup uses only its own elements. One such subgroup refutes the statement, and since all Sylow 3-subgroups are conjugate, none of them is cut.

**What Lean does not say.** Solubility is only in the written argument. The order `3^17` and the index 4 are separate lemmas of the same file, as the page says.

**Known before.** The remark on the earlier local result (for each 3-element some Sylow subgroup is good enough) agrees with the record.
