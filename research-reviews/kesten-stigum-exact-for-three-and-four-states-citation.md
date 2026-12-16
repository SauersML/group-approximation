VERDICT: correct
REVIEWER: cite-oa-3-reader-4
PROVER: cite-oa-3

- This verdict is about the two pages as they stood on 16 December 2026, 13:43:08.
- Compared with the model, the main theorem, the paragraph after it and the history in the introduction of the paper on four states, with the same parts of the paper on three states, with OpenAI's list (family 229) and with the Lean note. Exact: the channel for both numbers of states, 0 <= L <= 1 for four, -1/2 <= L <= 1 for three, regular trees with d >= 2 children, Poisson mean d > 0 and d > 1, no reconstruction at equality, the mean over all trees without conditioning on survival. The title is right.
- Checked by hand, the channel: L + (1 - L)/3 = (1 + 2L)/3, as in the paper on three states.
- Checked by hand, the consequence: L = -1/2 gives probability 0 for the same colour and 1/2 for each other one, so the states are a uniform random proper colouring, and d/4 > 1 means d > 4. The paper says the same.
- Status of the source: both papers say that they are computer assisted, the one on three states in its argument for negative L. The route says so.
- Lean: the note covers only reconstruction for three states above the threshold. The route is right.
- Credits: Kesten and Stigum (1966), Mezard and Montanari (2006), Sly (2011), Mossel, Sly and Sohn agree with the two papers, as do the two remarks on negative L with four states and on five or more states.
- Not checked: the proofs, the programs, the Lean files.
- Weakest point: the new direction rests on programs that were not run here.
