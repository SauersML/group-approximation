VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: the definition of Markov type (formula (1)), the definition of superreflexive, Theorem 1.1 and the section "Context and result" in papers/156.txt; papers/lean-327.md. The definition on the page has the same quantifiers (finite set, stationary and
reversible, every `f`, every integer `t >= 1`, one constant). The page states an equivalence; the paper's Theorem 1.1 is one direction, and the introduction derives the other from Naor, Peres, Schramm and Sheffield with Pisier. The page and
the route say this openly, and the Lean page covers the equivalence. Naor's question, date, number and link agree.

"What it gives us": true for targets that are Banach spaces. As written, "it reaches exactly the superreflexive targets" could be read as a statement on all metric spaces, and that would be false: Markov type is defined for metric spaces,
and for instance trees have Markov type 2. "Other spaces" should likewise be "other Banach spaces". Repair 5 says this; it also uses the paper's own example (James: nonreflexive spaces of Rademacher type 2).

From memory, not from the source: the use of Markov type for the compression of amenable groups is usually credited to Austin, Naor and Peres as well as to Naor and Peres. The paper says nothing on compression, so this credit rests on
the page alone. Repair 6 is a suggestion, to be checked by whoever has the papers at hand.

Repairs asked for: number 5; suggestion: number 6.
Not checked: the proof; the literature on compression.
Weakest point: the sentence on "exactly the superreflexive targets".

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
