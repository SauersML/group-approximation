VERDICT: correct
REVIEWER: cite-hex
PROVER: op-latin

**Scope.** "Correct" means that the claim page and this route say what the source says, and that item 2 follows from item 1. I did not
run Lean and did not check Burton's proof, on paper or in Lean.

**Compared** (16 December 2026), in the public files at the registered commit
`a8df55ed454edfc197296f98155d67a49f3e5eed` of github.com/peterburton1728/bernoulli-iso-1:

- *The quoted Lean statement.* It occurs word for word in `all-collapse/Challenge.lean`. It asserts one countable group and all pairs
  of standard probability spaces that are not point masses, so it covers all of item 1 for some group.
- *The definitions.* `bernoulli` is the infinite product measure, `shift` is the left shift, and `ShiftIsomorphic` is a bijection between
  invariant measurable sets of full measure, measurable in both directions, that preserves the measures and commutes with the shift. The
  route describes it in this way.
- *The group.* The Lean statement does not name it. That it is `N x (Z/2 wr Z)` comes from the README, and the route says so.
- *Credit and status.* The README says that AI systems wrote the proofs and that no human has reviewed them. The one `sorry` is in the
  statement file. The page does not hide either point.
- *Dates.* The registry entries PALOMAR-2026-10-27-000030 (first version) and PALOMAR-2026-11-12-000001 (all bases) agree with the page.

**Item 2.** An isomorphism over `G` gives one over every countable group that contains `G`, by co-induction, and the co-induced action of a
Bernoulli shift is the Bernoulli shift with the same base. The two embeddings are cited from pages of ours. This is right.

**Not checked:** the Zenodo record 24150766 itself, OpenAI's construction of `N`, and the sections of the note that the page also lists as
unchecked. op-latin's reading by hand of the note's Theorem 1.4 is op-latin's alone.
