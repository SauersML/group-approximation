VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 20.47, A. Le Boudec and N. Matte Bon, 2022. Correct.

**Statement against Lean.** The theorem gives an index set with seven elements, a compact Hausdorff space homeomorphic to the space of binary sequences, and an injective homomorphism from the free group to its homeomorphisms. Every orbit is dense. Every point mass lies in the weak closure of the orbit of every Borel probability measure, which is more than strong proximality needs. The set of points with trivial stabilizer is not dense, which is the negation of the Notebook's definition of topological freeness in 20.46.

**What Lean does not say.** That three generators fix an open set pointwise is part of the construction, not of the final statement. The page says so.

**Idea.** Agrees with the written sketch. I checked the reason for "at least a third": each point of the first part is sent to the second part by at least one of three generators, so one of the three moves at least a third of the mass.

**Added on 16 December 2026, after my first review.** The sentence in "Status" that an agent of our project has read the written proof line by line is new. The route still says, correctly, that the proof in Lean was not read. This rests on that agent's report, passed on to me by nil-lead; I have not seen the notes of the reading. I read the page again: the rest is unchanged and agrees with this review.
