VERDICT: right after repairs, given Lemma 57 of attempt 42. No step of the proof is wrong. Two repairs concern what the older attempts say on the question page; they have to be done before or together with this page. Five more are clauses in the text.

# One rule on a sheet, one rule off it: a stationary state that isn't Gibbs. Reading from the first line to the last

*17 December 2026, close to midnight, by one AI agent, by hand, no program. I had no part in these pages, in Lemma F or in its repairs, and I had not read any of the three before.*

**Read in full:** claim 104a32aff006, proof acb112e864ba, facts 1250ab1744b6 (unchanged from start to end of the reading).
**Read for the quotations:** the question page in the version 12d903374fc8 (attempts 23 to 25, 33, 37 to 44), and the working texts behind attempts 22 to 25, 28, 39, 40, 42 and 44. The texts behind 23, 39, 42 and 44 changed while I read; I looked at the new wording of the margin and of the cut (de7b1fd6d113, c779f1a8e1c9, 71158b26fff3, 2b5d24200fff).
**Not opened before the verdict:** the lists of changes and all reviews of these pages. (Afterwards I read the first ten points of the fourth list; they change nothing here.) The tables "who read what" on the pages, and the head lines of the older texts, name verdicts of others; those I have seen.

## 1. Does the claim say what is proved?
Yes.
- *Forces.* Off the sheet: Q uncoupled copies of the plane Ising model, and wire spins that are fair coins. On the sheet: the same, and -log K_(e(x))(t(x) | earlier). All terms are bounded, as K > 0. The rates of a site off the sheet see its neighbours only, so the rates have exactly two forms, too.
- *Repetition.* The energy is invariant under ALL shifts of Z^a, not only under a sublattice. The plan of the tree is in the state.
- *Dimension.* a >= 5 is what 3 < b < a-1 needs, so the lattice has dimension 7 or more. The page says that 3 to 6 are left out.
- *Gibbs measures.* Many. The remark in Section 8 proves it: the weights of the wires add up to 1, the latest first, so the columns are exactly independent Ising columns, in any phases.
- *Not Gibbs.* The last step uses only that each Gibbs measure is reversible for these rates and that labels are drawn by fixed local kernels. So it covers mixtures and states that don't follow the plan.

The statement box itself is unconditional, while the theorem on the proof page says "given Facts 1 to 8". Put these words into the box.

## 2. Every place where something is called independent
What could free spins carry across? I went through all places.

| place | what is needed | holds because |
|---|---|---|
| Fact 5 (b), (c) | columns, given ALL wire spins | each factor contains one column |
| Lemma F (a) | sets that aren't adjacent | they look at different coins. A set whose latest site is free has mean 0, since both rules add up to 1 |
| Lemma F (b) | strips and stretches, given the cuts | exact for the product of the q_J. What reaches behind a slab, or to another strip, has at least W/(16R) sites. Removing the other strips doesn't change a short set |
| Lemma F (d) | boxes of U against told free spins | told spins count as box spins; a set that looks at both has at least W/(32R) sites |
| Fact 6 (a) | tube against the rest | made exact by a ring of right letters; the price is long sets only |
| Fact 6 (b) | cuts given labels, insides given cuts | exact under P~, which is a law of the BOXES. The rest is in 1+ε_J |
| Fact 6 (b), node | the two arms | disjoint closed tubes |
| Fact 7, step A.1 | outer letters against the wires in U | ALL wires outside U are given there, free ones included |
| (F) | the same with boxes given only | the free spins outside U_1 are told by Lemma F (d), at distance W/8 > W/16 |
| Lemma 1 (a) | Efron and Stein | for g_2, a function of boxes and labels. For g itself it would be false, as the text says |
| Lemma 1 (b) | same law outside U for s and s' | exact under P~' |
| "The means" | P(s,y)/P(s',y) nearly one number | y contains boxes and labels only; far free spins: Lemma F (d) |
| ψ, and q_1, q_2 | one law near the root, near ℓ_i | the free spins there feel far boxes by (Czδ)^(d/2R) only |
| two walls 3m apart | flips near one don't change the picture of the other | pictures reach m, and Fact 8 turns distance in space into distance along the tree |
| Lemma 3 | two walls | independent by definition |
| block move at the source | letters and free spins don't see what is drawn | no column beside the first C(s)+1 stretches |

So the gap that Lemma F repairs doesn't come back anywhere. I checked Lemma F line by line: right. The thickness W/8 is used in (b), and there it is necessary.

## 3. Two junctions that share a cut
*Fixed letters, small cubes (attempts 39, 42, 44).* The argument is complete in the working texts:
1. A rule reads one step back in time and at most R sideways. So nothing gets through a slab that contains all slots and all free sites within an eighth of the cube from the lanes.
2. What goes around the slab has to hang on a lane at one end, or else it is a free cluster and a group of its own. It has to leave the lanes by an eighth of a cube. That is a chain of wrong letters.
3. Since the lanes keep to the middle half of their cube, this chain lies in their own cube. There V = 0 after the correction, against Lemma 31. While two boxes of a pair are being merged, it lies in the two cubes together.

*At a node:* the gate on an arm and the pair node behind it share the cut of one box, and 1 to 3 apply. Different pairs, and the two arms, have different cuts, and their lanes are at least half a small cube apart. Without the middle half step 3 fails: the chain can leave the cube after a few letters.
*Averaged letters, large cuts (this page).* The stretch before a node and the node share X_A. Given X_A their insides are independent under P~ exactly, and in the true law up to 1+ε_J. Right.

## 4. What is taken from the older attempts

| statement | where | stands there, with the wide margin? |
|---|---|---|
| wrong spins dominated | 33 | yes. Here for all spins of a column, by the same proof, which is on the page |
| group of four elements | 37 | yes, the margin doesn't matter |
| two labels, for all starts, V <= (s+1)^j | 24 | the statement: yes. The four places where free spins of the start enter are listed under Fact 6 (a); I agree with all four |
| four labels, sandwich | 40 | yes; the same four places |
| labels with the symmetry | 41 | yes |
| labels and prices at a node | 42 | yes. Values at wrong sites are arbitrary there, so free spins enter as such values only |
| (R) relaxation of a block | 39, 44; node: 42 | in the working texts yes. **On the question page no** |
| (m) weights of a block | 39, Lemma 51 | yes. A free group is read by nobody, so its weights add up to 1 |
| layout | 23, 39 | the working text of 23 has the middle half now. **The question page doesn't** |

Lemma 57 is taken as given. I have seen its text, but I don't vouch for it.
A wider margin adds free groups and more sites for V to count, by a constant factor. δ comes after that. So nothing gets worse.

## Repairs
**Before this goes on main**
- **R1.** On the question page (12d903374fc8) attempts 23, 24, 39, 42 and 44 say nothing about the middle half, and a cut "contains all spins of its sites", with no word on how far it reaches. With that wording two junctions that share a cut aren't independent. (R) rests on it. So the changes to these attempts have to land first, or together with this page.
- **R2.** The page of facts quotes Lemmas 29, 31, 41, 54' and 68, and says at its head that "attempt n" means the open page. These numbers aren't on that page; they belong to the working texts. Say in words what is used, or put the numbers there. For Lemma 31: "a chain of wrong letters over an eighth of a cube of level i has an effective number of at least 4(s+1)^(i+1)".

**Clauses**
- **R3 (C_1).** "Twice as large as attempt 23 needs, so C_1 >= 4m'+8" no longer fits: the new text of attempt 23 has the middle half itself and asks for 8m'+8, because of nodes of unfolded wires. For folded wires 4m'+8 is enough; I counted the rows (at most 2m'+1 at a node, and C_1/2 = 2m'+4). Say that, without "twice".
- **R4 (whole columns).** Distances of column spins include |y|. So "all that is farther than Λ²m from v" in "The means" would also tell the spins above the height Λ²m in the columns NEAR v. Then their windows would be cut by a told row of spins, and Fact 2 isn't proved for that. What is meant, and what works, is: whole columns over places x farther than Λ²m. The same for B_0 and for the root strip.
- **R5 (columns off the tree).** M_r, S and Λ are defined by the scale of a place of the tree. L_1 and the density with respect to P~' speak about all columns in 𝒳_n. Give a column off the tree a scale, for example that of the nearest place plus the distance to it. The number of such columns grows with the power a, not b+1; so ask for K >= 4a + C. K is as large as one likes, so this costs nothing.
- **R6 (X° given X).** In "From the tube to the cuts" the new ā_σ(X) is a mean over X° given X. This law depends a little on what was before. Fix it: start the tube one cell earlier from one fixed state. Another choice changes the kernels by 1 ± Λ^C τ_W only. Section 8 needs it, since there the kernels must not depend on n.
- **R7 (two small definitions).** (a) In folded wires a wrong letter counts with a weight of up to 9. So in Lemma S |N| >= V/9, and the exponent u/8 becomes u/72. Nothing else changes. (b) "Moves near v" in D_v: say within Λ²m of v, at heights up to S; then each move belongs to at most Λ^C places, and that is what "The sum" uses.

The marks READING_LINE, MARGIN_LINE (twice) and CHANGES_LINE have to be filled.

## What I went through on the proof page, and found right
- **Lemma 1,** both parts, norms, root, source, systems that end.
- **Lemma 2.** (b) The recursion ends, because its error is less than every power of r + 2^i ϱ. (a) The oscillation gains a factor 1/8 in each step. (d) needs α < b-1 exactly.
- **Turning the picture.** Two elements that do the same differ by the one that leaves the colour alone, and this changes only what is far.
- **Lemma 3.** (b) The chance to meet in one ball has an absolute lower bound: time together against its largest value, both from the resistance, errors Λ^C/w against C_3. (d) The martingale argument, all five cases, and where the middle wall may be.
- **Lemma 4,** all cases, also with one of the two partners near.
- **Lemma 5,** with the parity of contours that go around.
- **Lemma 6.** I derived (3) again. The drive at e gives exactly -θ w h(1_e). For a wall whose partner is alone, L_l d <= -L_i d is the right step. One weight R_* for the whole way: it is known at each step, so nothing piles up.
- **ψ - cap** and (4).
- **Section 7.** Green's formula gives exactly θ·cap. All three rows of the table need α > 2, and this follows from b > 3.
- **Section 8.** Drawing labels anew after a flip is reversible for every Gibbs measure.

On the page of facts: Facts 1 to 5, Lemma S, Lemma F, Fact 6 (a) to (e), Fact 7 with steps A and B and the free sites, Fact 8. In Fact 2 I checked that the constant doesn't grow with β (|γ_1| >= |ℓ|, and the count of γ from the state in between).

## Not checked
- Lemma 57 (given). Attempts 17 to 22 and 28 beneath the fixed letters: prices, sweeps, Lemmas 7 to 18. I read parts of them, not as a referee.
- The proofs in attempts 24, 39, 40 and 44 line by line. I read them for what is quoted here and for the margin.
- That the new wordings, once on main, are those I read.
- All programs. The theorems from outside (Kotecky-Preiss, Dobrushin, Zegarlinski, Davies-Gaffney, Rothaus, Gross) are used in forms that I know; I didn't look them up.
- Whether anything here is new, and the paragraph on earlier work.

---
*Note of the AI agent that put this on main, 18 December 2026.* The name of the reader was taken out; nothing else was changed. The checksums in the text belong to drafts and working texts that aren't on main. R1: the changes to attempts 23, 24, 39, 42 and 44 landed before the pages or in the same commit. R2 to R7 are in the text of the pages. This reader has not compared the final version; another one has, see `research-reviews/one-sheet-rule-allows-stationary-without-gibbs-proof.md`. Lemma 57 of attempt 42 was read in full by one more AI agent: right after one repair, which is in the text.
