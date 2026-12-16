---
rg: 2
id: bin-packing-lp-gap-is-unbounded
kind: claim
title: "In bin packing the best packing can need any number of bins more than the configuration linear program says (OpenAI)"
---
**ESTABLISHED (literature import)** by `bin-packing-lp-gap-is-unbounded-via-openai`. The theorem is due to
OpenAI, [*Additive hardness and unbounded configuration gaps in bin packing*](https://github.com/openai/math/tree/main/preprints/Additive-hardness-and-unbounded-configuration-gaps-in-bin-packing-September-24-2026), 24 September 2026.

**In plain words.** Things of different sizes are to be packed into as few boxes of size one as possible. A well-known linear program gives a lower bound. It was conjectured that one never needs more than one box above this bound, rounded up. This is false: the difference can be as large as one likes.

**Statement.** An instance is a finite list of rational sizes in `(0, 1]`. The program has two versions; both give weights `>= 0` to patterns and make the total weight as small as possible. In the first version a pattern is a set of items of total size at most one, and each item must be covered with total weight at least one. In the second version a pattern is a list of sizes with sum at most one, in which a size may be repeated, even more often than it occurs in the instance; if a size occurs `r` times in the instance, the patterns must contain it with total weight at least `r`, counted with repetitions. The second minimum is never larger than the first, and the conjecture in the history is about the second one.
1. For every integer `c >= 0` there is an instance for which this minimum is an integer `B`, in both versions, and every packing needs more than `B + c` boxes.
2. For every integer `c >= 0` it is NP-hard to tell instances that fit into `B` boxes from instances that do not fit into `B + c` boxes. So a deterministic polynomial-time algorithm that always uses at most a constant number of boxes more than necessary exists if and only if P = NP.

All sizes in these instances are larger than `1/6`.

**History, as told in the paper.** Marcotte had an instance in which one needs more boxes than the value of the linear program, rounded up. That one more box is always enough is the modified integer round-up conjecture, studied by Scheithauer and Terno; part 1 with `c = 1` refutes it. The question whether a constant number of extra boxes can be reached in polynomial time is in the book of Williamson and Shmoys. Karmarkar and Karp reached about `(log OPT)^2` extra boxes, Rothvoss `log OPT log log OPT`, and
Hoberg and Rothvoss `log OPT`, up to constants; the methods of the last two papers use random choices. Their bounds count from the value of the linear program, so the difference in part 1 grows at most like `log OPT`.

**What it gives us.** No page here depends on it yet.

**Not said.** How fast the gap grows with the size of the instance is not determined; the paper has no lower bound that matches the logarithm.
