# When a half is like a third

The whole numbers contain the even numbers as a half, the multiples of 3 as a third, the multiples of 4 as a quarter, and so on. As groups all these parts are the same as the whole: multiply by 2, and the whole numbers become the even numbers.

There are other infinite groups that have exactly one half, one third, one quarter, one part for each number `n`. Seen through finite quotients they look exactly like the whole numbers. Call the parts `H_1` (the whole group), `H_2`, `H_3`, and so on. Must they also all be the same?

![Three rules for which parts are the same](when-a-half-is-like-a-third.svg)

## Only one law

> Suppose the half is the same group as the third. Then the half of the half is the same as the half of the third: `H_4` is the same as `H_6`. In general, if `H_m` and `H_n` are the same, so are `H_km` and `H_kn`. **This is the only law.** (Of course a rule must make sense: if `H_2` is like `H_3` and `H_3` is like `H_5`, then `H_2` is like `H_5`.) Every rule that obeys it is the rule of some infinite group with three generators.

So one may write down a rule first and then get a group for it. Some rules that obey the law:

- **The last digit.** There is an infinite group in which two parts are the same exactly if their numbers end in the same digit. `H_7` is the same as `H_17` and `H_27`, and not the same as `H_8`. The law holds, because the last digit of a product depends only on the last digits.
- **Counting prime factors.** There is a group in which `H_m` and `H_n` are the same exactly if `m` and `n` have equally many prime factors, counted with repetition (4 = 2 x 2 has two). Then `H_2`, `H_3`, `H_5`, `H_7` are the same, and `H_4`, `H_6`, `H_9`, `H_10` are the same. In this group no part `H_n` is the same as a smaller `H_m` inside it, and yet a half is the same as a third.
- **All parts, but not the whole.** There is a group whose proper parts are all the same as each other, but not the same as the whole.
- **Nothing.** There is a group in which no two parts are the same.

A rule that does not obey the law: "the half is the same as the third, and otherwise all parts are different". It would forget `H_4` and `H_6`.

## Why

Start with an infinite simple group `R`, a group without any smaller building blocks, and let one symmetry `s` of `R` act on it. The two together make a group with one part for each number: `H_n` consists of `R` and the powers of `s^n`. When are two parts the same? Exactly if some symmetry of `R` turns `s^m` into `s^n` or its inverse, up to symmetries that come from inside `R`. So everything depends on the symmetries of `R`.

Here a theorem of Minasyan (2009) does the hard work: every countable group is the group of symmetries (up to those from inside) of some simple group with two generators. So first write down a group in which `s^m` is turned into `s^n` whenever the rule says so, and nothing else happens. Then let Minasyan's theorem find the simple group for it. That nothing else happens is a classical lemma of Britton, and there the law is used.

## More answers of the same kind

- **Ratios.** Take two parts of finite index that are the same, and divide their indices. Which fractions can one get in one group? Always a set that is closed under multiplication and division, and each such set occurs. For example: exactly the powers of 3/2.
- **How often does a group contain itself?** Take all `n` for which the group has a copy of itself as a part of index `n`. This set contains 1 and is closed under multiplication, and for countable groups that is again the only law.

## Who could use it

- People who ask whether the size of a part can be read off from the part ("finite index rigidity"). It is true for non-elementary hyperbolic groups (Lazarovich). Here is what can happen when it fails: everything that the law allows.
- People who compare groups through their finite quotients. In the group of the last digit the ten different kinds of parts all have exactly the same finite quotients.

## Open

- Which sets of numbers `n` occur in the question "how often does a group contain itself", if the group has finitely many generators? For example, 1 and all even numbers?
- All groups here hide something from finite quotients. Which fractions occur for groups that hide nothing? Is there one with exactly the powers of 3/2?
- Which rules are possible for groups with finitely many generators and finitely many relations? A program must be able to list the pairs. Is that enough?

**Exact statements:** [isomorphic-finite-index-subgroups-any-pattern](../../research/isomorphic-finite-index-subgroups-any-pattern.md), with a [proof](../../research/isomorphic-finite-index-subgroups-any-pattern-proof.md).

**What was known.** The proof is short and puts known tools together: Minasyan's theorem, Britton's lemma, and a way to compare such groups that was used before by Arzhantseva, Lafont and Minasyan, by van Limbeek, and by Karshon, Lubotzky, McReynolds, Reid and Shusterman. Lazarovich asked in 2021 which groups have parts of different index that are the same. In a few web searches on 16 December 2026 we found neither these theorems nor an earlier answer. We read excerpts and single sections only, so this is not a claim of priority.

**Status.** Proved in this project in December 2026 and read by one AI referee. No human expert has checked it.
