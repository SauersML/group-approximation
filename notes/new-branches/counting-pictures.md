# Counting pictures instead of comparing them

**The question.** A group is given by a few letters and rules. A *picture* of it consists of `d` dots and, for each letter, one
arrow from every dot, so that each letter permutes the dots. The picture is *exact* if every rule holds at every dot, and an
*almost picture* if the rules fail only at a small share of the dots. Can every almost picture be repaired by moving a few
arrows, perhaps after adding a few dots?

If yes, the group is called flexibly stable. The usual way is to take an almost picture and look for an exact one close to it.
Here we do not look at any single picture. We count.

![Left: a cloud of almost pictures that a few discs around the exact pictures cannot cover. Right: clusters around exact pictures and one cluster without an exact picture](counting-pictures.svg)

**The idea.** Draw a small disc around every exact picture. If all almost pictures can be repaired, the discs cover them. A disc
contains few pictures. So there cannot be many more almost pictures than exact ones. If there are, some almost picture is far from
every exact one, and we know this without having seen it. (The drawing is a sketch, not data.)

**The right ruler.** Renaming the dots turns one picture into up to `d! = 1 * 2 * ... * d` pictures. So we measure in powers of `d!`.
Write the number of almost pictures as `(d!)^(1 + b)` and the number of exact ones as `(d!)^(1 + t)`, for large `d`. The numbers `b`
and `t` belong to the group. They say how much freedom is left after renaming.

**An example to check by hand.** For the group of two commuting letters an exact picture is a pair of commuting permutations. There
are `d!` times `p(d)` such pairs, where `p(d)` is the number of ways to write `d` as a sum: 4 for `d = 2`, 18 for `d = 3`, 120 for
`d = 4`. As `p(d)` is tiny compared with `d!`, we get `t = 0`: no freedom apart from renaming.

## The table

| Group | almost: b | exact: t | Can every almost picture be repaired? |
|---|---|---|---|
| free group on n letters | n - 1 | n - 1 | yes, there are no rules |
| two commuting letters, Z^2 | 0 | 0 | yes |
| BS(1,2), one letter doubles the other | 0 | 0 | yes |
| surface with g >= 2 holes | 2g - 2 | 2g - 2 | yes |
| infinite amenable group without finite quotients | 0 | -1 | **no, and the count shows it** |
| some products of alternating groups | at least 1 | at most 0 | **no, and the count shows it** |
| SL_3(Z), whole number matrices | 0 | 0 | not known; without extra dots: no |
| two free letters and a third that commutes with both | 1 | 1 | **no, but the count is silent** |

Proofs and sources: [the table](../../research/action-densities-of-well-known-groups.md),
[the alternating groups](../../research/alternating-products-more-almost-actions-than-true.md).

## What is proved

1. **The count is a test.** If a group is flexibly stable, then `b = t`
   ([statement](../../research/almost-action-density-bounds-permutation-stability.md)).
2. **The total count can be blinded.** Add enough free letters that commute with the group, and the two totals agree, whatever the
   group was. So one should count only pictures with the same local views, that is, with nearly the same share of dots at which each
   word returns to its start. This finer count is still a test, and it is not blinded in this way
   ([statement](../../research/total-action-counts-can-hide-instability.md)).
3. **For amenable groups the finest count decides.** Equal numbers for every possible mixture of local views are then the same as
   stability. This is a translation of a theorem of Becker, Lubotzky and Thom.
4. **In general it does not decide.** For SL_3(Z) the numbers agree for every mixture of local views. Still some almost pictures
   cannot be repaired without adding dots. For the last row of the table, extra dots do not help either: there the numbers agree
   among the pictures in which no word returns without a reason, and yet some of these cannot be repaired, by a theorem of Ioana. That SL_3(Z) shows the limits of local views was remarked by Becker,
   Lubotzky and Thom
   ([statements for 3 and 4](../../research/equal-action-counts-do-not-give-stability.md)).

**Why it can be silent.** The ruler `d!` measures freedom: how many choices there are per dot. When the rules leave no freedom, all
kinds of pictures come in about the same number, the good and the bad. Then the count notices only one thing: that there are no
exact pictures with the given local views at all.

## Open

- Is there a group with equal numbers for every mixture of local views that is not *flexibly* stable?
- Is `b` always at least the first L2-Betti number of an infinite group? This is known for some classes
  ([statement](../../research/free-by-cyclic-groups-have-many-almost-actions.md)).
- Is there a finer ruler, for instance powers of `2^d`, that still sees something when `d!` sees nothing?

**What it does not do.** It says nothing about whether every group has almost pictures at all (soficity). All statements were read
by independent AI agents only; nothing is formalised.
