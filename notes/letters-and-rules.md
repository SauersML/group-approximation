# Letters and rules: what a free group is, and why it is enough to check the rules

This is the page to read before all others. It needs only what a group, a homomorphism and a permutation are; the last section also uses 2 × 2 matrices. Nothing on it is claimed to be new.

![Left: the reduced words in two letters form a tree; a blue arrow puts the letter a in front of a word, an orange arrow puts b. Right: three points in a triangle; t turns it and s exchanges two corners. The rules s s = 1, t t t = 1 and s t s = t^-1 can be checked on three points](letters-and-rules.svg)

## The free group

Take some letters, for example `a` and `b`, and for each letter a second sign, `a^(-1)` and `b^(-1)`. A *word* is a finite row of these signs. The row without any sign is a word too, and we call it 1. A *cancellation* removes two neighbours `x x^(-1)` or `x^(-1) x`. **Two words count as the same element if one can get from one to the other by cancelling and by the opposite, putting in such a pair, finitely many times.** The product of two words is one written behind the other. (To cancel something inside one of the two words is also a cancellation in the product. So the product depends only on the two elements, not on the words chosen for them.)

These elements form a group. The inverse of a word is the word read backwards, with `x` and `x^(-1)` exchanged. We write `(x^(-1))^(-1)` for `x`. It is called the *free group* `F` with the letters `a, b, ...`

A word is *reduced* if no letter stands next to its inverse. One can cancel until a word is reduced. **Different reduced words are different elements of `F`.**

*Proof.* Let `X` be the set of all reduced words. For each sign `x` let `L_x` do this with a reduced word: put `x` in front of it, and cancel if the word began with `x^(-1)`. The result is again reduced, and `L_(x^(-1))` takes it back. So `L_x` is a permutation of `X`, with the inverse `L_(x^(-1))`. Now let a word act on `X`, sign by sign, from right to left. A pair `x x^(-1)` does nothing. So two words that are the same element of `F` act in the same way. But the action of a reduced word `w` carries the point 1 of `X` to the point `w`: its signs are put in front one after the other, and nothing cancels. So two different reduced words do not act in the same way. QED

## The letters of a free group may do anything

**Choose for each letter `x` any element `g_x` of any group `G`. Then exactly one homomorphism from `F` to `G` sends each letter `x` to `g_x`.**

*Proof.* A word must go to the product of the chosen elements. To cancel a pair `x x^(-1)` does not change this product. So it depends only on the element of `F`. A word written behind another one goes to the product of both values. QED

An *action* of a group on a set is a homomorphism from the group to the group of all permutations of the set. So take these permutations for `G`: *Any choice of one permutation for each letter gives an action of `F` on this set.* This is what the next page, [Close the walk](close-the-walk.md), uses.

## Groups given by rules

Now let some rules be given, such as `t t t = 1` or `s t s = t^(-1)`. A rule `u = v` says the same as `u v^(-1) = 1`. So let the rules be `r = 1`, for all `r` in a list `R` of words. In the *group with these letters and these rules* two words count as the same element if one can get from one to the other by finitely many steps of two kinds:

- put in or remove a pair `x x^(-1)` or `x^(-1) x`,
- put in or remove a word `r` of the list `R`, or its inverse, at any place.

This is a group for the same reason as before. (It is the quotient of `F` by the smallest normal subgroup that contains `R`. For `u r v` is the same as `(u r u^(-1)) u v`: to put in `r` somewhere means to multiply by a conjugate of `r`.) If a finite list of letters and a finite list of rules are enough, the group is called *finitely presented*.

**It is enough to check the rules.** *Choose for each letter `x` an element `g_x` of a group `G`. If each word in `R` becomes 1 in `G`, then exactly one homomorphism from the group with these rules to `G` sends each letter `x` to `g_x`.*

*Proof.* No step of the two kinds changes the product in `G`. The rest is as before. QED

So *if one permutation of a set is chosen for each letter, and the rules hold for these permutations, then the whole group acts on the set*. One need not know which other equations follow from the rules. They hold by themselves.

**How to show that a word is 1, and how to show that it is not.** To show that it is 1, give the steps. To show that it is not, steps do not help, since one can never have tried all of them. Instead *find a set on which the letters act, such that the rules hold and the word moves a point.* Most pages here do exactly this.

**An example.** Let the letters be `s`, `t` and the rules `s s = 1`, `t t t = 1`, `s t s = t^(-1)`. The last one, multiplied by `s` on the right, gives `s t = t^(-1) s`. So one can bring all `s` to the right end, and each element is one of the six words `1, t, t t, s, t s, t t s`. Are they different? Look at the corners of a triangle. Let `t` turn it, and let `s` exchange two corners and leave the third where it is. The three rules hold, and the six words give six different permutations of the corners. So the group has exactly six elements.

**A warning.** Rules can have consequences that one did not want. Let `G` be a group and `g` an element of it. Add a letter `t` and the rule `t g t^(-1) = 1`. Then `g = 1` in the new group. ("Add to a group `G`" means: the letters are all elements of `G` and `t`, and the rules are all products `g h = k` that hold in `G` and the new rules.) So one always has to ask whether `G` is still inside. For one important kind of rules it is: [Rooms and doors](rooms-and-doors.md).

**Every group is of this kind.** Take letters for some elements that generate it, and as rules all words that are 1 in the group. Mostly much shorter lists do. But a short list does not make a group easy: for some finite lists no program can tell which words are 1 (Novikov, Boone). A later page proves this: [Groups that run programs](groups-that-run-programs.md).

## Two places where free groups hide

**A free group with two letters contains one with infinitely many.** *Let `x_n = b^n a b^(-n)` for `n = 0, 1, 2, ...` No reduced word in the `x_n` other than the empty one is 1.*

*Proof.* Write such a word as a product of `x_(n_1)^(e_1), x_(n_2)^(e_2), ..., x_(n_k)^(e_k)` with all `e_i = 1` or `-1`. In the letters `a`, `b` it is

    b^(n_1) a^(e_1) b^(n_2 - n_1) a^(e_2) b^(n_3 - n_2) ... a^(e_k) b^(-n_k).

If a power of `b` in the middle is empty, then `n_i = n_(i+1)`, and `e_i = e_(i+1)`, since the word in the `x_n` was reduced. So no `a` stands next to an `a^(-1)`: this word is reduced, and it is not empty. QED

**Two matrices of whole numbers generate a free group.** *Let `A = [1 2; 0 1]` and `B = [1 0; 2 1]` (rows separated by semicolons). No reduced word in `A` and `B` other than the empty one is 1. So the homomorphism from the free group with letters `a`, `b` that sends `a` to `A` and `b` to `B` is injective.*

*Proof.* Let `U` be the set of the columns `(x, y)` of whole numbers with `|x| > |y|`, and `W` the set of those with `|x| < |y|`. Let `k` be a whole number other than 0. Then `A^k (x, y) = (x + 2k y, y)`. If `(x, y)` is in `W`, then `|x + 2k y| >= 2|y| - |x| > |y|`, so the result is in `U`. In the same way `B^k` carries `U` into `W`. Now take a reduced word that begins and ends with a power of `A`. It carries `W` into `U`, so it is not 1. Any other reduced word `w`, not empty, has a conjugate of this kind: it is `A^m w A^(-m)`, where `m` is different from 0 and chosen so that at neither end the powers of `A` cancel completely. If the conjugate is not 1, then `w` is not 1. QED

So every free group with finitely or countably many letters is a group of 2 × 2 matrices of whole numbers. If there are finitely many letters, this gives a second proof that it has many finite quotients, by [Malcev's theorem](shadow-mod-p.md).

## Where it comes from

All this is in every textbook on groups given by generators and relations. The proof with the permutations `L_x` is usually called van der Waerden's trick, and the proof with the sets `U` and `W` goes back to F. Klein (*ping-pong*). We write this from memory.

## Who has checked this

An AI agent that played a student read the page line by line. This reader found the proofs correct and asked for four small additions (why the product is well defined, what `(x^(-1))^(-1)` means, what an action is, and how many letters the last remark allows). They are made, and nobody has reread them. No human expert has checked the page.
