# PROOF-gem-cog: somebody is not clearly beaten, and yet his child beats him
STATUS: complete text for MF, hyperlinear and sofic, not compiled. Stands, say gem-axe (BREAK; all of it, both versions) and gem-puddle (all of version 1, then the new
lemma) and story-heron (all of version 2, every step derived again; cards/story-heron-5.md). By hand, no Lean. gem-axe has also read "Eight programs" and Sections 1 and 2 of short.tex, from which it starts: no gap. Review and route are on main (gem-child-beats-its-parents-proof). **Text: gem-cog/heart-cog.tex** (five short sections). It starts after
hotel, model and "Eight programs" (frame of story-quill/gem.tex; that section is in gem-spring/heart.tex) and ends with "G has no model".

**In words.** A family is a list of matrices; its members have generations, and late generations are cut into small pieces. Two families play: draw one member of
each, the later one wins. Nobody beats himself. Copy a little from everybody who beats you, in proportion to how badly:
what you copy plays a draw against itself, so your defeats shrink. Hence some family X is not clearly beaten. But X has a child: multiply two members, hang a switch on them or not, look at this from many rooms. A child is one
generation later than the later one of its two parents. So the child beats X. Contradiction.

**Gone against the versions with a fixed point:** Brouwer and Schauder, compact sets, "two families are the same if they have the same forms", continuity, the
slow number q (or averages that serve for all lists at once). The averages may be chosen AFTER X, because nothing has to depend continuously on X. So
gem-spring's exact lemma fits without a joint. Nothing is cited.
**Version 2 of the text:** the end of the lemma in step 2 is now story-lark's "copy from those who beat you" (least sum of squares) instead of a separating
plane. Version 1 is gem-cog/heart-cog-plane.tex; nothing else differs.
**Gone against PROOF-gem-piston:** one of the two switches, and the constants 2^j and 100. "Fine" is now: the generations >= k satisfy sum |<u,r>|^2 <= (1-h)^k |r|^2.
Two parents cost 2, one switch brings 2, and the 1-h that the filler y needs anyway is the price of the new generation. (That one switch is enough: PROOF-gem-lichen.)

**Steps.** 1. Families; *quiet* means E(X) <= eps, where eps -> 0 so slowly that the errors of the model divided by eps still go to 0.
2. Lemma "Somebody is not clearly beaten": at each term some quiet X has F(X,Z) <= h = 1/100 for all quiet Z. **Finite d is used here and only here.** Fix these X.
3. Limit of (gX - X)/eps, gem-spring's lemma, then finite averages L_i with sum |s_i L_i X - L_i X|^2 <= 201 eps^2.
4. The child X' is a family, and quiet: E(X')^2 <= 101 * 805 / 10^6 * eps^2 < eps^2.
5. F(X,X') >= 3/32 - 1/200 - 2h - 1/200 > 0.06 > h. Three of the four lists in the child are rows of three, therefore 3/32 and not 1/16.

**Numbers:** h = 1/100 and n = 10^6. **Whose is what:** child, two parents, rows from four to three: gem-piston. Exact copies are free: gem-spring. One switch: gem-lichen.
l = 5: gem-magpie. Step 2: story-lark-1 (5a, and 5b independently of me).
Mine: the order of the choices, so that no fixed point is needed, and "fine" without constants.

**Please attack in this order.**
1. Lemma "Somebody is not clearly beaten": the N_a depend on the term, X is an exact mixture of them, and h is lost only once, from N_a to a general Z.
2. The order: X at every term, then the subsequence, then q and L_i, then a late term. X' has to be quiet with the SAME eps.
3. "X' is a family": generation > k in V comes from a parent of generation >= k; the factor (1-h)^k and the adjoints.
4. The four lists in H and the bound 3/32.

**Length, measured:** 15300 characters without the hotel part, against 15000 for gem-spring/heart2.tex. So: equally long, one theorem less, NOT bronze.
