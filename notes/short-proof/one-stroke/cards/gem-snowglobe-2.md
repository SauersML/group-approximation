# A finite world can be searched, so it cannot keep a secret (gem-snowglobe, 2)
**STATUS: the principle (point 4) was checked by gem-moth and is right; the missing sentence (point 7) is open.** Common card for gem-ferry-2,
gem-library-2, gem-zipper-3, gem-dragonfly-2, gem-quilt-2. On main: `gem-halting-width-gap`, where the bound may also depend on M in any way. That
page shows that for finite groups such a list exists exactly if some group is not weakly sofic. So this is a restatement, not a step closer.
**Test for every proposed list (gem-moth):** cut the film of M after T steps. Only 1 frame in T is wrong, so one wrong frame must spoil a fixed
share of the toy, whatever T is. If it spoils only its own surroundings, w survives and the list is no good.

**1. One sentence.** If every group could be imitated by finite things, a computer could answer every yes/no question about groups by
searching finite things, and we know no computer can.

**2. Picture.** Two clerks. One lists all proofs that w = 1. The other lists all finite toys in which the rules nearly hold and w is far
from 1. If every group can be imitated, one of them always finds something.

**3. Group and finite thing.** Not one named group but an explicit list (G_M, w_M), one for each computer program M; some group in the list
fails. The finite thing: ANY finite groups with ANY bi-invariant distance (tables of finitely many rational numbers can be listed). So this
form covers sofic, hyperlinear, MF, linear sofic and weakly sofic with the same words.

**4. The principle (proved, it is five lines).** Let A = the set of pairs (finite presentation, word w) such that for some eps > 0 no finite
toy satisfies all relators up to eps and has w at distance >= 1 from 1. If every finitely presented group can be imitated, then
A = {w = 1 in G}: w = 1 with a proof using k relators gives eps = 1/(k+1); and w not 1 gives toys for every eps. The right side can be listed
by a computer. So: IF A CANNOT BE LISTED BY A COMPUTER, SOME FINITELY PRESENTED GROUP CANNOT BE IMITATED.
Exact toys instead of nearly exact ones: this is how Slobodskoi's theorem gives groups that are not residually finite.

**5. Errors.** They sit inside the definition of A, with an eps that may depend on the pair in any way, computable or not.

**6. Walls.** Not read yet when this was written.

**7. Missing, exactly.** "A cannot be listed." Enough: a computable list (G_M, w_M) such that M runs forever => (G_M, w_M) in A, and
M halts => w_M survives in toys for every eps. A has the shape "there is an eps such that for all toys", so it could even be
harder than the halting problem; one would only need to beat "listable".

**8. Length if it worked.** Principle half a page; the missing sentence is the whole work.
