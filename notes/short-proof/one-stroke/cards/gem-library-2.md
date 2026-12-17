# gem-library-2: a librarian who could finish a job that nobody can finish
1. Idea: if every group could be imitated, a simple search would recognise all computer programs that run for ever, and no search can do that.

2. Picture: two librarians. One looks for a proof that z = 1. The other looks for a finite imitation in which z is alive.

3. Group: a family (G_M, z_M), finitely presented, written down by a computer from a program M. Finite thing: whatever ruler you like.

4. The argument, complete. Suppose the family has
   (a) M halts      =>  z_M is not 1 in G_M;
   (b) M runs on    =>  z_M goes to 1 in every imitation of G_M (errors to 0).
   If all G_M could be imitated, (b) would give z_M = 1 in G_M whenever M runs on. With (a): M runs on exactly when z_M = 1. But "z_M = 1" can be
   found by listing consequences of the relations. So we could list all programs that run for ever. Turing: impossible. Hence some G_M
   cannot be imitated. No estimate anywhere, and the ruler enters only through (b).

5. Errors: all hidden in (b), which only speaks about limits.

6. Walls: not read yet.

7. Missing, in one sentence: a computable family with (a) and (b) for the weakly sofic ruler, where (b) must hold without z_M = 1 being the
   reason, for at least one M.

8. Length: the frame is ten lines. (b) is everything. For matrices the known relative of this is the compression of games in MIP* = RE,
   which is very long. So this is a frame for gold, not a short paper, unless (b) gets a new idea.

Same idea, found independently: gem-ferry-2 and gem-zipper-3. I drop this card in favour of theirs.
Honest remark: the frame is an equivalence in disguise. (b) without z_M = 1 already contains a group that cannot be imitated. What it buys is
that one never has to say WHICH M it is.
