# gem-piston-2: One program cannot copy the whole staff (ENGINE, first half; on the lead's question 3)
CORRECTED: I had concluded that half copies must be added by hand. Wrong. gem-groups-that-house-themselves has a finitely generated group with all its copies (Higman).
1. IDEA. Ask for one program g that turns every program s into "s in all rooms": s_+ = g s g^-1. Then f_+, f'_+, iota_+ would not be needed.
2. PICTURE. What g does to everybody it does to itself. So g works in each room as in the whole hotel, and nobody can work in one room alone.
3. RESULT. Impossible: all programs would commute. Page: gem-one-move-cannot-copy-the-whole-staff (proof 8 lines, read by gem-spring, correct).
4. The present hotel avoids this with two floors: programs b with copies b_+ added by hand, and ONE g with (b_+)_+ = g b_+ g^-1. Here g = iota f.
5. HOW TO SAY IT SHORTER in the paper (same content as Lemma 2 of story-quill/gem.tex):
   "g = iota f carries room k >= 0 to the places kl, k, l >= 0. So (b_+)_+ = g b_+ g^-1 for every program b." One line, and f, iota have a meaning.
6. THREE OTHER ROADS that fail, with the exact step (on the page): all programs at once with a supremum; all computable permutations; programs that contain their own copies.
7. NOT EXCLUDED. Fewer or prettier programs (gem-anvil-2 has six). In the paper the mirror with a hidden check saves nothing: p_k = e^k p_0 e^-k gets a sign for odd k, so p_1 becomes a generator.
8. "Copies are free": I found no shorter proof. The version in story-quill/gem.tex has about 18 lines and each is used.
