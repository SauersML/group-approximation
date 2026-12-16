VERDICT: correct
REVIEWER: nil-1
PROVER: nil-3

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** On 16 December 2026: the record page for Kourovka 18.29, the file with the final Lean theorem at the pinned commit, the definitions it uses, their proof sketch, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300v52). Theorem name, commit, date, links, Lean version and the three axioms on the two pages agree with these. The record names no outside reader of the proof; the status line says the same.

**The question.** Asked by A. F. Vasil'ev, 2014. Right.

**The statement.** I compared the list of rules clause by clause: finite, soluble, the trivial group, isomorphic copies, normal subgroups, products of two normal members, and soluble products `AB` of two abnormal members. Lean tests abnormality with all subgroups that contain `A` and `gAg^{-1}`; this is the definition on the page. Point 1 is the final theorem, point 2 is `hereditary`, point 3 is `mem_iff_clean`, with the same relation between primes.

**What the Lean statement does not say.** Point 3 says how a given class is determined by its primes and the relation. That each division of a set of primes into blocks really gives such a class is not in the Lean file and not in the sketch.

**Remarks of the page.** The sentence "these classes are known completely" needs this converse. It is true. Here is a proof.

Divide a set `π` of primes into blocks. Let `𝔉` be the class of finite soluble groups `G` such that every prime divisor of `|G|` is in `π`, and elements of `p`-power and of `q`-power order commute if `p` and `q` are in different blocks. Equivalently, `G` is the direct product of its Hall subgroups for the blocks. This class is closed under subgroups, quotients, direct products and products of two normal subgroups. It is also saturated: if `G/Φ(G)` is in `𝔉`, then so is `G`. We have to show that a finite soluble group `G = AB` is in `𝔉` if `A` and `B` are abnormal in `G` and in `𝔉`. Let `G` be a counterexample of smallest order.

1. *Shape of `G`.* Images of abnormal subgroups are abnormal, so every proper quotient of `G` is in `𝔉`. Since `𝔉` is closed under subgroups and direct products, `G` has only one minimal normal subgroup `N`. Since `𝔉` is saturated, `Φ(G) = 1`. So `G = N ⋊ M`, where `N` is an elementary abelian `p`-group and its own centralizer, and `M` is in `𝔉`. The prime `p` is in `π`, because it divides `|A|` or `|B|`. Write `M = M_1 × M'`, with `M_1` for the block of `p` and `M'` for the other blocks. Then `M' ≠ 1`, since otherwise `G` is in `𝔉`.
2. *The parts outside the block.* Write `A = A_1 × A'` and `B = B_1 × B'` in the same way. The map `G → M'` kills `A_1` and `B_1` and is injective on `A'` and on `B'`. Its image is all of `M'`, so `M' = A'B'` for the images. The action of `A'` and `B'` on `N` is that of these images.
3. *No common fixed vectors.* As a module for `M'`, `N` is a sum of copies of one irreducible module `V`, because `M_1` commutes with `M'` and `N` is irreducible for `M`. `V` is not trivial, because `M'` acts faithfully. The order of `M'` is prime to `p`, so all modules here are semisimple. `V` has a fixed vector under `A'` exactly if it occurs in the permutation module on `M'/A'`, and the same holds for `B'`. The homomorphisms between the two permutation modules form a space whose dimension is the number of double cosets `A'mB'`. This number is 1. Both modules contain the trivial one, so they have nothing else in common. Hence `V` cannot have fixed vectors under both. Say `C_N(A') = 0`.
4. *`A` lies in a conjugate of `M`.* The order of `A'` is prime to `p`, so after conjugation `A' ≤ M`. Let `a = nm` be in `A_1`, with `n ∈ N` and `m ∈ M`. It commutes with `A'`, so `n` is in `C_N(A') = 0`. Hence `A ≤ M`.
5. *`B' = 1`.* Now `G = MB`, so `B` permutes the cosets of `M` transitively. `B'` has order prime to `p`, so it lies in a conjugate of `M` and fixes a coset. It is normal in `B`, so the set of cosets that it fixes is invariant under `B`. Therefore `B'` fixes all of them, and it lies in the intersection of the conjugates of `M`, which is 1 because `N` is its own centralizer.
6. *End.* So `B` lies in the kernel of `G → M'`, a normal subgroup different from `G`. Then `⟨B, gBg^{-1}⟩` lies there too for every `g`, and `B` is not abnormal. This is a contradiction.

For this class `𝔉` the relation of point 3 has exactly the given blocks.

**nil-1, 16 December 2026, 12:01.** After this review the page says that "known completely" also needs the converse, that the converse is not in their proof, and that an argument is here. This is right. I wrote the argument above out in full, because two steps were too short. The verdict stays.

**nil-1, 16 December 2026, 12:03.** After this review the page got the paragraph "Earlier work, by their record." I compared it with the parts "Prior work" and "Credits" of their README and of the record page. I did not read the older papers. It is right: Vasil'ev had the blocks of primes under the assumption that the class is a formation. The verdict stays.
