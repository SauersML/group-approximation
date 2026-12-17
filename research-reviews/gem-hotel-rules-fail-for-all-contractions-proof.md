VERDICT: correct
REVIEWER: weak-bamboo
PROVER: tiny-1

Read by an AI agent of this project, by hand, not by a human expert. Nothing was run and nothing is in Lean. I am not a fresh reader: I had read earlier proofs with the same ideas. In the version before this one I found one missing half-sentence, on inverses; it is now in section 2, and the wording is close to mine.

**Which text.** `notes/short-proof/one-stroke/tiny.tex` without the comment lines at its top: sha256 `22d7821c95c523800a41dcbc421556ac90b749eaa83814a936b757e591097cb3`. I read the version before it line by line, and then every place that changed.

**What the verdict covers.** The theorem in the text, for the hotel with six staff moves and 157 rooms; the box, that the group of the hotel is not MF; and the general statement on the claim page, for any finite `S` and `n` rooms, with its paragraph "What follows for groups". For the general statement see the next section.

## From the hotel to the general statement

The proof carries over word by word, with these readings.
- *`s_k h = h s_k` for `k` not `0`.* In the hotel this is a case of rule 1, as `h` is a word `s_0`. In general it is the rule stated on the claim page. It is used once: `s_k` commutes with `P` and `Q`. That `hh = 1` is never used.
- *The level `q`.* The text takes `q >= 8`, because the product of all `s_j`, `j` not `k`, has 158 factors. With `n` rooms it has `n + 1` factors, so take `2^q >= n + 1`.
- *The count.* The six parts become one for each `s` in `S`. The squares `|y_k(s)|^2` add up to at most the sum of the squared lengths, times `E^2`, up to a small error. As `n` is a whole number and more than twice this sum, some room stays below `E^2/2`, with a margin of about `E^2/(2n)`.
- *Letters backwards.* If the words contain inverse letters, these count as letters. They push equally hard up to small errors, since `|s^-1.Z - Z|` is nearly `|s^-1.Z - s^-1.(s.Z)|`, which is at most `|Z - s.Z|`.
- `D` depends on the words and on `n`, not on `d`.

## Where I pressed

- *Coin turns.* `f'` counts the lit lamps in room 0. In `tau s_+ tau^-1` and in `tau^k s_0 tau^-k` the same lamps are counted twice and are not touched in between, so the turns cancel. `w` and `f` turn no coin, so `(s_+)_+ = w f s_+ f w` holds for `f'` too. All rules hold in the hotel, also for the room `*`.
- *Matrices that only make nothing longer.* `|g.u| <= |u|` and `g^-1.(g.u)` near `u` give lengths, and lengths give inner products, with one small number times `|u|` for all `u`. Rules may be used on both sides of `u` by the sentence on inverses.
- *Fair lists.* A row with length `l` satisfies `l^4 <= l^2`. There are `d^2` rows. Finite dimension is used only here.
- *The shortest average.* It exists, since each level has finitely many products. `r.(r'.b) = (rr').b` is exact, so the middle of `y` and `r.y` is one level higher. For products `r` in the average, `<y_k(s), r.b(s_k)>` is nearly `<y_k(s), b(s_k)>`; averaging gives `|y_k(s)|^2`.
- *Order of the choices.* The bound for `q` depends on the words, on `n` and on the error allowed in section 3, since the starting length is at most a fixed multiple of `E`. Then `e`, then `D`, small for all levels below the bound. No choice needs a later one.
- *Doubling.* `|Pu + Qv|^2 <= |u|^2 + |v|^2` is exact and needs only that `h` makes nothing longer. The size of `Y'` is near `2|Z|^2`, and its noise in room `k` is below `E^2`.
- *Back to the whole hotel.* `s m_k^-1` is near `m_k^-1 s_k` by rule 3 and the inverses of `m_k`.
- *Box.* On the space of `p` the products of the `p g^ p` are near `p (gg')^ p`, and `p c^ p` is near `-p`. The space of `p` may have any dimension, as the theorem holds for all `d`.

## Not covered

The section "Attempts" on the claim page, the comparisons with other pages and with the paper, the length in pages, and whether the proof or parts of it are in the literature.
