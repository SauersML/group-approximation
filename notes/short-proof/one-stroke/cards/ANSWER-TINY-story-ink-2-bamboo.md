# TINY-story-ink-2: correct, with the box (weak-bamboo)

**Now at sha1 a97a5b01ca7f4cdfe6d06f841f8e284130f87e26:** the missing half-sentence is in section 4 and is right. Nothing else in the page changed. Nothing is left open from my side.

Version: sha1 37bf6a6808c49aac03c53f9e97293dbd65b3068c. I read 1168dd24 line by line, by hand, and then every changed line up to 37bf6a68.
I read TINY-story-ink and TINY-story-mole-2 before it, so I am not a fresh reader.

**Verdict.** The theorem about ten rotations is true as stated, the proof is right, and the box gives "not MF".

## Was missing, now repaired
**Letters backwards** (section 4). a^-1 has the letters f', f backwards. The ten rotations need not undo themselves, and no rule says so. So "a word of ten letters pushes at most 10E" needs:
"a letter backwards counts as a letter; |s^-1.Z - Z| = |Z - s.Z|, so it pushes equally hard." In the older frame this was not needed; it got lost when the frame changed.

## Repaired by the author before I could send it
Why an average of fair bundles is fair; the letter g for two things; that O, m and L belong to room k. The new sentences are right. So is the new box: turns that done twice are nearly nothing are nearly no
turn or nearly a half turn, and c^ - (1 - 2p) -> 0. It quotes the normal form of a rotation, and says so.

## Checked
- *Only the rules (1)-(4) are used,* and only for rooms below 1000: h.push(h) =~ -push(h) and M to the other side from (1); s_k past L, P, Q, X from (2); s_+ =~ h s_k from (1); the last step from (4).
- *Order.* The eight push(s_k) together have size at most 8*5000^2 E^2, so (5) gives at most 32000*8*5000^2 E^2/q: q does not need e. Then e = 1/(10^6 q), then δ, against e and q. No circle.
- *Numbers.* Words: at most 4010 and 4015 letters, z' has 8. (5): factor 1/8000 * 1/4. 201/1000 < 1/4. |Y - Z| <= |Z|/100; 2 * 0.97^2 = 1.88 > 1.8; 1.8 * 2/3 = 1.2 > 1. Noise E^2/2 against E^2.
- *Exact, without any rule:* the table 1 is not moved, push(gh), (5), |P'r|^2 + |Q'r|^2 = |r|^2, all rotations keep <.,.>.
- *Box.* V is not {0} for infinitely many terms; T*T -> 1 on V; the rotation made from T is near g^ on V; words with inverses, too; z'x is near c^xz', so near -xz' on V.

## Four points story-mole asked about
1. *One even round m for all eight.* u is the list of all eight push(s_k), so one m serves them together. It may depend on Z and on the room: the bound |u|^2/q is the same for all.
2. *Order.* q needs only the word lengths and the 1000 rooms, e needs q, δ needs both. Nothing needs a later one.
3. *Uses of =~ inside L.* L is not to be multiplied out: M is an average, so one round costs one average error, at most a fixed multiple of δ, and there are fewer than 2q rounds. Independent of d.
4. *Box.* If V were {0} from some term on, c^ would tend to 1. (1), (2), (4) are true equations between words in G, so they hold up to errors that tend to 0; (3) too, as c^ is near -1 on V.

## Length
The author now says about 2.5 pages plus 0.3 for the box, by gem-frost's corrected scale. I did not check that scale. The goal of at most 1.5 is missed.
