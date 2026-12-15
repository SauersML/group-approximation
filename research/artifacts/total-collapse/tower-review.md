# Independent review: tower-two-gen

PASS for the graph claim `binary-subshift-elementary-groups-are-two-generated` as stated in HEAD. The graph asks for any pair, not necessarily orders 2 and 3. The order 45 proof does not rely on a numerical search or the heuristic pair obstructions in the graph.

* Infinite minimal implies every orbit is aperiodic. A finite cover by translates bounds all visit gaps in both directions. The cut works even at k=15, r=14. Returning to B on the last piece means hitting the original marker, so the union of piece bases has precisely the indicated return times, with no false boundaries. For q=0 only height 15 remains, and for q=e only height 16 remains (the specific 225 cut always leaves a short piece, but that is not used).
* v has both domain and range e. Corner conjugation acts on functions by the return homeomorphism. Observations in both time directions, with q specifying whether to ignore observation 15, determine the entire binary point. Compactness gives finite Boolean descriptions, including complements relative to e. For n negative use backward blocks; for n=0 take j=0. On each finite clopen return-history part the exponent is exactly n in the algebraic crossed product, not just equality of the induced transformations. Every monomial compresses as e f u^n e=(ef)(e u^n e).
* Evaluation identifies Hom(p_j R,p_i R) with p_i R p_j=p_i A p_j, multiplying in the displayed order. In an original cross-coordinate shear the coefficient is u^a x u^{-b}, for levels a,b and x=p_i x p_j. Distinct original coordinates ensure all the split pieces multiply to zero in either order. The spare regular-label commutator supplies same-coordinate shears. Negation is identity, so the swap is elementary. Zero extras contribute identities and no entries, and q=e still leaves three distinct labelled copies. The 45-cycle has exact order by nonzero regular summands; Y has nonzero seed.
* I enumerated the possible supports even with the full 25 cells occupied, with and without extras. The only N-to-M product path is (0,8,16), none in reverse, and none in N squared. Row and column extractions likewise have no reverse products; when A²=B²=BA=0 the commutator is 1+AB. The directed 16-step orbit has length 45. For extra coefficients x in qA, y in Aq, multiplication qx=x and yq=y gives both mixed directions; between distinct extras any z in qAq factors as z q. No centrality of q is needed.

## Separate order-three search

Replayed tower-cert.py: its 12-dimensional D and the 11 covectors check out. The earlier tower-y.py candidate with v=467 spans only the even parity hyperplane under the restricted vector moves, so rank 11 on covectors alone should not be used for a 12-dimensional basis argument. A separate search with the tower-search5.py loop broadened to 20000, excluding parity-preserving Y, found trial 10404 (Y columns 1,13,4,7,64,33,16,512,256,128,1024,2048; exponent 30, v=47, f=467), with 11 covectors and 12 reachable independent vectors. This is not needed.

For the actual tower-cert.py choice Y columns 43,8,14,2,64,32,16,512,256,128,1024,2048, there is a simpler certificate using ONLY S and Z after forming D. Z has columns 21,80,16,68,6,32,14,128,256 followed by identity. Provided the global Z is trivial off the first nine labels, D=(SZ)^30 is supported there and equals I+467 times covector 47. With 0=S, 1=Z, apply digits left-to-right, each step (x,b) -> (Jx,b J^{-1}). The following words fix vector 467 and carry 47 to eight independent forms, all on the first nine coordinates:

    empty 47
    010111100111 270
    011010011100 191
    011101110011 319
    01001101100111 367
    01001110110011 293
    11101011011100 461
    111001011100100 392

The words empty, 0, 1, 01, 11, 010, 011, 0100, 0110 carry 467 to the independent list 467,486,461,494,463,477,426,499,348. I checked independence by binary subset spans of sizes 256 and 512 respectively. Thus all forms annihilating the first vector occur by multiplication, then all forms annihilating each basis vector by conjugation. These include all elementary matrices in that basis, hence GL9(F2), supported on the first nine. The swap 7 with 9 then propagates via Y and S. This finite check alone does not verify any proposed global tail cancellation; that requires a separate argument.

## tower-full.py tail verification

Replayed tower-full.py, including the rank-eight certificate. The global tail cancellation also holds with arbitrary A entries. Write a_i,b_i,c_i for 3i,3i+1,3i+2. Ignoring the coefficient shears, the two factors of P outside the initial set {0,1,2,3,4,5,6,7,9} preserve triples (c_{i-1},b_i,a_{i+1}) for 3<=i<=39 (two adjacent transpositions), pair (c39,b40), singleton c40 and extras. Thus the product has order dividing 6 there. Group those triples by index i into sinks 5..15, sources 16..26, and neutral remainder; put extras in the middle. Each coefficient arrow c_j to c_i or its shifted arrow a_j to a_i goes from a source to a sink, since j±1 in 16..24 and i±1 in 5..13. Extra arrows connect c25 or a25 to extras and extras to c14 or a14. Thus P is block triangular; P^6-I drops one layer, but a bare three-layer argument only gives P^24. To sharpen, the pair and singleton are isolated and on the connected triples plus extras P^3-I drops one layer, so (P^3-I)^4=0 gives P^12=I there in characteristic two. This proves Z has precisely the claimed finite support, also for q=0 and q=e. For propagation, conjugate the two transvections between 7 and 4 by Y, yielding those between 9 and 6. Thereafter use the same 4 as anchor at each b_i, conjugating by Y then rotating by S to get each new triple. All coefficient shears avoid b_i, a_{i+1}, and 4,6. Do not assume the column 1 mapping to 3 means its dual maps cleanly too (row 1 is not a unit row). Thus the order-three variant checks too, assuming the obvious tower scaling to heights 41,42 (45 generators fit into 49 cells).

## Final check of appended strengthening

PASS as written. Replayed the displayed eight g rows, checked binary rank 8, and checked all nine words transporting e_0 to e_0 through e_8 in order. The note uses D_i indexed one lower than my triple indexing above, consistently. Its propagation via the whole five-dimensional seed space is also correct, since this space is a direct block of Y in both directions. The displayed 41/42 scaling gives exactly 45 entries. No computational search assumption is needed.
