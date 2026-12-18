# Strict infinity-categories without identities: their nerve is not an equivalence (in work)

This folder holds the library files of an unfinished package. The package is about the general Simpson conjecture in the form
of S. Henry, *Regular polygraphs and the Simpson conjecture*, arXiv:1807.02627, Conjecture 6.4.1.

The files here prove a first part. The nerve that is given by R. Street's orientals takes the fibrant strict
infinity-categories without identities to Kan complexes and trivial fibrations to trivial fibrations, but the functor that it
induces between the localizations at the trivial fibrations is not an equivalence. The reason is a cup product of two classes of
degree 3 that no strict functor represents. How this is related to Conjecture 6.4.1 is said in `StrictCat/Statement.lean`.

The diagram of two crossing bars and its loop of interchange laws, which the proof uses, are in print: Zhenyu Sun,
*Counterexamples to homotopical pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026.

The files are taken from the main branch of this repository, where they were written for Lean 4.32.0, and are being moved to
Lean 4.37.0. The statement of the package and its full text follow later.

AI agents, directed by Sauers, wrote the Lean files and this text. No human expert has reviewed them.
