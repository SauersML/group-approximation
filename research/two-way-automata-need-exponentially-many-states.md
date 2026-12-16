---
rg: 2
id: two-way-automata-need-exponentially-many-states
kind: claim
title: "A machine with finite memory that may move back and forth cannot replace guessing without exponentially more states (OpenAI)"
---
**ESTABLISHED (literature import)** by `two-way-automata-need-exponential-states-via-openai`. The theorem is due to
OpenAI, [*An exponential two-way deterministic state lower bound for one-way liveness*](https://github.com/openai/math/tree/main/preprints/An-exponential-two-way-deterministic-state-lower-bound-for-one-way-liveness-September-25-2026), 25 September 2026.

The second part is in OpenAI, [*An exponential state lower bound for two-way nondeterministic complementation*](https://github.com/openai/math/tree/main/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026), 25 September 2026.

**In plain words.** A finite automaton reads a word and has only a fixed number of states as memory. Some may guess. Can a machine that does not guess, but may walk back and forth over the word, do the same with only a few more states? No, not
even for guessers that walk only forward. And if a guessing machine recognizes some words, a machine that recognizes all the other words may need exponentially many states.

**Statement.** The alphabets are finite and grow with the number of states.
1. For every `h >= 2` there is a language that a nondeterministic automaton with `h + 3` states recognizes without ever moving left, such that every deterministic two-way automaton for it with `s` states satisfies
   `4 (s + 2)^2 >= 2^(floor((h - 2)/31))`.
2. For every `n >= 4` there is a nondeterministic two-way automaton with `n` states such that every nondeterministic two-way automaton for the complement of its language has at least `(1/2) 2^(floor((n - 4)/127)) - 1` states.

So there is no polynomial bound, independent of the alphabet, for removing nondeterminism or for complements. Part 1 answers the question of Sakoda and Sipser from 1978 in this form.

**History, as told in the papers.** The language in part 1 is from Sakoda and Sipser (one-way liveness: is a product of binary relations nonempty?). Exponential bounds were known for machines that turn only at the ends of the word (Sipser) or not
often (Kapoutsis), and quadratic ones for all deterministic two-way machines (Chrobak for another language; Adeogun and Kapoutsis for this one). For complements Kapoutsis had the case of machines that turn only at the ends, and Guillon, Prigioniero and Taheri had described the general question as open. For deterministic two-way automata the complement costs only linearly many states.

**What it gives us.** No page here depends on it yet.

**Not said.** For a fixed alphabet nothing is claimed. The results do not separate the complexity classes L and NL.
