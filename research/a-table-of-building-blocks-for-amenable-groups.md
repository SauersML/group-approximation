---
rg: 2
id: a-table-of-building-blocks-for-amenable-groups
kind: claim
root: true
title: "There is a natural list of amenable groups and of constructions from which every countable amenable group can be built"
distinct_from:
  amenable-groups-in-fg-simple-amenable-groups: "That asks for one large simple amenable group around each amenable group. This asks for a list of pieces and constructions that gives all of them."
---

**OPEN.** M. Day (1957) asked whether all amenable groups come from finite and abelian groups by four operations: subgroups, quotients, extensions, increasing unions. R. Grigorchuk (1984) showed that they do not. Later lists, for example with groups of subexponential growth as further pieces, turned out to be too short as well. Is there a list that is long enough, or a reason why there is none?

**The question needs care.** "All amenable groups" is itself a list, with no construction at all. So a "no" must say which lists are allowed, and a "yes" must give a list that tells us something.

## Why it is hard

In the space of marked groups the amenable groups are a simple set: for each `n` the condition "some finite set has a boundary of less than `1/n` of its size" is open. The groups that Day's operations give from finite and abelian ones form a more complicated set, not even a Borel set (P. Wesolek and J. Williams, [arXiv:1410.0975](https://arxiv.org/abs/1410.0975)). So the complexity of the class of amenable groups forbids nothing by itself.

## Attempts

- **Day's four operations and countable lists: no** (16 December 2026). No countable list of countable amenable groups gives all of them by subgroups, quotients, extensions and directed unions: `no-countable-list-generates-all-amenable-groups`. Some lists with uncountably many entries are ruled out too: those whose entries carry a certificate, from a countable set, that finitely many words in the generators refute if it is false (Theorem 4 there).
- **Still open.** Other operations. And whether the simple amenable groups are such a list.
