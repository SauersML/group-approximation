---
rg: 2
id: fpbs-optimistic-budget-hypothesis-never-holds
kind: route
title: The hypothesis p_c = p_u never holds on a nonamenable Cayley graph, so the statement is true without content
target: fpbs-universal-optimistic-certificate-budget
requires:
  - fpbs-benjamini-schramm-universal
---

The target says: *if* `p_c(G) = p_u(G)` for a Cayley graph `G` of a nonamenable group, *then* certain search parameters
exist. By the premise, a theorem of OpenAI, `p_c(G) < p_u(G)` for every such `G`. So there is no graph for which something
would have to be shown. The target was one step of a proof by contradiction, and that proof is no longer needed.
