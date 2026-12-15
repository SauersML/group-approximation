---
rg: 2
id: subshift-lef-growth-quadratic-via-periods
kind: route
title: "Use strict growth of the language to get quadratic logarithmic growth"
target: subshift-elementary-group-lef-growth-at-least-exp-r-squared
requires: ["subshift-lef-growth-linear-times-complexity"]
artifacts:
  - research/artifacts/total-collapse/lef-cylinders.md
  - research/artifacts/total-collapse/lef-final-audit.md
---

Over F₂ the group itself is covered. For integer r at least 500000 put n=floor(r/500000), so n≥r/1000000. Restriction of any model to a smaller radius and p_X(n)≥n+1 give log₂ L(r)≥r²/(8·10¹²). This also supplies the short towers sought in [[short-towers-force-large-lef-models]].
