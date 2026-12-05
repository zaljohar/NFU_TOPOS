import Lean

macro "by_contra" h:ident : tactic =>
  `(tactic| (apply Classical.byContradiction; intro $h:ident))
