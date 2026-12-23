# Kuratowski 1930

K. Kuratowski, "Sur le problème des courbes gauches en topologie", Fundamenta Mathematicae 15 (1930), 271–283.
L. S. Pontryagin found the theorem independently, in an unpublished proof attributed to 1927, and the Russian
literature, the paper included, calls it the Pontryagin–Kuratowski theorem: a finite graph with no subdivision of `K₅`
or of `K₃,₃` is planar.

| Module | Result | Place in the source | Use in the paper |
| --- | --- | --- | --- |
| `Planar.lean` | a finite cactus with no subdivision of `K₅` or of `K₃,₃` has a straight-line plane drawing (`nonempty_planeDrawing`) | the main theorem | p. 304 of the original: a plant has no subdivision of `K₅` or `K₃,₃`, hence it is planar |

The paper uses the theorem only for plants, which are the cactus graphs `SimpleGraph.IsCactus` of the package
`PlaneGraphs`: connected graphs in which every edge lies on at most one simple cycle. The statement is this case, with
the hypotheses of the theorem, the absence of subdivisions of `K₅` and of `K₃,₃`, which the paper checks for a plant
in [`Dinitz1976/Circumference/Planar.lean`](../../Circumference/Planar.lean). Its proof is a direct construction (a
drawing of the cactus inside a wedge, `SimpleGraph.IsCactus.exists_isRegular` in the package), which draws every finite
cactus and so does not use these hypotheses: they are named `_h₅` and `_h₃₃`.
