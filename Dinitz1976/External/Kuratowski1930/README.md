# Kuratowski 1930

K. Kuratowski, "Sur le problème des courbes gauches en topologie", Fundamenta Mathematicae 15 (1930), 271–283.
L. S. Pontryagin found the theorem independently, in an unpublished proof attributed to 1927, and the Russian
literature, the paper included, calls it the Pontryagin–Kuratowski theorem: a finite graph with no subdivision of `K₅`
or of `K₃,₃` is planar.

| Module | Result | Place in the source | Use in the paper |
| --- | --- | --- | --- |
| `Planar.lean` | a finite cactus has a straight-line plane drawing (`nonempty_planeDrawing`) | the main theorem | p. 304 of the original: a plant has no subdivision of `K₅` or `K₃,₃`, hence it is planar |

The paper uses the theorem only for plants, which are the cactus graphs `SimpleGraph.IsCactus` of the package
`PlaneGraphs`: connected graphs in which every edge lies on at most one simple cycle. Its footnote 4 says that a plane
realization of a plant can also be obtained directly. That direct construction proves this case: the package draws
every finite cactus inside a wedge (`SimpleGraph.IsCactus.exists_isRegular`). It does not use the absence of
subdivisions of `K₅` and `K₃,₃`, so the statement here does not assume it. The paper's step from that absence to
planarity is in [`Dinitz1976/Circumference/Planar.lean`](../../Circumference/Planar.lean).
