# General mathematics

Facts that say nothing about minimum cuts, filed and named as Mathlib files and names them. They import only
Mathlib.

| Module | Contents |
| --- | --- |
| `Combinatorics/SimpleGraph/Cut` | the edges that leave a set `X` of vertices of a simple graph ([`Sym2.Crosses`](Combinatorics/SimpleGraph/Cut.lean#L23)): a graph is connected exactly when an edge leaves each proper nonempty set; the graphs with two components; a walk crosses `X` an even number of times exactly when its ends are on the same side; a cycle that contains one edge that crosses `X` contains another |
| `Topology/Instances/AddCircle` | the open arcs `Set.cIoo a b` of the circle of length one: in a circular order the two open arcs between two distinct points are disjoint and cover the other points; on the circle each point is the image of a number of `[0, 1)`, and an open arc between two distinct points is the image of an open interval, hence open and connected |
