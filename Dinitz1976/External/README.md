# The results the paper cites

One directory per source, `Dinitz1976/External/<Source>/`, with modules `Dinitz1976.External.<Source>.…`,
declarations in the namespace `External.<Source>`, and a [`README.md`](README.md) giving the source, the statement, and how the
paper uses it. These modules import Mathlib, [`Dinitz1976/Basic/`](../Basic) and the libraries this repository requires, never the
paper's library.

| Source | Result | Use in the paper |
| --- | --- | --- |
| [`Kuratowski1930/`](Kuratowski1930) | the Pontryagin–Kuratowski theorem, in the case of cactus graphs | Section 7 of the original, p. 304: a plant is planar |

The paper has no list of references: it names the one result of another work that it uses, the Pontryagin–Kuratowski
theorem, without a reference.
The standard facts that the proofs use without citation are in Mathlib or in [`Dinitz1976/Basic/`](../Basic)
([`REPORT.md`](../../docs/Dinitz1976/REPORT.md), Section 2).
