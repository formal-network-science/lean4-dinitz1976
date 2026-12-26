module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Dinitz1976/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Dinitz1976 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all ContinuumTheory
import all ContinuumTheory.Arc.Basic
import all ContinuumTheory.Arc.Characterization
import all ContinuumTheory.Arc.Circle
import all ContinuumTheory.Arc.CollapseGaps
import all ContinuumTheory.Arc.Concat
import all ContinuumTheory.Arc.Defs
import all ContinuumTheory.Arc.Matching
import all ContinuumTheory.Arc.OfPath
import all ContinuumTheory.Arc.OrderIso
import all ContinuumTheory.Arc.Subtype
import all ContinuumTheory.Continuum.BoundaryBumping
import all ContinuumTheory.Continuum.ClosedComponent
import all ContinuumTheory.Continuum.CompactQuotient
import all ContinuumTheory.Continuum.Condensed
import all ContinuumTheory.Continuum.CutPoint
import all ContinuumTheory.Continuum.Defs
import all ContinuumTheory.Continuum.NestedIntersection
import all ContinuumTheory.Continuum.SelfSimilar
import all ContinuumTheory.Continuum.Semicontinuum
import all ContinuumTheory.Curve.ArcConnected
import all ContinuumTheory.Curve.Defs
import all ContinuumTheory.Curve.FiniteComponents
import all ContinuumTheory.Curve.LocallyConnected
import all ContinuumTheory.Curve.OrderTwo
import all ContinuumTheory.Curve.Regular
import all ContinuumTheory.Curve.Segments
import all ContinuumTheory.Curve.TernaryDigits
import all ContinuumTheory.Dendrite.Arc
import all ContinuumTheory.Dendrite.ArcSystem
import all ContinuumTheory.Dendrite.Basic
import all ContinuumTheory.Dendrite.Circle
import all ContinuumTheory.Dendrite.Components
import all ContinuumTheory.Dendrite.Countable
import all ContinuumTheory.Dendrite.Defs
import all ContinuumTheory.Dendrite.DenseOnArcs
import all ContinuumTheory.Dendrite.Interval
import all ContinuumTheory.Dendrite.Limit
import all ContinuumTheory.Dendrite.LimitCircle
import all ContinuumTheory.Dendrite.LimitConnected
import all ContinuumTheory.Dendrite.LimitInterval
import all ContinuumTheory.Dendrite.LimitOrder
import all ContinuumTheory.Dendrite.LimitTreeCurve
import all ContinuumTheory.Dendrite.Order
import all ContinuumTheory.Dendrite.Pruning
import all ContinuumTheory.Dendrite.RareOrders
import all ContinuumTheory.Order.CantorBendixson
import all ContinuumTheory.Order.CantorRankOmega
import all ContinuumTheory.Order.Defs
import all ContinuumTheory.Order.DerivedSet
import all ContinuumTheory.Order.DerivedSetLocal
import all ContinuumTheory.Order.DerivedSetMap
import all ContinuumTheory.Order.FrontierModification
import all ContinuumTheory.Order.Genus
import all ContinuumTheory.Order.GenusBounds
import all ContinuumTheory.Order.LinearSet
import all ContinuumTheory.Order.PlaneFan
import all ContinuumTheory.Order.Semiregular
import all ContinuumTheory.Order.TypeCriteria
import all ContinuumTheory.PeanoContinuum.ArcConnected
import all ContinuumTheory.PeanoContinuum.HahnMazurkiewicz
import all ContinuumTheory.PeanoContinuum.LocallyPathConnected
import all ContinuumTheory.PeanoContinuum.PropertyS
import all ContinuumTheory.Plane.CompactLog
import all ContinuumTheory.Plane.ContinuousLog
import all ContinuumTheory.Plane.CountableDense
import all ContinuumTheory.Plane.Decomposition
import all ContinuumTheory.Plane.IncreasingExtension
import all ContinuumTheory.Plane.JaniszewskiSpace
import all ContinuumTheory.Plane.JordanCurve
import all ContinuumTheory.Plane.MiddleCells
import all ContinuumTheory.Plane.OnePointComplex
import all ContinuumTheory.Plane.Sphere.Access
import all ContinuumTheory.Plane.Sphere.CellPairing
import all ContinuumTheory.Plane.Sphere.Characterization
import all ContinuumTheory.Plane.Sphere.ClosedCurve
import all ContinuumTheory.Plane.Sphere.CrossCut
import all ContinuumTheory.Plane.Sphere.Refinement
import all ContinuumTheory.Plane.Sphere.Separation
import all ContinuumTheory.Plane.Sphere.Subdivision
import all ContinuumTheory.Plane.SphereSeparation
import all ContinuumTheory.Separation.Components
import all ContinuumTheory.Separation.Defs
import all ContinuumTheory.Separation.Subtype
import all ContinuumTheory.TopologicalGraph.ArcGraph
import all ContinuumTheory.TopologicalGraph.Classes
import all ContinuumTheory.TopologicalGraph.Defs
import all ContinuumTheory.TopologicalGraph.Order
import all ContinuumTheory.TopologicalGraph.Union
import all PlaneGraphs
import all PlaneGraphs.Cactus.Blocks
import all PlaneGraphs.Cactus.Contour.Corner
import all PlaneGraphs.Cactus.Contour.CrossCut
import all PlaneGraphs.Cactus.Contour.Defs
import all PlaneGraphs.Cactus.Contour.Inside
import all PlaneGraphs.Cactus.Contour.Main
import all PlaneGraphs.Cactus.Contour.Mark
import all PlaneGraphs.Cactus.Contour.Mid
import all PlaneGraphs.Cactus.Contour.Pieces
import all PlaneGraphs.Cactus.Contour.Scale
import all PlaneGraphs.Cactus.Contour.Simple
import all PlaneGraphs.Cactus.Defs
import all PlaneGraphs.Cactus.Gluing
import all PlaneGraphs.Cactus.Induce
import all PlaneGraphs.Cactus.Tour
import all PlaneGraphs.Cactus.Wedge
import all PlaneGraphs.Cactus.WedgeSector
import all PlaneGraphs.Drawing.Basic
import all PlaneGraphs.Drawing.Cycle
import all PlaneGraphs.Drawing.Defs
import all PlaneGraphs.Drawing.Local
import all PlaneGraphs.Drawing.OnSet
import all PlaneGraphs.Drawing.Replace
import all PlaneGraphs.Drawing.Rotation
import all PlaneGraphs.Drawing.Straight
import all PlaneGraphs.Subdivision
import all PlaneGraphs.Topology.Cone
import all PlaneGraphs.Topology.CrossCut
import all PlaneGraphs.Topology.Inside
import all PlaneGraphs.Topology.Sector
import all PlaneGraphs.Topology.SectorComplement
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciGraphTheory
import all Dinitz1976.Basic.Combinatorics.SimpleGraph.Cut
import all Dinitz1976.Basic.Topology.Instances.AddCircle
import all Dinitz1976.Circumference
import all Dinitz1976.Circumference.Attach
import all Dinitz1976.Circumference.CutParts
import all Dinitz1976.Circumference.Pick
import all Dinitz1976.Circumference.Planar
import all Dinitz1976.Circumference.Reduction
import all Dinitz1976.Circumference.Regular
import all Dinitz1976.Circumference.Thick
import all Dinitz1976.Contraction
import all Dinitz1976.Cuts
import all Dinitz1976.Cycle.Partition
import all Dinitz1976.Cycle.Shrink
import all Dinitz1976.Cycle.Theorem
import all Dinitz1976.Cycle.Weights
import all Dinitz1976.Defs
import all Dinitz1976.EmptyBundle
import all Dinitz1976.External.Kuratowski1930.Planar
import all Dinitz1976.Internal
import all Dinitz1976.Number
import all Dinitz1976.Parallel.Construction
import all Dinitz1976.Parallel.Path
import all Dinitz1976.Parallel.System
import all Dinitz1976.Parallel.Tree
import all Dinitz1976.PlantPCuts
import all Dinitz1976.Plants
import all Dinitz1976.Quadrangle
import all Dinitz1976.Solution
import all Dinitz1976.Structural.Gamma
import all Dinitz1976.Structural.Graph
import all Dinitz1976.Structural.Inserted
import all Dinitz1976.Structural.Labeling
import all Dinitz1976.Structural.Main
import all Dinitz1976.Structural.PCuts
import all Dinitz1976.Structural.Plant
import all Dinitz1976.Systems
import all Dinitz1976.Traversal

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every result of the paper, this prints the axioms it depends on and the results from
prior work that it uses. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `scripts/route_check.py` compares these routes with the results that the paper's
proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label. -/
meta def externalResults : List (String × Name) :=
  [("The Pontryagin-Kuratowski theorem, for cactus graphs, Kuratowski 1930",
     ``External.Kuratowski1930.nonempty_planeDrawing)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("A minimum cut is proper (pp. 290, 291)", ``Dinitz1976.WeightedGraph.IsMinCut.isProperCut),
   ("Convention on empty sides (p. 290)", ``Dinitz1976.WeightedGraph.isMinCut_iff_extCutWeight),
   ("Plants, I and II (p. 290)", ``Dinitz1976.isPlant_iff_edgeInOneCycle),
   ("Trees and cactuses are plants (p. 290)", ``Dinitz1976.isPlant_of_isTree_or_cactus),
   ("Proper cuts of a plant (p. 291)", ``Dinitz1976.IsPlant.isProperCut_iff),
   ("Proper cuts of a plant, one edge (p. 291)", ``Dinitz1976.IsPlant.existsUnique_cut_one),
   ("Proper cuts of a plant, two edges (p. 291)", ``Dinitz1976.IsPlant.existsUnique_cut_two),
   ("Least weight in a plant (p. 291)", ``Dinitz1976.IsPlant.minWeight_eq),
   ("Minimum cuts of a plant (p. 291)", ``Dinitz1976.IsPlant.minCuts_eq),
   ("Main result (p. 291)", ``Dinitz1976.main_result),
   ("Almost one-to-one (p. 291)", ``Dinitz1976.main_result_almost_injective),
   ("Circumference disposition (p. 292)", ``Dinitz1976.circumference),
   ("Circumference disposition by a closed walk around the plant, another argument",
     ``Dinitz1976.circumference_of_traversal),
   ("Number of minimum cuts, bound (p. 292)", ``Dinitz1976.number_le),
   ("Number of minimum cuts, cycle (p. 292)", ``Dinitz1976.number_weightedCycle),
   ("Footnote 1 (p. 292)", ``Dinitz1976.number_eq_iff),
   ("System of p-cuts (p. 293)", ``Dinitz1976.pcuts_structure),
   ("Footnote 2 (p. 293)", ``Dinitz1976.IsParallelSystem.exists_tree),
   ("A cut separates one side only (p. 294)", ``Dinitz1976.IsParallelSystem.not_separate_both),
   ("Cuts of a bundle (p. 294)", ``Dinitz1976.IsParallelSystem.neighboring_of_mem_branches),
   ("Bundles are canonical (p. 294)", ``Dinitz1976.IsParallelSystem.branches_eq_of_mem),
   ("Neighboring cuts are in one bundle, the translation's addition (p. 294)", ``Dinitz1976.IsParallelSystem.exists_bundle_of_pairwise),
   ("Attributed vertices, between any two cuts (p. 294)", ``Dinitz1976.attributed_iff_between),
   ("Attributed vertices (p. 294)", ``Dinitz1976.IsParallelSystem.existsUnique_attributed),
   ("Attributed vertices, false as printed in the original (p. 294)", ``Dinitz1976.attributed_false),
   ("A bundle without vertices (p. 294)", ``Dinitz1976.exists_isBundle_forall_not_attributed),
   ("Shared cut of two bundles (p. 294)", ``Dinitz1976.IsParallelSystem.shared_cut_unique),
   ("Two bundles of a cut (p. 294)", ``Dinitz1976.IsParallelSystem.bundles_of_cut),
   ("Chain of p-cuts (p. 295)", ``Dinitz1976.IsParallelSystem.chain_total),
   ("Chain, consecutive cuts (p. 295)", ``Dinitz1976.IsParallelSystem.chain_consecutive),
   ("Chain, ends (p. 295)", ``Dinitz1976.IsParallelSystem.chain_ends),
   ("The structural graph of parallel cuts is a tree (p. 296)", ``Dinitz1976.IsParallelSystem.structuralTree_isTree),
   ("Constructed tree, (a) (p. 296)", ``Dinitz1976.constructedTree_isTree),
   ("Constructed tree, (b) (p. 296)", ``Dinitz1976.constructedTree_edges),
   ("Proper cuts of a tree (p. 296)", ``Dinitz1976.isProperCut_iff_of_isTree),
   ("Cuts of a tree (p. 296)", ``Dinitz1976.tree_cuts),
   ("Cuts of the constructed tree (p. 296)", ``Dinitz1976.constructedTree_cuts),
   ("The map of cuts to the tree (p. 296)", ``Dinitz1976.IsParallelSystem.psi_star),
   ("Cuts that neighbor a parallel cut (p. 296)", ``Dinitz1976.IsParallelSystem.internal),
   ("Internal t-cuts (p. 296)", ``Dinitz1976.existsUnique_isInternal),
   ("Neighbors of a t-cut on both sides (p. 296)", ``Dinitz1976.WeightedGraph.IsTCut.exists_neighbors),
   ("Lemma on a quadrangle (pp. 296, 297)", ``Dinitz1976.quadrangle),
   ("Crossing minimum cuts (p. 297)", ``Dinitz1976.crossing),
   ("Crossing minimum cuts, false as printed in the original (p. 297)", ``Dinitz1976.crossing_false),
   ("Footnote 3, corrected (p. 297)", ``Dinitz1976.IsCrossingSystem.exists_plant),
   ("Footnote 3, the condition is necessary (p. 297)", ``Dinitz1976.Represents.opposite_notMem),
   ("Footnote 3, false for the corrected crossing property (p. 297)", ``Dinitz1976.fn3_false),
   ("Main result by footnote 3, another argument", ``Dinitz1976.main_result_of_exists_plant),
   ("Classes partition the vertices (p. 298)", ``Dinitz1976.isPartition_cutClass),
   ("Classes of the p-cuts (p. 298)", ``Dinitz1976.isCutClass_pCut_iff),
   ("Least weight in G_S (p. 299)", ``Dinitz1976.shrunkGraph_minWeight),
   ("p-cuts of G_S (p. 299)", ``Dinitz1976.shrunkGraph_isPCut_iff),
   ("Transversality in G_S (p. 299)", ``Dinitz1976.transversal_unshrink),
   ("t-cuts of G_S (p. 299)", ``Dinitz1976.shrunkGraph_isTCut_iff),
   ("Theorem on cycle (p. 299)", ``Dinitz1976.cycle_theorem),
   ("Remark on the t-cuts of G_S (p. 301)", ``Dinitz1976.cycle_remark),
   ("The tree with inserted vertices (p. 301)", ``Dinitz1976.IsParallelSystem.insertedTree_isTree),
   ("The structural graph from this tree (p. 301)", ``Dinitz1976.structuralGraph_from_insertedTree),
   ("The structural graph Γ' is a plant (p. 301)", ``Dinitz1976.structuralGraphOf_isPlant),
   ("The structural graph Γ' represents the minimum cuts (pp. 291, 301)", ``Dinitz1976.structuralGraphOf_represents),
   ("The contracted edges lie on no cycle (p. 301)", ``Dinitz1976.contractedEdges_not_isCyclicEdge),
   ("Contracting edges on no cycle keeps a plant (p. 301)", ``Dinitz1976.isPlant_contract),
   ("The structural graph Γ is a plant (p. 301)", ``Dinitz1976.gammaOf_isPlant),
   ("The centres of the labeled stars are fictitious (p. 301)", ``Dinitz1976.psi_preimage_eq_empty),
   ("The map φ' (p. 302)", ``Dinitz1976.phiPrime_injective_and_range_eq_compl_newVertices),
   ("The edges of Γ on no cycle are edges of Δ (p. 302)", ``Dinitz1976.gammaOf_acyclic_edges),
   ("p-cuts of a plant (p. 303)", ``Dinitz1976.IsPlant.isPCut_iff),
   ("Two non-adjacent edges of a cycle give a t-cut (p. 303)", ``Dinitz1976.IsPlant.isTCut_of_not_adj),
   ("Proof of the main result (p. 303)", ``Dinitz1976.gammaOf_represents),
   ("φ* on the p-cuts and the t-cuts (p. 303)", ``Dinitz1976.gammaOf_pCuts_tCuts),
   ("The theorem for a graph from the theorem for plants (pp. 303, 304)",
     ``Dinitz1976.circumference_of_plants),
   ("A plant has no part homeomorphic to K5 or K3,3 (p. 304)", ``Dinitz1976.IsPlant.isEmpty_subdivision),
   ("A plant is planar (p. 304)", ``Dinitz1976.IsPlant.nonempty_planeDrawing),
   ("Footnote 4 (p. 304)", ``Dinitz1976.IsPlant.nonempty_planeDrawing_of_construction),
   ("The part inside a cycle is attached at one vertex (p. 304)", ``Dinitz1976.IsPlant.eq_of_adj_of_inside),
   ("A plant has a regular plane representation (pp. 304, 305)", ``Dinitz1976.IsPlant.exists_isRegular),
   ("The thickened drawing and its boundary polygon (p. 305)", ``Dinitz1976.IsPlant.thick),
   ("A proper cut parts the region and its boundary polygon (p. 305)", ``Dinitz1976.IsPlant.cut_parts),
   ("Circumference disposition for a plant (pp. 305, 306)", ``Dinitz1976.IsPlant.circumference)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Dinitz1976/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Dinitz1976Challenge.main_result,
   ``Dinitz1976Challenge.cPlant_cuts,
   ``Dinitz1976Challenge.circumference,
   ``Dinitz1976Challenge.number_le,
   ``Dinitz1976Challenge.number_weightedCycle,
   ``Dinitz1976Challenge.number_eq_iff,
   ``Dinitz1976Challenge.pcuts_structure,
   ``Dinitz1976Challenge.quadrangle,
   ``Dinitz1976Challenge.crossing,
   ``Dinitz1976Challenge.classes]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Dinitz1976` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge, or under the root of a library that
this repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Dinitz1976.Challenge &&
    [`Dinitz1976, `PlaneGraphs, `ContinuumTheory, `NetSciGraphTheory, `NetworkScience].any
      (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
