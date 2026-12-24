# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and decided:
  - to formalize the theorem on circumference disposition by the original's own argument, with the plane topology it
    needs in a package of its own, rather than keep a combinatorial proof in its place;
  - to publish the formalization and the package as public repositories.

  The maintainer also supplied the works that the literature section reads: Bixby (1975), Lehel, Maffray and Preissmann
  (1996), Henzinger and Williamson (1996), Nagamochi, Nishimura and Ibaraki (1994 and 1997), Fleiner and Jordán (1999), and
  Nagamochi and Ibaraki's book (2008).
- Formalization: Claude Code 2.1.354, in the VS Code extension, in one session. The model of the main session was
  Claude Opus 5.6 (`claude-opus-5-6`) until the first compaction of its context, and Claude Opus 5.5 (`claude-opus-5-5`)
  after it; the sub-agents launched before the compaction ran on Claude Opus 5.6, the others on Claude Opus 5.5. The
  package [lean4-plane-graphs](https://github.com/vltanh/lean4-plane-graphs) was written in the same session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.2.
- Review: no person has reviewed the proofs. Sub-agents other than the writers checked the statements against the
  translation before the proofs, and the proofs against its arguments (Claude Opus 5.6); then the findings and the README
  against the page images, the account of the literature against the sources, the translation against the Russian
  original page by page, the proofs of the original's Sections 5 to 7 against the original, the package, and the follow-up
  ideas (Claude Opus 5.5).

## First formalization (2026-12-23)

How it was made:

- The main session read the English translation, which has no TeX source and ends with Section 5, wrote the inventory of
  its claims, and stated every claim and the Challenge. An independent sub-agent compared the statements with the
  translation; its findings were applied before the baseline.
- The main session proved the claims of the translation, by its arguments where it gives them. A second sub-agent compared
  the proofs with the translation's arguments; it found two unforced departures in the proof of the theorem on cycle,
  which were replaced by the paper's steps.
- A sub-agent checking the literature found the Russian original on Karzanov's site, with Sections 6 and 7, which the
  translation leaves out, and the proofs of the main result and of the theorem on circumference disposition. A sub-agent
  compared the translation with the original page by page; the audit was then made against the original.
- After the maintainer's decision, sub-agents worked in parallel, each in worktrees of its own: the foundations of the
  package (drawings, cycles as Jordan curves, the local structure at a vertex, cactus graphs, subdivisions), a regular
  drawing of a cactus inside a wedge, the outer face walk, the contour at distance `ε` and its cross-cuts, the paper's steps
  (K) and (Reg) of Section 7, the thickening, the cuts and the final map, and, on the paper's side, the contraction `Γ` of
  Section 5 and the claims of Section 6, and the refutations of the claims false as printed. The main session planned the
  plane topology, merged each branch, and ran the build, the audit of the axioms and the route check.
- Independent sub-agents then reviewed the new proofs against the original and the package as a library; sub-agents
  applied their findings, renumbered every citation to the original's pages and footnotes, and documented and packaged
  the library. The main session wrote the report and the README, and ran Comparator, with NanoDa and Lean's kernel.
- Sub-agents explored follow-up papers and checked them, and one read the works that the maintainer supplied.

Figures, from the start (2026-12-23 09:17 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-23 16:43 PST):

- Elapsed time: 7.4 h, of which about 2.7 h waiting for the maintainer's decision on the plane topology, while sub-agents
  checked the report and explored follow-up papers.
- Sub-agents: 23, at most 14 at once, with 46.6 h of work in all.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 466 | 0.89 M | 2.61 M | 184 M |
| Sub-agents | 2,269 | 3.76 M | 9.31 M | 510 M |

- Model calls: Claude Opus 5.6, 149 by the main session and 82 by sub-agents; Claude Opus 5.5, 250 by the main session and
  1,963 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). They include the work on the package
PlaneGraphs, and leave out what came after that commit: these credits, the metadata of the submission and the last checks.
