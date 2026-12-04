# Notes for work on the formalization

## Keep the dependency graphs up to date

Every piece of work on the formalization updates the two dependency graphs in the same commit:

- **`README.md`.** The section [Dependency graph](README.md#dependency-graph) shows the main
  results in four blocks: Commitments, Generic construction, Arithmetization, Proving system.
- **`GRAPH.md`.** The full graph, then the table "What is open" and the list of grey nodes.

Update them whenever any of these changes:

- the status of a result, e.g. a part is proved or a hypothesis is removed;
- the Lean theorems behind a result, e.g. new ones or renamed ones;
- the paper's results or their labels;
- the dependencies between results.

Follow the legends of both files:

- **Status is per node.**
  - Green ✓: proved in Lean from the results with arrows into it.
  - Amber ◐: partly proved. Name the missing part in the table of `GRAPH.md`.
  - Grey ○: not formalized.
  - Dashed ◇: an explicit hypothesis of the Lean theorems that use it.
- **When a node is amber.** Any missing clause of the paper's statement makes it amber. These
  are not modelled and never make a node amber:
  - running time and proof size;
  - the asymptotic clauses;
  - the query bounds of the composition lemma's reductions;
  - the cap on restarts (a prover that gives up after `T` restarts) and its terms in completeness
    errors, e.g. the `n/#𝔽` of `CP.caprot_complete`, which charges the first attempt only.
- **Labels.** Every label carries its flag (✓, ◐, ○, ◇) and the main Lean theorems, named
  relative to `CALLA`.
- **Paper references.** Use labels (`thm:…`, `lemma:…`, `subsec:…`), not section numbers, which
  change. The only numbers are in the table "Paper labels" of `README.md`, which
  `scripts/labels.py <main.aux>` writes: run it after the paper or the cited labels change.
- **The two graphs agree.** They agree on every node's status, and both stay acyclic.

Mermaid, so that GitHub renders it:

- **Syntax.** Use only `flowchart`, `subgraph`, `classDef`, `:::`, `-->` and `style` lines for
  block frames (below), and quote every label. Labels contain no backticks, `#`, `;`, `|`, and no
  `<` other than `<br/>`.
- **Colour carries meaning, nothing else.** A node's colour is its status (the four classes above);
  never use colour for emphasis, importance or decoration. Keep the existing `classDef` colours;
  their explicit text colour keeps dark mode readable.
- **Block frames are neutral.** Every `subgraph` gets `style <id> fill:none,stroke:#868e96`, so
  Mermaid's default block fill (pale yellow, easily read as amber) never appears.

Before committing:

- **Check the Lean names.** `#check` every new name, by running `lake env lean` on a scratch file
  that imports `CALLA`.
- **Render both graphs.** Headless Chrome with Mermaid 10 loaded from a CDN works
  (`scripts/render_graphs.py <file> <out>`). Look at them in the light and dark themes, and keep the
  README graph about 1500 px wide or less.
