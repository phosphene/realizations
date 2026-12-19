---
uri: realizations.ledger/schema
title: "Geometric Fact Ledger: Schema Specification & Operational Lifecycle"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-19
tags:
  - ledger
  - schema
  - specification
  - frontmatters
  - mdrag
  - phosphene-core
---

# Geometric Fact Ledger: Schema Specification & Operational Lifecycle

> This document defines the architectural schema, inward/outward boundaries, and four-stage promotion lifecycle for fact cards in `Ledger/facts/`.

---

## 1. Ontological Boundaries: Outward Envelope vs. Inward Reality

Every entry in `Ledger/facts/*.md` is an addressable, structured CommonMark document governed by the strict separation of inward and outward concerns:

1. **Outward Envelope (YAML Frontmatter):**
   * Relational repository metadata parsed and validated via `phosphene.core.models.InvariantStatic` (`extra="forbid"`).
   * Synchronized losslessly via `phosphene.frontmatters.core.manager.FrontmatterManager` (preserving comments, spacing, and CommonMark prose).
   * Contains *only* routing, classification, model binding, and citation metadata. No raw formulas or proofs belong in frontmatter.

2. **Inward Semantic Reality (CommonMark Body):**
   * Self-defining mathematical exposition parsed into typed AST blocks via `phosphene.mdrag.engine.MarkdownEngine`.
   * Standard sections:
     * Hot Lookup Table (native Markdown table indexing coordinate representations and semantic elements).
     * Semantic Coordinates (`<!-- :fact/<name> | <ID> | (<command> :<target>) -->`).
     * Synthetic Context & Historical Expectation (Semple & Kneebone citations).
     * Realization Fact & Algebraic Derivation (concrete coordinate calculations in $\mathbb{P}^2(\mathbb{F}_q)$ or affine charts).
     * Computational Verification Trace (references to runnable tests in `UnitTests/`).

---

## 2. InvariantStatic Frontmatter Schema

```python
from typing import List, Dict, Optional
from pydantic import Field
from phosphene.core.models import InvariantStatic

class FactBindings(InvariantStatic):
    unit_test: Optional[str] = None
    theorem: Optional[str] = None

class GeometricFactCard(InvariantStatic):
    uri: str
    id: str
    category: str  # characteristic | hierarchy_descent | ideal_element | coordinatization
    title: str
    target_model: str
    status: str    # collected | minimized | formalized_test | proved
    bindings: FactBindings = Field(default_factory=FactBindings)
    references: Dict[str, str] = Field(default_factory=dict)
    tags: List[str] = Field(default_factory=list)
```

### 2.1 The Four Fact Categories

| Category | Mathematical Focus | Grounding in Realizations |
|:---|:---|:---|
| `characteristic` | Geometric properties that bifurcate based on base field characteristic (e.g., $1 + 1 = 0$ in $\mathbb{F}_2$). | Exhaustive verification over finite planes $\mathbb{P}^2(\mathbb{F}_2), \mathbb{P}^2(\mathbb{F}_3)$. |
| `hierarchy_descent` | Specialization of projective invariants down to affine charts $\mathbb{A}^2$ via distinguished line at infinity $z = 0$. | Concrete affine coordinates $X = x/z, Y = y/z$ and parallelism verification. |
| `ideal_element` | Algebraic behavior of points at infinity, circular points, secants, and tangents. | Non-splitting intersection calculations eliminating geometric case-splits. |
| `coordinatization` | Correspondence between algebraic division rings/fields and configuration axioms (Desargues, Pappus). | Constructing coordinate models validating or refuting specific configuration closures. |

### 2.2 The Four-Stage Promotion Lifecycle

1. **`collected`:** Initial registration of a concrete geometric phenomenon with historical references and expected synthetic behavior.
2. **`minimized`:** Isolation of an explicit, minimal homogeneous coordinate configuration or finite-plane witness.
3. **`formalized_test`:** Encoding the witness as a native executable unit test in `UnitTests/GeometryCases.lean`, with `bindings.unit_test` populated.
4. **`proved`:** Deductive elevation into a verified theorem in `Proofs/`, verified through CI multi-kernel checks, with `bindings.theorem` populated.

---

## 3. Standard Fact Card Template

```markdown
---
uri: realizations.ledger/<slug>
id: <CATEGORY>-<NUMBER>
category: <characteristic|hierarchy_descent|ideal_element|coordinatization>
title: "<Concise Descriptive Title>"
target_model: "<Realizations module and parameters>"
status: <collected|minimized|formalized_test|proved>
bindings:
  unit_test: "<UnitTests.Path.identifier or empty>"
  theorem: "<Proofs.Path.identifier or empty>"
references:
  semple_kneebone: "<Chapter, Section, Page>"
tags:
  - <tag1>
  - <tag2>
---

# <ID>: <Title>

## Hot Lookup Table: Configuration Elements

| Coordinate | Element | Representation | Algebraic Role |
|---|---|---|---|
| `:point/A` | Vertex $A$ | `[1 : 0 : 0]` | Projective basis vector |

---

<!-- :fact/<slug> | <ID> | (witness :<label>) -->
## 1. Synthetic Context & Historical Expectation
[Discussion of abstract synthetic behavior and classical expectations]

<!-- :fact/derivation | <ID>-DERIVE | (proves :<label>) -->
## 2. Realization Fact & Algebraic Derivation
[Concrete calculation over coordinates, dot/cross products, or field arithmetic]

## 3. Verification & Promotion Trace
* Unit test target and verification output.
* Deductive proof target.
```
