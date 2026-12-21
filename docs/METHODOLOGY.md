---
uri: realizations.docs/methodology
title: "Methodological Foundation: Jeremy Avigad, Semple and Kneebone, AWS Cedar, and realizations"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-21
tags:
  - formal-logic
  - lean4
  - avigad
  - semple-kneebone
  - aws-cedar
  - verification-guided-development
  - returnability
  - syntactic-primacy
---

# Methodological Foundation: Jeremy Avigad, Semple and Kneebone, AWS Cedar, and `realizations`

This document establishes the formal methodological foundation uniting four distinct pillars:
1. **Jeremy Avigad's Syntactic Philosophy of Formal Logic:** Syntactic primacy, expressions as algorithmic data, and the instrumental subordination of semantics.
2. **J. G. Semple and G. T. Kneebone's Projective Geometry:** Returnable geometric realizations, Descartes's structure-reflecting label systems, and the precedence of geometrical content over algebraic phraseology.
3. **AWS Cedar's Verification-Guided Development (VGD):** Strict specification-proof decoupling, executable unit testing gates, and regression witnesses—adapted here from executable policy specs to axiomatic mathematical theories.
4. **The `realizations` Core Environment:** A minimal Lean 4 core workspace (pure `Init` across `Theory/`, `Spec/`, `Realizations/`, and `Proofs/`; `Batteries` and `Plausible` isolated strictly to `UnitTests/` and `Verify/`) governed by a mechanized 2D Modularity Law, strictly constructive proofs (`0 Classical.choice`), kernel axiom audits, and 6-kernel independent replay.

---

## 1. Jeremy Avigad and the Primacy of Formal Syntax

### 1.1 The Common Starting Point and the Bifurcation of Perspectives

In the preface to *Mathematical Logic and Computation*, Jeremy Avigad locates the defining feature of logic in its focus on formal language, identifying where two methodological orientations diverge:

> "One thing that distinguishes logic as a discipline is its focus on language. The subject starts with formal expressions that are supposed to model the informal language we use to define objects, state claims, and prove them. At that point, two distinct perspectives emerge."

#### Formalization
Let $\mathcal{L}$ denote a formal language composed of three syntactic classes of finite expressions: definitions $\mathrm{Def}(\mathcal{L})$, well-formed formulas $\mathrm{Form}(\mathcal{L})$, and formal derivations $\mathrm{Proof}(\mathcal{L})$. From $\mathcal{L}$, two distinct relations emerge:

1. **Semantic satisfaction:** $\mathcal{M} \models \varphi$, pairing an external mathematical structure $\mathcal{M}$ with a formula $\varphi \in \mathrm{Form}(\mathcal{L})$.
2. **Syntactic derivability:** $\Gamma \vdash_{\mathcal{R}} \varphi$, asserting the existence of a finite derivation $d \in \mathrm{Proof}(\mathcal{L})$ of $\varphi$ from hypotheses $\Gamma \subseteq \mathrm{Form}(\mathcal{L})$ under inference rules $\mathcal{R}$.

#### Natural Language Gloss
Every formalization begins with concrete symbolic text—definitions, claims, and proofs—designed to mirror informal mathematical reasoning. Immediately after those symbols are written down, a fundamental choice of focus arises: one may look through the symbols at the mathematical structures they refer to (the semantic relation), or one may study the symbols, definitions, and proof rules themselves as the primary objects of mathematical and algorithmic work (the syntactic relation).

---

### 1.2 The Semantic Perspective: Classes, Particular Structures, and Internal Relations

Avigad defines the semantic orientation by partitioning it into three exact mathematical functions:

> "From a semantic perspective, the formal expressions are used to say things about abstract mathematical objects and structures. They can be used to characterize classes of structures like groups, rings, and fields; to characterize particular structures, like the Euclidean plane or the real numbers; or to describe relationships within a particular structure. From that point of view, mathematical logic is the science of reference, definability, and truth, clarifying the semantic notions that determine the relationship between mathematical language and the mathematical structures it describes."

#### Formalization
For a fixed signature $\sigma$ and language $\mathcal{L}(\sigma)$, the semantic perspective organizes formal statements into three model-theoretic levels:

1. **Class characterization:** Given axioms $\Sigma \subseteq \mathrm{Form}(\mathcal{L}(\sigma))$, define the class $\mathrm{Mod}(\Sigma) = \{ \mathcal{M} \mid \mathcal{M} \models \Sigma \}$. (e.g., abstract projective planes, groups, fields).
2. **Particular structure characterization:** Specify a particular structure $\mathcal{M}_0$, such as the Euclidean plane $\mathbb{E}^2$, the real numbers $\mathbb{R}$, or a concrete finite projective plane $\mathbb{P}^2(\mathbb{F}_q)$.
3. **Internal relational description:** Fix $\mathcal{M}_0$ and an assignment $\alpha$ of parameters $a_1, \dots, a_n \in |\mathcal{M}_0|$, and evaluate satisfaction $\mathcal{M}_0 \models \psi(a_1, \dots, a_n)$ (e.g., collinearity of three specific points in $\mathbb{P}^2(\mathbb{F}_2)$).

#### Natural Language Gloss
When working semantically, language acts as a lens aimed at mathematical worlds. At the broadest level, axioms pick out whole families of structures sharing a common law. At an intermediate level, a specification or construction isolates one particular mathematical world. At the finest level, individual statements describe concrete facts holding among specific elements inside that single world.

---

### 1.3 The Syntactic Perspective and the Instrumental Subordination of Semantics

Avigad articulates his methodological posture—syntactic primacy paired with an explicit, qualified role for semantic methods:

> "This book adopts a more syntactic perspective, in which the primary objects of interest are the expressions themselves. From that point of view, formal languages are used to reason and calculate, and what we care about are the rules that govern their proper use. We will use formal systems to understand patterns of mathematical inference and the structure of mathematical definitions and proofs, and we will be interested in the things that we can do with these syntactic representations. We won't shy away from the use of semantic methods, but our goal is to use semantics to illuminate syntax rather than the other way around."

#### Formalization
Under syntactic primacy, the primary engineered artifact is the deductive-computational calculus $(\mathcal{L}, \mathcal{R}, \twoheadrightarrow)$, consisting of expressions $\mathcal{L}$, deductive inference rules $\mathcal{R}$ ($\Gamma \vdash_{\mathcal{R}} \varphi$), and computational reduction rules $\twoheadrightarrow$ ($t \twoheadrightarrow v$). Semantic methods ($\mathcal{M} \models \varphi$) are retained and deployed specifically to prove or diagnose properties of the syntactic calculus itself:

1. **Syntactic consistency via model exhibition:** Exposing a concrete structure $\mathcal{M} \models \Sigma$ establishes $\Sigma \nvdash_{\mathcal{R}} \bot$.
2. **Syntactic independence via countermodel exhibition:** Exposing a structure $\mathcal{M}$ such that $\mathcal{M} \models \Sigma$ and $\mathcal{M} \models \neg \varphi$ establishes $\Sigma \nvdash_{\mathcal{R}} \varphi$. This proves $\varphi$ cannot be derived from $\Sigma$ by any finite sequence of inference rules in $\mathcal{R}$.
3. **Definitional adequacy via computational evaluation:** Evaluating decidable predicates $\psi \in \mathrm{Form}(\mathcal{L})$ over concrete finite realizations $\mathcal{M}_0$ via reduction $\psi(\bar{a}) \twoheadrightarrow \mathrm{true}/\mathrm{false}$ diagnoses whether definitions in $\mathrm{Def}(\mathcal{L})$ capture the intended mathematical concept prior to investing proof effort in $\mathrm{Proof}(\mathcal{L})$.

#### Natural Language Gloss
Avigad reverses the traditional twentieth-century habit of treating syntax as an imperfect shadow of semantic truth. In formal mathematics and mechanized verification, the formal language—its definitions, calculation rules, and inference rules—is the actual artifact we build and govern. Semantic models are not abandoned; rather, they are put to work as diagnostic instruments that shine light back onto the syntax, revealing whether our axioms are consistent, which statements are genuinely independent of our axioms, and whether our formal definitions actually behave as intended.

---

### 1.4 The Three Justifications for Syntactic Primacy

Avigad grounds his syntactic orientation in three distinct arguments—mathematical, computational, and foundational:

> "There are a number of reasons why a syntactic approach is valuable. The mathematical theory of syntax is independently interesting and informative. A focus on syntactic objects is also more closely aligned with computer science, since these objects can be represented as data and acted on by algorithms. Finally, there are philosophical benefits. Because a general theory of finite strings of symbols is all that is needed to work with expressions, a syntactic perspective provides a means of studying mathematical reasoning - including the use of infinitary objects and methods - without importing strong mathematical presuppositions at the outset."

#### Formalization of the Three Justifications:
1. **Mathematical justification (autonomous structure of derivations):** $\mathrm{Proof}(\mathcal{L})$ possesses structural symmetries and invariants independent of any single semantic model. For example, if a deductive system admits a syntactic involution $\delta : \mathrm{Form}(\mathcal{L}) \to \mathrm{Form}(\mathcal{L})$ (e.g., exchanging point and line primitives in projective incidence logic) that preserves axioms $\delta(\Sigma) = \Sigma$ and commutes with rules $\mathcal{R}$, then $\Sigma \vdash_{\mathcal{R}} \varphi \iff \Sigma \vdash_{\mathcal{R}} \delta(\varphi)$.
2. **Computational justification (syntactic objects as algorithmic data):** Every expression $e \in \mathcal{L}$ and derivation $d \in \mathrm{Proof}(\mathcal{L})$ is a finite inductive data structure. Consequently, checking whether $d$ proves $\varphi$ under $\mathcal{R}$ is a decidable algorithmic predicate $\mathrm{Check}_{\mathcal{R}} : \mathrm{Proof}(\mathcal{L}) \times \mathrm{Form}(\mathcal{L}) \to \{ \mathrm{true}, \mathrm{false} \}$. Multiple independent checkers ($\mathrm{Check}^{(1)}, \dots, \mathrm{Check}^{(k)}$) written in different languages can audit the exact same serialized proof object $d$.
3. **Foundational justification (minimal presuppositions for infinitary reasoning):** Working syntactically requires only a minimal theory of finite strings $\mathcal{T}_{\mathrm{fin}}$ at the meta-level to formulate and verify theories $\Sigma$ whose intended semantic domains may be infinite. Strong mathematical assumptions enter only when explicitly declared inside $\Sigma$.

#### Natural Language Gloss
Avigad's three reasons explain why a syntactic posture is uniquely suited to modern mechanized mathematics. First, the shape of proofs and axioms has genuine mathematical structure of its own—such as duality symmetries and exact axiom dependencies. Second, because expressions and proofs are finite data structures, computers can evaluate them, compare them, export them, and re-check them with independent algorithms. Third, because manipulating finite symbols requires almost no heavy mathematical baggage at the starting line, we can study deep and even infinitary mathematical ideas while keeping our foundational assumptions minimal, explicit, and auditable.

---

## 2. Mutual Illumination: Avigad Meets Semple and Kneebone

### 2.1 From Passive Appreciation to Operational Returnability

In Chapter I of *Algebraic Projective Geometry*, Kneebone defines realizations as a category broader than mathematics itself, explicitly singling out ordinary space and concrete mathematical sub-domains:

> "Mathematics, then, is concerned with abstract systems of various kinds, each defined by a suitable set of axioms, which serves to characterize its structure. But although, from the point of view of pure mathematics, each structure is regarded as self-contained, the mathematical scheme usually has one or more concrete 'realizations', that is to say, the structure is usually to be found (possibly only to a certain degree of approximation) in a more concrete system. Abstract euclidean geometry of three dimensions, for instance, has as one of its realizations the structure of ordinary space. Indeed this is what led to its discovery, as well as what makes it so much more interesting than other systems which are logically of equal status with it. We do not, of course, always have to go all the way back to everyday experience for a realization of a mathematical formalism, since one is usually provided, as in the arithmetical example already considered, by a more concrete part of mathematics itself."

Kneebone states precisely why Euclidean geometry retains its privileged role:

> "In the first place, euclidean geometry is of particular interest on account of its close connexion with the space of common experience, and this alone is sufficient to single it out for special attention."

And in the Preface, Semple and Kneebone connect the formal projective level to returning to concrete specializations:

> "Throughout the book, moreover, we have laid considerable emphasis on euclidean and affine specializations of projective results. This hardly needs justification. It is the experience of both the authors, and of most of those whom they have taught, that the exhibition of concrete instances of the rather formal projective concepts and results always endows these with a new prestige and stimulates interest in them as nothing else could at this stage."

#### Formalization (The Principle of Returnability)
Consider a hierarchy of formal theories ordered by increasing abstraction or symmetry, $\Sigma_0 \preceq \Sigma_1 \preceq \dots \preceq \Sigma_n$, together with inspectable concrete realizations $\mathcal{R}_{\mathrm{conc}}$. **Returnability** is the existence of a disciplined specialization-and-grounding map:
$$\mathrm{Ret} : (\Sigma_k, \varphi) \longmapsto (\mathcal{M}_0, \varphi_{\mathcal{M}_0})$$
where $\mathcal{M}_0 \in \mathcal{R}_{\mathrm{conc}}$ is an accessible concrete realization point and $\varphi_{\mathcal{M}_0}$ is the concrete specialization of $\varphi$ in $\Sigma_k$. Progress is mediated by a three-phase touch-and-test cycle:

1. **Descent (Return):** Specialize the abstract definition or theorem $(\Sigma_k, \varphi)$ down to an accessible concrete testing ground $\mathcal{M}_0$.
2. **Touch and Test (Validate and Verify):** Exercise $\varphi_{\mathcal{M}_0}$ directly on concrete instances in $\mathcal{M}_0$ to confirm that definitions are non-vacuous, edge cases are surfaced, and formal predictions match concrete behavior.
3. **Ascent (Higher Realization):** Once grounded and validated at the concrete realization point, ascend to general proofs in $\Sigma_k$ or move upward to higher realizations $\Sigma_{k+1}$.

#### Natural Language Gloss
Concrete realizations are not passive museum pieces kept around for aesthetic appreciation. They are operational testing grounds. Kneebone singles out Euclidean geometry because it is tethered to the space of common experience—a concrete domain we can directly touch and test—and notes that when everyday space is not available, a more concrete branch of mathematics serves the exact same role. Formal work requires returnability: we must repeatedly descend from the abstract axiomatic layer back to a concrete realization point in order to touch the concepts, validate our definitions, and verify our claims before climbing to higher levels of abstraction.

---

### 2.2 Bidirectional Clarification: Semantic Illumination Meets Returnable Grounding

* **How Avigad illuminates Kneebone:** Kneebone establishes *that* an abstract axiomatic system requires returnability to concrete realizations. Avigad supplies the exact logical account of *what happens mathematically* at the moment of return: the concrete realization acts as a **semantic method illuminating syntax**. Returning to a concrete realization certifies consistency ($\Sigma \nvdash \bot$), proves syntactic independence ($\Sigma \nvdash \varphi$), and diagnoses definitional errors before proof effort is wasted.
* **How Kneebone illuminates Avigad:** Avigad's maxim (*"use semantics to illuminate syntax"*) leaves open *where* illuminating semantic models come from and *why* a formal system cannot remain self-sealed. Kneebone supplies both answers: realizations reach from ordinary space to concrete mathematical sub-domains, and returnability to an accessible testing ground is required so formal syntax never drifts into an ungrounded void.

---

### 2.3 Descartes's Structure-Reflecting Labels as Algorithmic Syntactic Data

In Chapter I, Kneebone explains why coordinate systems succeed where arbitrary geometric naming fails:

> "Descartes's new technique of coordinates, on the other hand, made use of a system of labels which itself possesses a mathematical structure capable of reflecting the structure of the system labelled."

Placed directly beside Avigad's computational justification:

> "A focus on syntactic objects is also more closely aligned with computer science, since these objects can be represented as data and acted on by algorithms."

#### Formalization
Let $\mathcal{S} = (P, L, I)$ be an abstract incidence structure. A **structure-reflecting algorithmic realization** is a computable representation $\mathcal{D} = (D_P, D_L, \mathrm{inc}_{\mathcal{D}})$ together with an interpretation map $\rho$ such that:
1. $D_P$ and $D_L$ are finite syntactic data types equipped with native algebraic operations (e.g., non-zero triples $(x, y, z) \in \mathbb{F}_q^3 \setminus \{(0,0,0)\}$ modulo $\mathbb{F}_q^\times$).
2. $\mathrm{inc}_{\mathcal{D}} : D_P \times D_L \to \{ \mathrm{true}, \mathrm{false} \}$ is a total, computable decision algorithm (evaluating $a x + b y + c z = 0$ in $\mathbb{F}_q$).
3. The algebraic operations reflect the relational structure:
   $$\mathrm{inc}_{\mathcal{D}}(p, \ell) = \mathrm{true} \iff I(\rho(p), \rho(\ell)).$$

#### Natural Language Gloss
Coordinates work because the labels themselves obey algebraic laws that mirror geometric relationships. In a computer, those exact same algebraic labels are finite data structures that algorithms can compute with directly. Combining Descartes with Avigad turns classical coordinate geometry into an executable testing machine.

---

### 2.4 Finite Syntax for Infinitary Objects: The Algebraic Resolution of Limits

Avigad states the general foundational principle:

> "Because a general theory of finite strings of symbols is all that is needed to work with expressions, a syntactic perspective provides a means of studying mathematical reasoning - including the use of infinitary objects and methods - without importing strong mathematical presuppositions at the outset."

In Chapter II, Kneebone demonstrates this exact phenomenon in classical projective geometry:

> "Although it was the consideration of a limiting process that originally led us to the notion of points at infinity, we now see that such points can be treated purely algebraically. When once we have introduced the representation of the plane by homogeneous cartesian coordinates x, y, z, we can dispense with limits in this context, and parallelism is made to depend on a distinction between ordinary and ideal elements in our extended geometrical system."

#### Formalization
Over any field $K$, define the projective plane syntactically as non-zero triples modulo scaling:
$$\mathbb{P}^2(K) = \left( K^3 \setminus \{(0, 0, 0)\} \right) / \sim, \qquad (x, y, z) \sim (\lambda x, \lambda y, \lambda z) \quad (\lambda \in K^\times).$$
Projective lines are non-zero forms $[a : b : c]$ via $a x + b y + c z = 0$. The distinction between ordinary affine points and ideal points requires zero analytic topology or limits; it is expressed purely by the finite algebraic condition on the third coordinate:
$$\mathbb{A}^2(K) = \{ [x : y : z] \in \mathbb{P}^2(K) \mid z \neq 0 \}, \qquad H_\infty = \{ [x : y : z] \in \mathbb{P}^2(K) \mid z = 0 \}.$$
Affine lines are parallel if and only if their unique projective intersection lies on $H_\infty$.

#### Natural Language Gloss
Points at infinity originally sounded like they required calculus, limits, and infinite space. Homogeneous coordinates turn them into plain finite algebra where the line at infinity is simply $z = 0$. By working with clean finite syntax, we study deep concepts without smuggling in massive hidden assumptions at the start.

---

### 2.5 Rules of Proper Use and the Precedence of Domain Content

Avigad specifies the internal logical norm:

> "From that point of view, formal languages are used to reason and calculate, and what we care about are the rules that govern their proper use."

Semple and Kneebone specify the external domain norm:

> "In spite, however, of treating geometry algebraically, we have tried never to lose sight of the synthetic approach perfected by such geometers as von Staudt, Steiner, and Reye. If one consideration has been more prominent in our minds than any other it is that of giving precedence to the geometrical content of the system and the geometrical way of thinking about it. Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology. We have, therefore, tried to show that although the basis of the formal structure is algebraic, the structure itself is thoroughgoing geometry, inasmuch as its concepts, its methods, and its results are all essentially dependent on geometrical ideas."

#### Formalization
A formalization must satisfy two orthogonal normative constraints:
1. **Internal syntactic legality (Avigad):** Every definition and derivation conforms strictly to the formation rules, typing rules, inference rules $\mathcal{R}$, and explicit axiom whitelist $\mathcal{A}_{\mathrm{white}}$ of the formal calculus, verifiable by $\mathrm{Check}_{\mathcal{R}}(d, \varphi) = \mathrm{true}$.
2. **External domain faithfulness (Semple and Kneebone):** The primary signature $\sigma_{\mathrm{Theory}}$ and axioms $\Sigma_{\mathrm{Theory}}$ are formulated in intrinsic synthetic concepts (points, lines, incidence, duality, projective invariants) rather than leaking algebraic implementation artifacts into the specification interface.

#### Natural Language Gloss
Avigad guards the inside of the formal system: every step must obey explicit, mechanically checkable rules of proper use. Kneebone guards the meaning of the formal system: we must never turn geometry into a costume party where raw algebra wears geometric labels without respecting geometric ideas. Together, they keep a formalization both logically airtight and mathematically honest.

---

## 3. The Bridge to AWS Cedar and Verification-Guided Development

In AWS Cedar, an authorization policy language is developed across two tightly coupled artifacts:
1. A **formal Lean 4 specification** (`cedar-lean`), containing an *executable* reference evaluator and validator alongside machine-checked soundness theorems (`Cedar/Thm/`).
2. **Concrete executable testing grounds**:
   * Internal executable Lean unit tests (`lake exe CedarUnitTests`), which run formal definitions directly on concrete inputs to verify behavior matches intent before proving theorems.
   * Differential random testing (`cedar-drt`), cross-testing the compiled formal Lean model against the production Rust implementation.

### Adapting Cedar VGD to Axiomatic Mathematical Theories

There is an important structural difference between an executable policy language and an axiomatic mathematical theory: in Cedar, the specification (`cedar-lean`) is a single executable evaluator, so VGD compares $\mathrm{Eval}_{\text{spec}}(i) = \mathrm{Eval}_{\text{impl}}(i)$. In `realizations`, `Theory/` is an **axiomatic `Prop` specification** characterizing a *class* of structures $\mathrm{Mod}(\Sigma)$, whereas `Realizations/` provides **computable `Type` models** $\mathcal{M}_0$.

#### Formalization (The Two-Seam VGD Adaptation)
Let $\Sigma_{\mathrm{Theory}}$ denote the synthetic axioms in `Theory/`, let $\mathcal{M}_0$ denote a computable realization in `Realizations/` with fast algebraic operations $\mathrm{Alg}_{\mathcal{M}_0}$ (e.g., cross-product `join`, `meet`, `isParallel`) and exhaustive relational semantics $\mathrm{Rel}_{\mathcal{M}_0}$ (filtering `allPoints`/`allLines` via `incidentBool`), and let $\mathcal{I}$ denote concrete test configurations. VGD in `realizations` operates across **two complementary seams**:

1. **Deductive Model-Soundness Seam (`Proofs/`):** Prove that the concrete computable model satisfies the synthetic axioms:
   $$\vdash_{\mathcal{R}} \mathcal{M}_0 \models \Sigma_{\mathrm{Theory}},$$
   certifying consistency and syntactic independence (e.g., $\mathbb{P}^2(\mathbb{F}_2) \models \Sigma_{\mathrm{Proj}} \land \neg\varphi_{\mathrm{Fano}}$ vs. $\mathbb{P}^2(\mathbb{F}_3) \models \Sigma_{\mathrm{Proj}} \land \varphi_{\mathrm{Fano}}$).
2. **Executable Oracle & Differential Seam (`Spec/` + `UnitTests/` with `Plausible`):** For concrete instances $i \in \mathcal{I}$ on finite realizations $\mathcal{M}_0$, verify agreement between fast algebraic coordinate algorithms in `Realizations/` and the sovereign coordinate-free reference semantics in top-level `Spec/`:
   $$\mathrm{Alg}_{\mathcal{M}_0}(i) = \mathrm{Eval}_{\mathrm{Spec}}(i),$$
   capturing any discrepancy or characteristic bifurcation $i^*$ as a permanent regression witness in `Ledger/facts/` and `UnitTests/GeometryCases.lean`. (As additional realizations—such as $\mathbb{Q}$, $\mathbb{H}_{\mathbb{Q}}$, or the Moulton plane—are added, this exact seam generalizes naturally to multi-axis differential testing across realizations.)

#### Natural Language Gloss
AWS Cedar proved in production systems engineering the exact law that Semple and Kneebone practiced in projective geometry: you cannot safely climb upward into pure formal proofs without continuously returning to concrete execution to touch and test your definitions. Because `Theory/` defines an axiomatic class rather than a single evaluator, `realizations` splits Cedar's loop cleanly into two seams: executable unit and `Plausible` differential tests verify that our fast coordinate algorithms match the sovereign `Spec/` oracle on finite planes, and constructive proofs certify that those concrete models genuinely satisfy the synthetic axioms.

*(Separately from Cedar VGD, `Verify/` adds a complementary trust-hardening layer: frozen `Challenge`/`Solution` contracts, `Verify/Comparator.lean`, strictly constructive in-tree axiom auditing `[propext, Quot.sound]`, and 6-kernel independent replay via `leanexport` and `lake check --from-export=... --paranoid`.)*

---

## 4. Dependent Type Theory as Architectural Firewall (Curry–Howard Meets Kneebone)

Kneebone observes that mathematics is *"fundamentally the study of structure"* and contrasts synthetic reasoning—arguing directly about entities and their mutual relations—with analytical reasoning grounded in coordinates. Under the **Curry–Howard correspondence** (treating propositions as types and proofs as terms inhabiting them), that philosophical distinction converts directly into **module architecture** in dependent type theory—and pushing that insight from a pedagogical sketch to an engineered verification repository surfaces four sharper structural laws.

### 4.1 Parametricity as Coordinate Independence (*and* `class` vs. Bundled `structure`)

Declaring abstract carrier types `Point` and `Line` alongside a bare relation `incident : Point → Line → Prop` enforces Kneebone's maxim—*"we are under no logical compulsion to introduce a coordinate system at all"*—mechanically via type-level **parametricity**: the Lean 4 kernel rejects any proof that sneaks in a Pythagorean norm, a basis ordering, or an underlying coordinate tuple.

#### Formalization
A purely synthetic derivation has the polymorphic type
$$\forall\, (\mathrm{Point}\;\mathrm{Line} : \mathrm{Type}),\; [\mathcal{P} : \mathrm{ProjectivePlane}\;\mathrm{Point}\;\mathrm{Line}] \longrightarrow \varphi(\mathrm{Point}, \mathrm{Line}, \mathcal{P}).$$
Because `Point` and `Line` are abstract type variables with no elimination rules beyond `ProjectivePlane`, no coordinate-dependent term can typecheck. However, Lean 4 distinguishes two ways to package $\mathcal{P}$:
1. **Unbundled typeclass (`class ProjectivePlane Point Line`):** Assumes global coherence—at most one canonical geometry per pair of carrier types. Sufficient for isolated planes, but strained whenever two distinct geometries share a carrier (e.g., the non-Desarguesian Moulton plane and the Euclidean plane on $\mathbb{Q}^2$) or whenever `Point = Line` (self-dual correlations and polarities).
2. **Bundled first-class structure (`structure IncidencePlane`):** Packages `(Point, Line, incident)` as a value so multiple geometries coexist cleanly on the same carrier and morphisms (collineations, dualities, polarities) become ordinary typed functions between structures.

#### Natural Language Gloss
Parametricity turns coordinate-free discipline from a gentleman's agreement into a compiler-enforced firewall. Yet "class" and "structure" are not interchangeable in Lean 4: treating a geometry as a first-class bundled structure becomes essential as soon as multiple planes inhabit the same point set or self-dual polarities identify points with lines.

---

### 4.2 Relative Consistency, the $\mathbb{F}_2$ Shortcut, and the Separating Model Spectrum

An uninstantiated `Prop` interface in Lean 4 leaves open the possibility that its axioms contradict one another or admit only empty/degenerate models. Supplying a concrete finite realization simultaneously delivers the grounding that *"alone can give body to the abstract formalism"* and constructs a **relative consistency witness** ($\Sigma \nvdash \bot$).

Over $\mathbb{F}_2$ (`Bool` with `xor` and `&&`), $1$ is the sole nonzero scalar ($\mathbb{F}_2^\times = \{1\}$), so homogeneous ratios require **zero quotienting**: the 7-point, 7-line Fano plane $\mathrm{PG}(2, 2)$ gives an immediate, frictionless entry-level consistency witness.

#### Formalization (Why One Background Model Is Never Enough)
The very elegance of $\mathbb{F}_2^\times = \{1\}$ conceals two defining phenomena of projective geometry if $\mathrm{PG}(2,2)$ is taken as the sole realization:
1. **Hidden Homogeneity:** Over $\mathbb{F}_2$, raw non-zero triples (`PointCoordinates`) coincide one-to-one with projective rays (`HomogeneousPoint`); scaling collisions (`[1:1:0] = [2:2:0]`) first appear at $\mathbb{F}_3$.
2. **Characteristic-2 Degeneracy:** Because $1 + 1 = 0$ in $\mathbb{F}_2$, $\mathrm{PG}(2,2)$ violates Fano's axiom (diagonal points of complete quadrangles are collinear), making it a characteristic-2 exception rather than a generic representative.

Adequacy therefore requires both **negative obstruction counter-models** (`Proofs/CounterModels.lean`, proving naive representations such as raw `PointCoordinates` fail `ProjectivePlane`) and a **separating model spectrum** witnessing every strict inclusion in the geometric hierarchy:
$$\mathrm{PG}(2,2)\;(\neg\mathrm{Fano}) \;\;|\;\; \mathbb{P}^2(\mathbb{F}_3),\,\mathbb{P}^2(\mathbb{F}_5)\;(\mathrm{Fano} + \mathrm{Pappus} + \mathrm{conics}) \;\;|\;\; \mathbb{P}^2(\mathbb{Q}),\;\mathbb{P}^2(\mathbb{H}_{\mathbb{Q}}),\;\mathrm{Moulton}.$$

#### Natural Language Gloss
$\mathrm{PG}(2,2)$ is a gem for getting off the ground because trivial scaling eliminates quotienting—but stopping there would teach your intuition from a characteristic-2 exception that hides projective equivalence classes. Pairing $\mathbb{F}_2$ with odd-characteristic fields, negative counter-models, and (in future phases) infinite, non-commutative, and non-Desarguesian planes turns isolated witnesses into a complete diagnostic spectrum.

---

### 4.3 `Bool`–`Prop` Reflection (`decide`), Its Complexity Cliff, and Modular Separation

Kernel-level `Bool`–`Prop` reflection (`decide`) recaptures both revolutions Kneebone traces in Chapter I—empirical surveying and rational deduction—inside one repository. At engineering scale, however, two boundaries govern how reflection must be deployed:

1. **Never Collapse Layers into One Module:** Combining synthetic axioms, executable oracle semantics, fast algebraic coordinates, and proofs in a single file destroys AWS Cedar's differential seam (`Realizations == Spec`), breaks Layer-1 three-way disjointness (`Theory/` ⊥ `Spec/` ⊥ `Realizations/`), and couples every implementation edit to proof rebuilds. Our **2D Modularity Law** (`≤ 100` lines/file × per-library DAG depth ceilings × zero internal barrel imports) preserves shallow, auditable context for humans and agents alike.
2. **Respect the $O(q^4)$ Kernel `decide` Cliff:** Kernel reduction via `decide` excels for bounded algebraic tables (`LawfulField.ofCheckLaws` over $q^3$ triples in $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$) and individual configuration touchstones (`COORD-001`, `IDEAL-001`), but explodes on universal $4$-point incidence theorems ($7^4 = 2{,}401$ in $\mathbb{F}_2$, $13^4 = 28{,}561$ in $\mathbb{F}_3$, $31^4 = 923{,}521$ in $\mathbb{F}_5$). Universal theorems (`ProjectivePlane`, `Fano ↔ char ≠ 2`, `Desargues`, `Pappus`) are therefore proved **once, parametrically and constructively** (`0 Classical.choice`) via Grassmann exterior algebra over any `[LawfulField F]`, while `Spec/` and `Plausible` carry the fast executable differential checks.

---

## 5. Architectural Convergence in `realizations`

Every directory and workflow gate in `realizations` is the direct structural realization of this synthesis:

* **`Theory/` (Primary Syntactic Language & Thoroughgoing Geometry):** Pure synthetic expressions $\mathrm{Def}(\mathcal{L})$ and $\mathrm{Form}(\mathcal{L})$ on pure Lean 4 `Init` (zero external deps, DAG depth `≤ 1`). Coordinate-free, metric-free, enforcing von Staudt, Steiner, and Reye.
* **`Spec/` (Sovereign Executable Reference Semantics):** Top-level, coordinate-free, proof-free `Type` operational semantics (`FiniteIncidence`, `FiniteAffineDescent`, `Configurations`) on pure Lean 4 `Init` (`0 noncomputable`, DAG depth `≤ 1`)—the exact AWS Cedar `Cedar/Spec/` counterpart.
* **`Realizations/` (Returnable Testing Grounds & Structure-Reflecting Data):** Descartes's homogeneous coordinate frame labels (`PointCoordinates`, `LineCoordinates`) over finite fields $\mathbb{F}_q$ in `Type` on pure Lean 4 `Init` (`0 noncomputable`, DAG depth `≤ 3`). Finite syntactic data acted on by algorithms, serving instrumentally to illuminate `Theory/`.
* **`UnitTests/` (The Cedar Touch-and-Test Returnability Gate):** Native executable `lake exe RealizationsUnitTests` cross-checking `Realizations == Spec` via `Plausible`, running active counterexample falsification, and validating fact-card witnesses (`Batteries` and `Plausible` isolated here).
* **`Ledger/` (Semantic Witnesses Illuminating Syntactic Independence):** Structured fact cards (`Ledger/SCHEMA.md`) recording concrete witnesses across four categories:
  1. `characteristic`: $\mathbb{P}^2(\mathbb{F}_2) \models \Sigma_{\mathrm{Incidence}} \land \neg \varphi_{\mathrm{Fano}} \implies \Sigma_{\mathrm{Incidence}} \nvdash_{\mathcal{R}} \varphi_{\mathrm{Fano}}$.
  2. `hierarchy_descent`: Distinguishing $H_\infty : z = 0$ to descend to affine $\mathbb{A}^2$.
  3. `coordinatization`: Division rings vs. fields proving independence of Pappus from Desargues.
  4. `ideal_element`: Algebraic elimination of secant/tangent/complex case-splits.
* **`Proofs/` & `Verify/` (Constructive Deductive Bridge & 6-Kernel Verification Seal):** Pure-`Init`, strictly constructive derivations $\Sigma \vdash_{\mathcal{R}} \varphi$ in `Proofs/` (`0 Classical.choice`, Grassmann exterior algebra, parametric `IsProjectivePlane`/Fano/Desargues/Pappus, purely synthetic duality & Playfair), paired with `Verify/` freezing `Challenge`/`Solution` contracts (`Verify/Comparator.lean`), enforcing the 2D Modularity Law (`Verify/Hygiene.lean`, `Verify/ModuleGraph.lean`), kernel-resolving Ledger bindings (`Verify/LedgerAudit.lean`), strict constructive axiom whitelisting (`[propext, Quot.sound]`), and native 6-kernel independent replay (`Verify/MultiKernel.lean`: Lean default, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).

---

## 6. Summary of Methodological Invariants

1. **Syntactic Primacy with Semantic Illumination (Avigad):** Formal expressions, rules of proper use, and mechanically verifiable derivations constitute the primary artifact; concrete models are deployed instrumentally to prove consistency, establish syntactic independence, and validate definitional adequacy.
2. **Operational Returnability (Semple and Kneebone / AWS Cedar):** Formal development never proceeds purely upward in isolation. Every abstract specification must remain returnable to an accessible concrete testing ground (`Spec/` + `lake test`) to touch, validate, and verify before ascending.
3. **Precedence of Domain Content Over Phraseology (Semple and Kneebone / Curry–Howard):** Parametric synthetic interfaces in `Theory/` govern concepts and theorems, preventing coordinate realizations from reducing geometry to borrowed phraseology.
4. **Minimal Presuppositions via Finite Constructive Syntax (Avigad / Semple and Kneebone):** Pure Lean 4 `Init` in core layers (`Theory/`, `Spec/`, `Realizations/`, `Proofs/`), strict constructive axiom whitelisting (`[propext, Quot.sound]`, `0 Classical.choice`), the **2D Modularity Law**, and finite homogeneous coordinate representations ensure that strong mathematical assumptions enter only explicitly.
5. **Algorithmic Multi-Kernel Accountability (Avigad / Complementary Verification Layer):** Proofs are finite syntactic data structures audited in-tree by kernel introspection and independently replayed across six proof checkers (`Lean default`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
