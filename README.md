# Canonical Agda2HS learner and rational SED developments

FullCoupled/CanonicalLearnerMonolith.agda contains the executable learner, an encoded object-language type system, a synthetic-computability interface, an affine sequent calculus, a bounded heap evaluator, and fixed-point learner kernels.

FullCoupled/TheoremsMonolith.agda contains a separately checked development of integer arithmetic, finite vectors and lists, conatural streams, Codyadic representations, abstract rational algebra, rational spacetime/exchange structures, and finite stochastic-electrodynamics (SED) motive packages.

These files currently duplicate several foundations. They are compatible in broad mathematical shape, but they are not yet one shared intrinsic language or one global affine semantics.

## Current logical status

### Encoded types are not Agda impredicative Set

Both files define Ty, Env, and an erased interpretation El, with rewrite equations for integer, function, product, variable, and universal codes. The current tAll interpretation quantifies over Ty codes:

~~~agda
(a : Ty) -> El d (cons a e) body
~~~

This is polymorphism in the encoded object language. It is not Agda-level impredicative quantification over every type in Set, and the current files do not implement Set : Set.

### Synthetic computability is an axiom interface

The files postulate a step-indexed evaluator qStep, specialization and pairing codes qSmn and qPair, and the equation qStepSmn. They also postulate double-negated CT-like and dependent-choice-like existence statements.

A type of shape DNeg (Exists ...) is a negative existence principle. It does not provide a computational witness that can be extracted directly. The present interface is inspired by synthetic computability and parametric specialization, but it is not a mechanisation of Forster's 2022 development. In particular, the CT statement here is not the full parametric SCT axiom, and the additional DC statement is a separate assumption.

A positive witness-producing SCT/DC principle would support direct witness extraction, but would be a stronger and different axiom. The consistency and computational interpretation of any such combination must be established for the chosen type theory; affinity alone does not establish consistency of an impredicative universe.

### Affine proof calculus versus global affine semantics

The polarized calculus defines active/discardable context occurrences. Its SplitOcc constructors permit active/discardable, discardable/active, and discardable/discardable splits, with no active/active split. affineDrop makes weakening explicit. This is an affine object-level derivability relation.

It does not currently constrain every Agda function or runtime value. Ordinary Agda arrows remain unrestricted. The foreign dupInt binding and split2 through split8 helpers explicitly copy runtime integers for learner continuations, but those copies are not presently certified by an intrinsic affine typing judgment. The erased optCert is a local certificate for one interface; it is not a global usage proof for the learner.

A uniform affine language requires an intrinsically indexed term syntax and evaluator, with resource-sensitive contexts (for example, an affine context plus a separately justified duplicable context). Runtime primitives, closures, data constructors, recursive calls, and extraction must preserve the same resource discipline. Agda rewrite rules change definitional computation; they do not change variable-use checking. The current source is therefore a foundation for that design, not its completed implementation.

## Learner architecture

The learner monolith is arranged in layers:

1. Host and primitive boundary: Agda2HS prelude plus foreign Haskell bindings for shifts, quotient/remainder, strict application, sequencing, and integer duplication.
2. Encoded object types: bounded type codes, environments, erased decoding, and rewrite equations.
3. Synthetic-computability assumptions: step-indexed evaluation, specialization, pairing, and negative existence axioms.
4. Affine proof calculus: polarities, formulas, contexts, splitting, weakening, and sequent derivability.
5. Executable evaluator: heap operations and a fuel/decrease-controlled evaluator for application spines.
6. Learner kernels: fixed-point arithmetic, activations, convolution-like operations, recurrent gates, quantile estimates, target/error calculations, and the canonical stepModel transition.

The abstract qStep machine and concrete Heap evaluator are separate definitions; a simulation theorem connecting them is future work.

## Theorem and rational SED architecture

The theorem monolith repeats the encoded type, synthetic-computability, affine-calculus, and primitive foundations. Its mathematical development then branches:

- Finite computation: vectors, lists, finite folds, and finite observations of conatural streams.
- Codyadic representation: signed binary digit streams and an abstract field interface with apartness evidence for reciprocal.
- Rational algebra and spacetime: an abstract RationalRingInterface, rational four-vectors, Minkowski quadrance, Cayley-plane boost certificates, and momentum transitions.
- Closed exchanges: transfer operations and conservation proofs derived from the rational ring laws and the exchange model.
- Sovereign RSED motive: dependent context/world/motive records, finite cochains, normalized temporal noise, covariance, Faraday-style consequences from d² = 0, and exchange conservation.
- Finite physical foundations: rational geometry, meshes, cochains, Hodge structures, Maxwell states, finite stochastic ensembles, mode evolution, and finite spectral/momentum certificates.

The rational interfaces are abstract contracts; they do not by themselves supply a concrete implementation of every rational operation or a complete physical SED model. The physical branch is explicitly finite and assumption-indexed. Its finite-grid, finite-time, finite-mode, and finite-sample results do not establish a continuum limit, full particle-field coupling, Gaussianity, or a complete continuous Lorentz-group theory.

A rational finite model can be exact relative to its chosen rational inputs and algebraic laws. That is distinct from a complete implementation of stochastic electrodynamics as a physical theory. A literature-complete account would also require a carefully scoped survey of the SED literature and explicit treatment of its assumptions, competing formulations, and empirical status.

### Are Codyads required?

No. Rational arithmetic is constructively computable with integers, positive denominators, and proofs that denominators are nonzero. Finite rational SED models can be built without Codyadic reals.

Codyadic or other exact-real codata become useful when the model requires infinite binary expansions, limits, irrational constants, or exact-real search. They add representational power and proof obligations; they are not a prerequisite for intuitionistic computation over Q.

## Cross-module design target

The intended uniform language should have one shared specification used by both domains:

- one object-language universe and explicit universe discipline;
- one affine usage algebra and intrinsically typed term syntax;
- an explicit Data/duplicability classification or equivalent unrestricted context;
- one evaluator whose operational rules respect the usage discipline;
- one synthetic-computability interface, distinguishing negative existence from positive witness-producing principles;
- one interpretation boundary for Agda2HS extraction, with each foreign primitive carrying an appropriate semantic/resource contract.

The learner's stepModel and the rational SED transition functions should be terms in that language, or certified primitives interpreted by it. Mathematical theorems may use reusable propositions in a separate proof context; computational resources must remain subject to affine accounting. This is a substantial semantic refactor, not a handful of definitional renames or extra rewrite rules.

## Trebor-Huang/agda-linear reference

The reference project is useful for studying the focused polarized calculus and its normalization/metatheory. Start with its core type and linear-judgment files (commonly types.agda and linear.agda). Read its normalization development when designing evaluation preservation, cut elimination, or normalization proofs. A full copy of normalize.agda is not required merely to share the syntax and typing interface, but a normalization theorem is important if your goal includes a metatheoretically justified evaluator.

For Bend-inspired ideas, the crucial lesson is not simply “add a quantity annotation.” The usage algebra, dead/live checking, duplicability gate, recursion discipline, and operational semantics form one coordinated system. The current two-constructor occurrence marker captures only a small affine fragment of that design.

## Build and CI

The project pins one Agda2HS toolchain and its bundled minimal Agda/Haskell base library. It does not use the Agda standard library. The learner is extracted to Haskell and checked with GHC. The theorem module is checked with Agda2HS backend generation disabled; it is not currently extracted as Haskell.

The CI orchestration uses SCsh to launch the theorem check and learner extraction concurrently, wait for both, and run the GHC check only after both succeed. Separate cache roots prevent the concurrent Agda2HS invocations from racing while initialising shared compiler caches.

~~~sh
nix develop .#agda-ci
scsh -s scripts/agda-ci.scm
~~~

For a direct sequential learner check:

~~~sh
nix develop .#agda-ci
agda2hs FullCoupled/CanonicalLearnerMonolith.agda -o build/agda2hs
ghc -fno-code -fforce-recomp -i./build/agda2hs \
  -odir build/ghc -hidir build/ghc \
  build/agda2hs/FullCoupled/CanonicalLearnerMonolith.hs
~~~

The CI checks establish typechecking and generated-Haskell type correctness for the configured targets. They do not prove postulated axioms, global affine usage, numerical accuracy, training quality, or physical adequacy.
