# Canonical Agda2HS learner and finite rational SED developments

This repository contains two substantial Agda monoliths with overlapping foundations and different purposes:

- FullCoupled/CanonicalLearnerMonolith.agda: executable fixed-point learner, heap-spine evaluator, encoded object-language types, synthetic computability interface, and an affine sequent-calculus fragment.
- FullCoupled/TheoremsMonolith.agda: arithmetic, finite data structures, conatural streams, Codyadic interfaces, rational spacetime algebra, exchange conservation, and finite stochastic-electrodynamics (SED) motive packages.

The two files currently duplicate common declarations. They are cross-compatible in broad shape, but are not yet factored through one shared core module.

## What the learner monolith does

The learner source is organised in layers:

1. Agda2HS boundary. It imports the Agda2HS prelude and binds selected integer operations to Haskell primitives: shifts, quotient, remainder, strict application, sequencing, and integer duplication.
2. Encoded object types. Depth, Ty, and Env define a small object-language type universe. El is an erased interpretation family whose rewrite equations reduce encoded integer, function, product, variable, and universal codes.
3. Synthetic computability interface. qStep, qSmn, and qPair describe an abstract step-indexed interpreter and specialization equation. canonCT and canonDC are postulated double-negated existence principles; they are assumptions, not derived theorems.
4. Affine proof calculus. Polarized formulas, contexts, occurrence marks, context splitting, and derivability define an affine object calculus. SplitOcc has active/discardable cases and excludes active/active splitting. affineDrop makes weakening explicit.
5. Executable evaluator and learner. A fuel/decrease-controlled heap-spine evaluator supports fixed-point arithmetic kernels and the stepModel transition. The latter composes feature processing, recurrent gates and state, quantile estimates, target/error calculations, and parameter updates.

### Important scope boundary: affine proof calculus versus runtime

The affine calculus is genuinely affine as an object-level derivation system. The surrounding Agda program is not yet a globally affine language.

Ordinary Agda arrows remain unrestricted. The foreign dupInt binding explicitly copies an integer, and split2 through split8 build runtime multi-use continuations from that operation. The erased optCert supplied to magStreamStepAff certifies one particular sequent; it does not certify every runtime copy in the learner.

Consequently, the current accurate description is an affine synthetic proof calculus embedded in an unrestricted Agda host, not a whole-program affine semantics. A uniform port requires an intrinsically typed program syntax or a modality/usage-indexed interface that controls every computational primitive and evaluator rule. Rewrite rules alone cannot impose variable-use restrictions.

## What the theorem monolith does

The theorem source repeats much of the learner's foundation, including encoded types, computability postulates, affine judgments, scalar duplication helpers, and evaluator machinery. It then develops several mathematical branches:

- Integer arithmetic and finite structures: explicit integer operations, vectors, finite lists, maps, tabulation, and lookup.
- Conatural codata: potentially unbounded horizons and streams, with executable finite-prefix observations.
- Codyadic representations: signed binary digit streams and shift structure, together with an abstract setoid-field interface.
- Rational geometry and spacetime: a parameterised rational-ring interface, rational four-vectors, Minkowski quadrance, Cayley-plane boost certificates, and momentum transitions.
- Closed exchange conservation: finite sequences of field/particle transfers, with conservation derived from the rational ring laws and per-transfer certificates.
- Dependent RSED motives: finite cochains, cochain-complex identities, normalized temporal-noise records, means/covariance, and a dependent context/world/motive assembly.
- Finite physical foundations: rational meshes and cochains, Hodge structures, Maxwell states, finite ensembles, covariance and stationarity properties, mode energy, finite spectral bands, and momentum exchange.

The SED developments are finite, axiom-parameterised mathematical models. Their records package assumptions about statistical laws, mode bases, spectrum, and field evolution. The source derives consequences from supplied structures and identities; it does not establish every physical premise from Maxwell's equations. In particular, the finite model is not a proof of a continuum limit, full Lorentz-force particle dynamics, complete continuous Lorentz symmetry, or empirical validation of SED.

### Are Codyads required?

No. Rational SED algebra can be developed constructively over an explicitly supplied rational field/ring interface. Rational coordinates, finite sums, finite cochains, and finite exchange proofs need no Codyadic representation.

Codyads become relevant when the intended model requires exact non-rational real quantities, convergent infinite expansions, or computable approximation/search over real-valued parameters. They are an optional extension of the rational theory, not a prerequisite for intuitionistic computation over rationals.

## Shared affine / impredicative / synthetic core: current status

The two monoliths currently share a duplicated pattern, not one integrated language semantics.

- Their affine context calculi are close enough for a common declaration-level specification and compatibility aliases.
- The current tAll code quantifies over codes a : Ty. This is encoded polymorphism over the object language, not an impredicative quantifier over every Agda type.
- qStepSmn is an SMN-shaped specialization equation. The current canonCT is a double-negated, unary function-code existence axiom; it is not by itself Forster's parametric Synthetic Church's Thesis.
- The current canonDC is an additional double-negated dependent-sequence existence assumption. It should be kept visibly separate from the parametric CT/SMN principle.
- Agda rewrite rules govern conversion/computation. They do not enforce affine use. Confluence checking is valuable for the rewrite system, but it is not a substitute for an intrinsic usage discipline.
- A genuinely uniform design should define one shared object-language syntax, typing judgment, usage algebra, evaluator, and interpretation. Both the learner transition and theorem-side executable operators should be represented in or certified against that syntax. Reusable mathematical propositions may live in an unrestricted zone; affine computational resources belong in an affine zone.

For an Agda port inspired by Trebor-Huang/agda-linear, begin with the minimal type and focused linear-judgment definitions (the equivalents of types.agda and linear.agda). Add the normalization development only when the port needs its particular normalization theorem or evaluation/normal-form correspondence. Do not import an entire upstream development merely for names or syntax. Preserve attribution and compare the actual rule sets before claiming a faithful port.

## Build and CI

The Nix flake pins Agda2HS, its bundled minimal base library, GHC, SCsh, and Nixpkgs. SCsh orchestrates the two independent Agda jobs concurrently. Each job gets a separate XDG_CACHE_HOME so Agda2HS setup/cache writes are isolated. GHC validation runs only after both Agda jobs succeed.

```sh
nix develop .#agda-ci
scsh -s scripts/agda-ci.scm
```

The CI workflow invokes the same script. The theorem module is checked with Agda2HS's backend disabled; the learner is extracted; generated Haskell is checked by GHC with -fno-code.

The workflow's former “safe theorem module” label was inaccurate: the theorem module does not enable Agda's --safe option. Passing CI establishes the configured typechecking/extraction checks, not consistency of postulates, physical validity, affine use of every runtime value, or semantic equivalence between the learner evaluator and the abstract qStep machine.
