# Agda2HS learner and finite rational SED development

This repository contains two deliberately self-contained Agda monoliths. They share a closely related affine proof-calculus fragment, but they have different jobs and different compiler profiles.

## The two monoliths

### `FullCoupled/CanonicalLearnerMonolith.agda`

This is the executable fixed-point learner.

Its main layers are:

1. **Encoded object-language types.** `Depth`, `Ty`, and `Env` represent integer, function, product, variable, and universal types. The erased `El` family and rewrite equations interpret those codes.
2. **Synthetic computability interface.** `qStep`, `qSmn`, and `qPair` are abstract machine/specialization operations. `canonCT` and `canonDC` are postulates returning double-negated existence.
3. **Polarized affine proof calculus.** `𝕋`, `Ctx`, `SplitOcc`, context splitting, and `_⊢_` form an object-level sequent calculus.
4. **Bounded evaluator and arithmetic.** `Heap`, `unwindAcc`, and `applyHeadAcc` implement a fuel-bounded application-spine evaluator. Fixed-point kernels provide the numerical operations.
5. **Learner state transition.** `Model`, `initModel`, and `stepModel` encode the WHBF / standard Nature-CNN / state-independent LSTM / IQN learner update, including `reluAff` and the parameter/recurrent-state updates. The source comment names the LSTM/IQN architecture, but it does not define named `dueling` or `expected SARSA` specifications; those labels need a separate mathematical contract before they can be claimed as proved properties.

The model transition is executable source code. The CI checks type correctness, Agda2HS extraction, and generated Haskell typechecking. These checks do not prove convergence, training quality, correspondence with a separate mathematical RL specification, or the truth of the synthetic-computability postulates.

### `FullCoupled/TheoremsMonolith.agda`

This is the finite exact-arithmetic and mathematical-foundations development.

Its main path is:

- finite vectors/lists and constructive lookup lemmas;
- `Conat` and `ConatStream`, giving productive infinite observations with finite-prefix computation;
- signed-digit `Codyadic` codes and an abstract setoid-field interface;
- an abstract `RationalRingInterface` and finite rational sums;
- rational four-vectors, Minkowski quadrance, Cayley-plane boost certificates, and momentum transitions;
- closed particle/field/source momentum exchange;
- finite cochain, Hodge, Maxwell, stochastic-ensemble, and zero-point-field structures;
- dependent world/motive records packaging finite consequences.

The main SED package is explicitly finite: sample, time, and mode indices are natural-number cutoffs. Its statistical and spectral assumptions are fields of `FiniteSEDVacuumAxioms`, supplied by a concrete model. The code derives finite consequences such as covariance symmetry, nonnegative variance, stationary covariance prefixes, and conservation consequences from the supplied certificates.

The two monoliths do not yet share one executable semantics. In particular, the theorem module does not prove that `stepModel` implements an SED law or that its learner state transition preserves the physical motive.

## What the shared affine fragment currently guarantees

Both files declare the same basic resource calculus:

- `■` marks an active occurrence; `□` marks a discardable occurrence.
- `SplitOcc` has left-active/right-discardable, left-discardable/right-active, and both-discardable cases.
- There is no active/active split constructor.
- `affineDrop` explicitly permits weakening.
- `var` marks the selected occurrence active and the other context entries discardable.

This is a genuine affine discipline **inside derivations of the object judgment**. It is not yet a global discipline for every Agda definition.

In particular:

- ordinary Agda function arrows remain unrestricted;
- `@0` means runtime erasure, not affine use;
- the learner's `dupInt` foreign primitive returns `(x, x)`;
- `split2` through `split8` are runtime copying/splitting helpers used by the learner;
- `optCert` certifies one sequent supplied to `magStreamStepAff`; it does not certify every learner operation.

The encoded `tAll` quantifier ranges over codes `a : Ty`. This gives polymorphism over the object-language type codes. It is not a quantifier over every possible Agda type in `Set`. Likewise, the synthetic `qStep` interface is not yet connected to the concrete `Heap` evaluator by a proved simulation theorem.

The two copies of the affine declarations are close to source-compatible, but there are small representation differences: the learner obtains its product through `Haskell.Prelude`, while the theorem monolith defines its own `_×_` record and uses `pair`. Matching names is a surface compatibility task; making the calculus govern program semantics is a separate type-system task.

## Rational SED scope and Codyadic codes

`RationalRingInterface` is an abstract algebraic contract. It specifies a commutative ring-like structure, but it does not itself implement rational numbers or provide a concrete executable `ℚ` instance. A concrete implementation must supply the carrier, operations, laws, and positivity structure.

The finite SED model records a rational mode grid, finite sample weights, finite time translations, covariance assumptions, the mode-energy covariance law, and a finite-band `ω³` spectral law. It does not establish the full continuum SED theory. In particular, the current comments and records leave out a sourced point-particle Lorentz-force system, self-consistent particle/field coupling and recoil, a continuous Lorentz-group action, spatial homogeneity/isotropy as a proved field law, exact continuum constants and limits, and a derivation of the stochastic/spectral assumptions from Maxwell dynamics.

This is therefore a meaningful **finite rational SED certificate framework**, not a literature-complete formalization of stochastic electrodynamics. The SED literature itself continues to discuss open problems, including hydrogen spectra and other non-quadratic systems.

Codyadic codes are not required for finite rational SED computation. A concrete exact rational implementation can compute finite sums, finite mode updates, and finite cochain laws intuitionistically using ordinary terminating arithmetic. Codyadic streams become useful when the model genuinely needs exact computable-real values, irrational constants, arbitrary real limits, or productive approximation of infinite real data. The current `CodyadicFieldInterface` is a contract, not a concrete implementation, and the finite rational SED modules do not depend on it.

Useful background:
- [Wildberger, “A Rational Approach to Trigonometry”](https://web.maths.unsw.edu.au/~norman/papers/RationalTrig.pdf) — exact quadratic geometry over fields.
- [Boyer, “Stochastic Electrodynamics: The Closest Classical Approximation to Quantum Theory”](https://doi.org/10.3390/atoms7010029) — a review of SED assumptions and scope.
- [Cole, “Entropy Considerations in Stochastic Electrodynamics”](https://doi.org/10.3390/physics6040075) — a 2024 review of entropy calculations and outstanding SED questions.
- [Santos, “On the analogy between stochastic electrodynamics and nonrelativistic quantum electrodynamics”](https://doi.org/10.1140/epjp/s13360-022-03500-1) — discusses agreement for quadratic Hamiltonians and limitations beyond them.
- [Cole, “Stochastic Electric Dipole Oscillator in a Nonuniform, Static Electric Field…”](https://doi.org/10.1007/s10701-026-00942-w) — a 2026 paper deriving the zero-point spectrum by a thermodynamic displacement argument for a dipole oscillator.
- [Cole, “Advanced computational methods for simulating the classical hydrogen atom in stochastic electrodynamics”](https://arxiv.org/abs/2610.22393) — an October 2026 preprint reporting improved 3D hydrogen simulations. It reports a strong reduction of numerical decay as frequency-grid resolution rises, but explicitly says its simulations do not prove that zero-point radiation eliminates all classical decay.

These recent works are useful updates, not a proof that SED is complete. The 2026 simulation is numerical evidence for a particular hydrogen model, not a derivation of the full theory or a verified continuum theorem. The current `RationalTrigonometryLawWitness` is also deliberately narrower than a full Wildberger formalization: it packages plane/space dot-cross quadrance identities and line-intersection residual laws. It does not state and derive the complete Pythagoras, Triple Quad, Spread, Cross, and Triple Spread law system, much less the broader projective and universal-geometry development. Rational trigonometry supplies an exact algebraic geometry style; it does not, by itself, provide the physical assumptions or completeness of SED.

## Target architecture for uniform synthetic affine semantics

The target is to make resource usage part of the semantics, rather than merely a neighboring proof declaration. That target is **not implemented by the current monoliths**.

A viable next design is one intrinsically typed object language, duplicated verbatim inside each self-contained file (or generated from one canonical source), with:

1. an unrestricted context for explicitly duplicable `Data` values and an affine context for resources;
2. syntax `Term Δ Γ A` whose constructors encode context splitting, weakening, and permitted data contraction;
3. semantic interpretation/evaluation defined from well-typed terms, not ordinary unrestricted function arrows masquerading as affine functions;
4. learner primitives registered with explicit input/output types and duplicability evidence;
5. theorem-side physical state transitions represented in the same language, with conservation and covariance statements proved about their interpreted transitions;
6. an interpretation or simulation theorem connecting the operational learner/evaluator with the synthetic machine interface.

Keep object-language universal quantification explicit (for example, `∀ A : Ty`). Do not infer Agda-level impredicativity or global affine guarantees from type-code rewrites. Rewrite rules control definitional computation; resource enforcement belongs in the typing relation and its semantic interpretation.

The intended reference for focused sequent structure is [Trebor-Huang/agda-linear](https://github.com/Trebor-Huang/agda-linear). Its README explains why focused derivations and syntax should align, and why left-rule applications create semantic/syntactic coherence problems. The current `SplitOcc` fragment is an affine adaptation of that general approach, not a complete port of the upstream development.

## Build and CI

The pinned Nix development shell supplies Agda2HS, its bundled minimal Agda/Haskell base library, GHC, SCsh, and the required shell utilities. The Agda standard library is not used.

Run the same CI sequence locally:

```sh
nix develop .#agda-ci -c scsh -s scripts/agda-ci.scm
```

The SCsh script launches the theorem typecheck and learner extraction concurrently. Each process receives a separate `XDG_CACHE_HOME`, avoiding races while Agda2HS initializes its base-library and Agda-data caches. GHC typechecks the extracted learner only after both Agda processes succeed.

For an isolated manual learner extraction and Haskell check:

```sh
nix develop .#agda-ci
agda2hs FullCoupled/CanonicalLearnerMonolith.agda -o build/agda2hs
ghc -fno-code -fforce-recomp -i./build/agda2hs \
  -odir build/ghc -hidir build/ghc \
  build/agda2hs/FullCoupled/CanonicalLearnerMonolith.hs
```

The theorem monolith is checked with Agda2HS's backend disabled; it is not currently extracted to Haskell. Its options do not include `--safe`, so CI does not claim a safe-mode check.
