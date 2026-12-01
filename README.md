# Canonical Agda2HS learner

`FullCoupled/CanonicalLearnerMonolith.agda` is the single source for the executable learner, its affine proof core, and its bounded heap evaluator. There are no parallel learner modules or repository-local arithmetic compatibility imports.

## Affine logic

The polarized formulas follow the structure of [Trebor-Huang/agda-linear](https://github.com/Trebor-Huang/agda-linear): positive and negative connectives, shifts, focused judgments, and context splitting. This adaptation records each context occurrence as active or discardable. `SplitOcc` controls how occurrences combine, and `affineDrop` makes weakening explicit in derivations.

A derivation certifies a judgment in this object calculus. It does not by itself prove affine use of arbitrary Agda runtime values.

## Executable learner

The same source contains:
- bounded type codes with erased decoding equations;
- explicit erased assumptions for the quantum enumerator and dependent-choice principles;
- signed fixed-width arithmetic, quotient, remainder, and bounded shifts;
- a fuel-bounded heap-spine evaluator;
- fixed-point model arithmetic, recurrent state updates, and the canonical learner transition.

The decoding and enumerability assumptions remain postulates. The build checks type correctness and extraction; it does not establish those assumptions, numeric accuracy, or training performance.

## Build

The project selects one compiler stack: the pinned Agda2HS distribution and its bundled minimal Haskell/Agda base library. No Agda standard library, Teal, Lua, Dhall, or local compatibility package is required.

```sh
nix develop .#agda-ci
agda2hs FullCoupled/CanonicalLearnerMonolith.agda -o build/agda2hs
ghc -fno-code -fforce-recomp -i./build/agda2hs \
  -odir build/ghc -hidir build/ghc \
  build/agda2hs/FullCoupled/CanonicalLearnerMonolith.hs
```

CI checks the independent theorem module under Agda's `--safe` and `--guardedness` options using the same Agda2HS distribution with extraction disabled. It then extracts the canonical learner and typechecks generated Haskell. The theorem module remains separate because its safe option profile differs from the executable learner's erasure and rewrite profile.
