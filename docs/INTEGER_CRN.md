# Integer CRN design contract

This repository uses paired common random numbers for ablation comparisons. It does not add an ensemble, replay buffer, or second learner.

## Generator

`test/CRNPhilox.hs` is a pure integer reference for Philox4x32-10. It uses fixed-width `Word32`/`Word64` arithmetic and checks the published zero-key/zero-counter known-answer vector. It is a test/reference module, not yet wired into the Agda learner runtime.

## Address contract

Treat the four counter words as stable logical coordinates:

1. replicate-local episode or trajectory coordinate;
2. timestep or update coordinate;
3. subsystem/domain tag;
4. layer/component/sample coordinate.

Use one key per independent replicate. Reuse the same key and the same logical counter in every paired ablation. Use distinct domain tags for environment, action sampling, NoisyNet persistence, NoisyNet innovation, IQN quantile sampling, Munchausen action sampling, and evaluation.

Counter words are 32-bit. Callers must define checked packing or an explicit multiword extension for coordinates that can exceed `Word32`; silent truncation is not an acceptable identity policy.

## Learned NoisyNet persistence

Persistence and innovation are separate random domains. Paired runs reuse both addressed draws. The learned persistence parameter remains part of the model state and determines the persistence transform; it must not be replaced by a fixed correlation coefficient.

The exact integer transform for learned lognormal persistence is not specified by this reference module. In particular, `quantmoid4`/`quantmoid4max` must not be asserted equivalent to `exp` or to a lognormal sampler without a domain-specific approximation statement and error bounds. Keep the transform outside the Philox core.

## CRN interpretation

Within a replicate, corresponding treatments reuse exogenous random inputs at matching logical addresses. Different replicate keys define independent experimental replicates. CRN reduces variance only when paired outcomes have useful positive covariance; report paired differences and their uncertainty.

## Scope

This contract establishes an integer, deterministic CRN reference and test vector. It does not yet claim that the production learner samples NoisyNet persistence, Gaussian innovations, IQN quantiles, or Munchausen actions from this generator. Those integrations require an explicit RNG key/counter state in the learner API and tests for each distributional transform.