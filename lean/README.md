<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Scope.** The three-dimensional fin threshold is proved directly for the normalized variational problem and for its dimensional form in scaled coordinates. The library also proves the sharp gradient constant and the reduced charging optimum. For Theorems 1 through 5 the full passages from the original partial differential equations and domain hypotheses remain open in Lean. The table identifies the proved formulations and their additional inputs. The Lions–Magenes and Temam time-trace result in Lemma 2.1, Reynolds transport and anisotropic first variation are explicit hypotheses where used. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved statements match the separately stated targets. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_melting_freezing_laws/
<!-- LIVE-LINKS-END -->

# Melting and freezing laws

Lean companion to “Metal Fins Minimize a Melting Slab's Latent-Heat Resistance Only If They Conduct Over Twice as Well as the Melting Material”

Dave Goel · [Version 1 of the paper](https://doi.org/10.5281/zenodo.25771424)

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_melting_freezing_laws).

**What the threshold means.** In the normalized Dirichlet problem take a slab of height one with a nonempty bounded open planar cross-section, conductivity ratio above one, and a fixed metal fraction strictly between zero and one. Compare a design with all the melting material next to the hot wall against all binary designs given by globally Borel-measurable indicators. A design with strictly lower latent-heat resistance exists exactly when the metal conducts more than twice as well as the melting material. Above that threshold, [ever finer plates](Melting/Refinement.lean) approach the minimum of the slice problem. No binary design attains it.

For every conductivity ratio above one, the library proves the one-dimensional minimum and uniqueness of its profile up to equality almost everywhere. [The three-dimensional theorem](Melting/Headline.lean) constructs the energy space and proves the threshold for the Dirichlet supremum on globally C² tests with zero bottom trace over every nonempty bounded open planar cross-section. [Dimensional](Melting/Dimensional.lean) proves that in coordinates scaled by height H, the dimensional supremum is the normalized resistance multiplied by m²AH³/kp. Here m is volumetric latent heat, A is physical cross-sectional area and kp is the conductivity of the melting material.

## Scope and assumptions

The [claim map](CLAIM_MAP.tsv) lists 37 statements. Twenty-one use only the mathematical data in their statements. Sixteen are marked `PROVED GIVEN` and use additional analytical inputs, listed in the [guide](WHAT_TO_READ.md) and specified in [Definitions](Melting/Definitions.lean) and the [theorem signatures](RegistryChallenge.lean). External inputs such as the time-trace existence theorem, Reynolds transport and the anisotropic first variation are not proved here. Both sets of proofs use only Lean's standard axioms. A proof with hypotheses establishes the conclusion whenever the hypotheses hold.

| Paper result | What is proved | Main inputs |
| --- | --- | --- |
| Lemma 2.1 | Uniqueness, all-time order bounds and closed hitting sets | Existence of the continuous representative from the Lions–Magenes and Temam time-trace result |
| Lemma 3.1 | The L² norm of the vertical derivative of the vertical velocity is at most half the L² norm of the full Jacobian. The factor is sharp on every nonempty open subset of three-space. | H¹₀ membership by smooth approximation and zero divergence. The library also treats horizontally periodic rectangular cells with no slip on both walls. |
| Theorem 1 | Projected melting and breakthrough bounds, both heating directions and limiting constants | Vertical weak balance, energy inequalities, time and wall traces, smooth divergence tests and, at the bottom, divergence-free Sobolev derivative data. Breakthrough uses zero opposite-face trace. The time corollary needs positive buoyancy and zero initial kinetic energy. The limiting claim uses the classical front relation. |
| Theorem 2 | Conditional finite-time identity and bounds. Normalized and dimensional variational slice floors, three phases, transition derivatives, non-attainment above two at positive metal fraction and recovery | The finite-time result takes weak equations and Sobolev test data. The general formulations take a realization or complementary principle. The direct normalized infimum and rectangular construction require neither. |
| Theorem 3 | Both projected porous-flow ceilings and the conduction, Darcy, Brinkman and top-heating cases | Product slab, weak and energy inequalities, section and trace data, smooth divergence tests and, at positive Brinkman viscosity, Sobolev derivative data. The top result uses zero initial kinetic energy and an initial top moment below one. |
| Theorem 4 | Conditional entropy and exergy balances, dissipation floors, saturation and strictness. Direct expansion for the equal-leg sensible slab with alternating flux and the penalty in the reduced sharp-front model | Periodicity, accounting, conductive evolution, phasewise calculus in the regular case or the paper's assumed weak Clausius inequality |
| Theorem 5 | Conditional driven balance, finite dissipation, area estimates and endpoint tests in the given test space | Phase laws, transport including phase heat and the solid indicator for fixed tests, first variation, Green identities and the elliptic test problem |

The evolution estimates use the stated solution and test-space data. [SobolevFlow](Melting/SobolevFlow.lean) derives the velocity estimates from Lemma 3.1 for both flow problems, including periodic side conditions. It also derives zero slice flux from smooth tests of the no-flux divergence equation. The identification of the energy completion with the usual mixed-boundary space and the construction of physical coordinates are external. The library constructs examples for both heating orientations on a unit-square cross-section, a bottom-heated Darcy example with porosity one, and an explicit periodic sensible cycle. General existence of moving-boundary solutions and the construction of all Sobolev and geometric data from domain regularity remain outside the formalization. The comparisons with simulations and published data are not formalized. The reduced sharp-front problem is posed separately from bounded-temperature cyclic operation.

## Check the proofs

Use Linux with the pinned Lean 4.37.1 toolchain, Git, Python 3, Bash and Bubblewrap. From this directory run

```sh
lake exe cache get
bash scripts/check.sh
```

The final confirmation from Comparator is `Your solution is okay!`.

The [implementation](Melting.lean) imports the proof modules. [RegistryChallenge](RegistryChallenge.lean) contains the definitions and 37 statement bodies left blank for comparison. [RegistrySolution](RegistrySolution.lean) imports the implementation without importing those blanks. [PrintAxioms](PrintAxioms.lean) reports dependencies. Comparator checks the formal statements against each other. Reading the mathematical correspondence with the paper is a separate task.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
