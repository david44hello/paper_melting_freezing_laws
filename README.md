# Metal Fins Minimize a Melting Slab's Latent-Heat Resistance Only If They Conduct Over Twice as Well as the Melting Material

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/WKRNZ.VWGKJ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771424  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771423

## Abstract

Materials that melt can store much heat, but paraffin and similar materials conduct it badly, so engineers add metal fins and foams. What is the best that the metal can do? Take a slab that is heated from one face and contains a given volume fraction φ of a metal that conducts r times as well as the melting material. The latent-heat resistance of an arrangement bounds its time of complete melting from below and, with a correction for sensible heat, its mean melting time from above. We find, in closed form, the smallest value of this resistance over all three-dimensional arrangements of the metal. For 1 < r ≤ 2 fins are never optimal: the best place for the metal is behind the melting material, where it carries no heat. For r > 2 thin fins with ever finer spacing approach the smallest value, and no arrangement attains it. If φ is below φ_c = (r − 2)/(2(r − 1)), the fins become thinner by an explicit inverse-square formula; for φ ≥ φ_c they have constant thickness, and for φ > φ_c a cap of pure metal closes them. The proof tests the heat balance with functions that are fixed to the heated wall, so the moving boundary between solid and liquid never has to be known. The same method gives three more laws for bounded three-dimensional containers. When a slab melts from below, natural convection in the melt cannot raise the mean melting rate above an explicit ceiling of order Ra^(1/2) in the Rayleigh number, whatever shape the melting front takes. When it melts from above and starts at rest with little heat, the ceiling does not depend on Ra. For melting in metal foams, one ceiling covers conduction, Darcy flow and Brinkman flow. When heat is stored and released periodically by conduction, the dissipation has an explicit floor, and in the reduced one-dimensional problem with a sharp melting front the best possible charging dissipates exactly 4/3 times its share of the floor. A fifth law follows from the balance of free energy: an isotropic crystal that grows in the interior of a melt, with everything at the temperature of the cold wall at the start, gains at most the area 2/R* per unit of new solid volume, where R* is the critical nucleation radius. The laws for convection hold for weak solutions with the usual energy inequalities, and the law for crystals holds for smooth evolutions up to the first change of topology. We compare all five laws with simulations, and four of them with published data.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_melting_freezing_laws/tree/main/lean

A Lean 4 formalization of the mathematical model statements for version 1 is in [`lean/`](https://github.com/david44hello/paper_melting_freezing_laws/tree/main/lean) (Lean 4.37.1 and Mathlib; checked with Lean 4, `lake comparator`, and `nanoda`, with no custom axioms).

- **Scope (37 statements: 21 direct, 16 conditional):** The three-dimensional fin threshold is proved directly for the normalized variational problem and for its dimensional form in scaled coordinates, along with the sharp gradient constant (Lemma 3.1) and the reduced charging optimum. Sixteen statements (marked `PROVED GIVEN` in [`lean/CLAIM_MAP.tsv`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/lean/CLAIM_MAP.tsv)) are conditional on external analytical results assumed as explicit hypotheses — specifically the Lions–Magenes and Temam time-trace existence theorem in Lemma 2.1, Reynolds transport, and anisotropic first variation (not proved in Lean). No step of this paper's own proof is assumed as a hypothesis or axiom.
- **Outside the formalization:** For Theorems 1 through 5, the full passages from the original partial differential equations and domain hypotheses, general existence of moving-boundary solutions, and the construction of all Sobolev and geometric data from domain regularity remain open in Lean. The numerical simulations and comparisons with published experimental data are not formalized.
- See [`lean/README.md`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/lean/README.md), [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/lean/CLAIM_MAP.tsv) for the full statement table, exact hypotheses, and verification commands.

## Contents

- `paper/melting_freezing_laws_v1.pdf`: the paper (v1, 35 pages).
- `paper/melting_freezing_laws_v1.tex`: its LaTeX source.
- `paper/fig1_rb_and_darcy_bounds.pdf`, `paper/fig2_composite_3phase_opt.pdf`, `paper/fig3_cyclic_battery_ramp.pdf`, `paper/fig4_dendrite_3d_ceiling.pdf`: the figures.
- `lean/`: Lean 4 formalization (37 statements: 21 direct, 16 conditional).
- `LICENSE`: repository license terms.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
- The Lean 4 formalization and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:08:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982234** (`2026-12-30 01:29:14 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_melting_freezing_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (96 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:25:47 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
