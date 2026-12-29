# Quantum Mechanics Caps How Stiff Matter Made of Electrons and Nuclei Can Be

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PNHQZ.FNWLQ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25734223  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25592988  
**Hexagon Math:** https://hexagonmath.org/2612.07196

## Abstract

How strongly can matter resist compression? We prove a general upper limit, and we know of no earlier law of this kind. It holds for nonrelativistic electrons and nuclei with Coulomb forces, in equilibrium, in any phase and at any temperature and density. The adiabatic bulk modulus of such matter can exceed that of a monatomic ideal gas at the same positive pressure only through Coulomb attraction, and by at most one ninth of the magnitude of the Coulomb energy density. The proof takes a few lines. The interior of the Sun, in the standard solar model, comes close to the limit, and ordinary solids stay far below it. Two known states on one isentrope confine the pressure at every density between them. For hydrogen at the entropy of Jupiter, two states at 200 GPa and 32 TPa, if known exactly, leave a range of about 7 percent near 4 g/cm$^3$, where older laws leave a factor of three. Limits also hold for the shear modulus, averaged over directions, and in Newtonian gravity for the lowest radial frequency of a stable, spherical, nonrotating star that is made of such matter and has no pressure at its surface.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/main/lean

The main theorems are checked with lake comparator using nanoda 0.4.32. All numbered results of the paper (Theorems 2.1, 2.7 and 3.1, Corollaries 2.2, 2.4, 2.5 and 2.6 and Proposition 2.3) are proved in Lean, with no step of this paper assumed. They are stated for density matrices of N point charges in a bounded region, and for spherical stars and planets. Corollary 2.2, the upper bound of Corollary 2.4 and Corollary 2.5 hold for every energy curve that obeys the law of Theorem 2.1. One result of the literature is an explicit hypothesis, only for the law of matter in bulk: the free energy per particle has a limit for large systems. For neutral nonrelativistic electrons and nuclei this is a theorem of Lebowitz and Lieb (Phys. Rev. Lett. 22, 1969, and Adv. Math. 9, 1972); it is not proved here. The spectral theorem for the kinetic energies is proved, and so are, for nonrelativistic particles, the lower bound of the Hamiltonian and the finite Coulomb energy. The relativistic Hamiltonian is assumed to be bounded below, as in the paper; Theorem 2.7 asks for this also in slightly strained regions. Relativistic free energies and the energy per particle in bulk are assumed to be finite. The forms with the Coulomb energy, (2.5), (2.6) and Theorem 2.7, are for a state that reaches the least energy. Radiation and the classical crystal enter by their equations of state. That no constant smaller than 1/9 is possible is proved for one electron and one proton in a cube at S = 0, and for other matter if a state with the lowest kinetic energy has a negative Coulomb energy. With a further energy that scales like 1/length the total energy is assumed to be bounded below. Not formalized: the statement on 1/9 for any number of electrons and protons and for hydrogen in bulk, a magnetic field that is frozen into the matter, the crystal as a limit of large masses, the ultrarelativistic gas, the lower bound of Corollary 2.4, Corollary 2.6 and Theorem 2.7 for matter in bulk, the simpler choice of k_1, the moduli as speeds of sound, the choices (ii) and (iii) and the shear modulus of the classical crystal in Section 2.5, that the lowest squared frequency of a star is an eigenvalue (Lean has the infimum of the ratio in step 2 of the proof of Theorem 3.1), Table 1, Section 4 and Appendix A, among them the numbers of the abstract on hydrogen.

**Version 3 of the paper.** The Lean proofs in `lean/` were made for version 1. Version 2 has the same text, apart from the dates and the link to Lean. The theorem numbers of Sections 2 and 3 are the same in version 3, so the proofs cover its numbered results in the same way, with the inputs and exceptions listed in `lean/README.md`. Theorem 1.1 of version 3 puts Theorem 2.1 and Corollary 2.2 together.

What differs from the words in `lean/README.md` and `lean/WHAT_TO_READ.md`:

- Version 3 prints the hypotheses that the Lean proofs use: in Theorem 2.7, for the relativistic kinetic energy, the Hamiltonian is bounded below on the strained regions with a strain near 1; around (2.5) and (2.6), a state reaches the least energy; with a further energy, the total energy is bounded below; for matter in bulk, the energy per particle is finite and, for the relativistic kinetic energy, so are the free energies of finite systems.
- The comparison with real matter is now Section 4 and Appendix A. Appendix B holds step (4) of the proof of Theorem 2.7, and Appendix C holds the proofs that the bounds of Corollary 2.5 and the constant 1/9 are the best ones.

**Not in Lean, new in version 3:** the statement in Section 2.3 (proved in Appendix C) that the shortfall from 1/9 has a finite integral over the logarithm of the density, and the statement in Sections 1 and 2.3 that, for nonrelativistic particles, the Coulomb attraction grows at most like $V^{-1/3}$ under adiabatic compression. Lean proves that the constant 1/9 is the best one for one electron and one proton in a cube, and for other matter under the hypothesis named in `lean/README.md`; it does not prove this for hydrogen in bulk.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000212&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stiffness_limit_of_matter/

## Contents

- `paper/stiffness_limit_of_matter_v3.pdf`: the paper (v3, 24 pages).
- `paper/stiffness_limit_of_matter_v3.tex`: its LaTeX source.
- `paper/figures/front_law.pdf, paper/figures/front_between.pdf, paper/figures/idea.pdf, paper/figures/near_ideal_gas.pdf, paper/figures/two_states.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stiffness_limit_of_matter/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_stiffness_limit_of_matter/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 08:31:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981416** (`2026-12-24 08:58:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stiffness_limit_of_matter/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_stiffness_limit_of_matter/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 13:15:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981434** (`2026-12-24 13:33:11 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stiffness_limit_of_matter/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_stiffness_limit_of_matter/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 00:58:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982087** (`2026-12-29 01:12:09 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
