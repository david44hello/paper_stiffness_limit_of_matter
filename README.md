# Quantum Mechanics Caps How Stiff Matter Made of Electrons and Nuclei Can Be

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/PNHQZ.FNWLQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25601211  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25592988

## Abstract

How strongly can matter resist compression? We know of no general law that sets a limit, and prove one. For nonrelativistic electrons and nuclei with Coulomb forces, in any phase and at any temperature and density, the adiabatic bulk modulus in equilibrium, wherever it is defined, never exceeds $2P-\tfrac29E/V$, where $P$ is the pressure and $E/V$ the energy density counted from separated charges at rest. In other words, only Coulomb attraction can make such matter stiffer than a monatomic ideal gas at the same pressure, and by at most one ninth of the density of Coulomb energy. Averaged over directions, the shear stiffness and the stiffness that sets the speed of sound obey limits of the same kind, a rigorous counterpart, valid under pressure, to a much discussed estimate of the greatest possible speed of sound. The proof takes a few lines and rests on quantum mechanics and Coulomb's law alone: at fixed entropy, $EV^{1/3}$ is a concave function of $V^{-1/3}$. The limit of the bulk modulus also holds with thermal radiation, with Newtonian gravity and, where the energy is bounded from below and large systems have a thermodynamic limit, with relativistic kinetic energy. A nonrelativistic monatomic ideal gas, thermal radiation and a classical Coulomb crystal reach it, so no limit of this form that covers these three systems has better constants. The Sun comes close to the limit: in a standard model, with the usual estimate of the Coulomb energy, 97 percent of the mass has more than 99 percent of the stiffness that the law allows. In shocked deuterium the measured speed of sound is 75 to 87 percent of what the law allows at the same pressure and density, with errors of about ten percent. The law makes predictions where experiments do not reach. Two known states of equal entropy bound the pressure at this entropy at all densities between them, without a model of the matter. For hydrogen at the entropy of Jupiter, two states at 200 GPa and 32 TPa leave near 4 g/cm$^3$ a range of about 7 percent if they are known exactly, and of about 19 percent if we allow for errors of about one percent and a small mismatch of entropy (for at least 95 percent of the random draws that the law allows). In Newtonian gravity, the fundamental radial tone of a stable, spherical, nonrotating star made of such matter, with no pressure at its surface, has a highest possible pitch, set by its binding energy and moment of inertia alone, and the standard model of a fully convective star rings within two percent of it. The limit is far from tight for ordinary solids, whose inner electrons dominate the energy.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_stiffness_limit_of_matter/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). All numbered results of the paper (Theorems 2.1, 2.7 and 3.1, Corollaries 2.2, 2.4, 2.5 and 2.6 and Proposition 2.3) are proved in Lean, with no step of this paper assumed. The results on matter are proved for N point charges in a bounded region, with density matrices as states, and Theorem 3.1 for spherical stars and planets. Corollary 2.2, the upper bound of Corollary 2.4 and Corollary 2.5 hold for every energy curve that obeys the law of Theorem 2.1, so also for matter in bulk. The lower bound of Corollary 2.4 is proved for N nonrelativistic particles, with k_1 the density of kinetic energy of their ideal gas at the same entropy, as in the paper. One result of the literature is a hypothesis, only for the law of matter in bulk: the free energy per particle has a limit for large systems. For neutral nonrelativistic electrons and nuclei this is a theorem of Lebowitz and Lieb (Phys. Rev. Lett. 22, 1969, and Adv. Math. 9, 1972). The spectral theorem for the kinetic energies is proved, and so are, for nonrelativistic particles, the lower bound of the Hamiltonian and the finite Coulomb energy. The relativistic Hamiltonian is assumed to be bounded below, as in the paper; Theorem 2.7 asks for this also in slightly strained regions. Relativistic free energies and the energy per particle in bulk are assumed to be finite. The forms with the Coulomb energy, (2.5), (2.6) and Theorem 2.7, are for a state that reaches the least energy. Radiation and the classical crystal enter by their equations of state. That no constant smaller than 1/9 is possible is proved for one electron and one proton in a cube at S = 0, and for other matter if a state with the lowest kinetic energy has a negative Coulomb energy. With a further energy that scales like 1/length the total energy is assumed to be bounded below. Not formalized: the statement on 1/9 for any number of electrons and protons and for hydrogen in bulk, a magnetic field that is frozen into the matter, the crystal as a limit of large masses, the ultrarelativistic gas, the lower bound of Corollary 2.4, Corollary 2.6 and Theorem 2.7 for matter in bulk, the simpler choice of k_1, the moduli as speeds of sound, the choices (ii) and (iii) and the shear modulus of the classical crystal in Section 2.5, that the lowest squared frequency of a star is an eigenvalue (Lean has the infimum of the ratio in step 2 of the proof of Theorem 3.1, and proves for fluid stars that no eigenvalue lies below it), Table 1, Section 4 and the appendix, among them all numbers of the abstract on the Sun, deuterium, hydrogen and convective stars.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000212&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stiffness_limit_of_matter/

## Contents

- `paper/stiffness_limit_of_matter_v2.pdf`: the paper (v2, 18 pages).
- `paper/stiffness_limit_of_matter_v2.tex`: its LaTeX source.
- `paper/figures/gamma_limit.pdf, paper/figures/two_states.pdf`: the figures.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
