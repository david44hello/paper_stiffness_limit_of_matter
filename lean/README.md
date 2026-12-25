<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000212](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000212&version=1).**

The formalized main theorems are proved, given cited theorems from the literature and a short step of this paper's own proof (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stiffness_limit_of_matter/
<!-- LIVE-LINKS-END -->

# Quantum mechanics caps how stiff matter made of electrons and nuclei can be: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_stiffness_limit_of_matter).

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stiffness_limit_of_matter/


Checked with lake comparator and nanoda.

Theorem numbers as in version 1 of the paper.

**Proved.** The numbered results, those on matter for finitely many particles: Theorem 2.1, Corollary 2.2, Proposition 2.3, Corollaries 2.4, 2.5 and 2.6, Theorem 2.7 and Theorem 3.1. They are stated for density matrices of `N` point charges with spin and statistics in a bounded region with Dirichlet walls, for the kinetic energies (NR) `p²/2m` and (R) `√(p²c² + m²c⁴) - mc²`, and for spherical stars and planets in Newtonian gravity without pressure at the surface. Corollary 2.2 without its isothermal part, the upper bound of Corollary 2.4 and Corollary 2.5 are stated for every curve that obeys the law of Theorem 2.1, so they cover `N` particles, matter with radiation and matter in bulk. The isothermal modulus is treated for matter in bulk only. The lower bound of Corollary 2.4 is for `N` nonrelativistic particles, with `k₁` the density of kinetic energy of their ideal gas at the same entropy, as in the paper, or any smaller number. That the value of the electrons alone, the simpler choice of the paper for bulk matter, is a smaller number is not proved. The `ω₀²` of Theorem 3.1 is the infimum of the Rayleigh quotient. That this is the lower end of the spectrum of the radial oscillations is cited in the paper and not proved in Lean. Theorem 3.1 includes solid layers with a nonnegative, bounded, measurable shear modulus. The remarks on radiation, on further energies, on matter in bulk and on the constant 1/9 are proved in the form that [WHAT_TO_READ.md](WHAT_TO_READ.md) describes.

**One result of others is a hypothesis**, and only in the two theorems on the energy of matter in bulk (`bulk_obeys_law`, `bulk_with_radiation_obeys_law`): the free energy per particle has a limit for large systems. For neutral electrons and nuclei in case (NR) this is a theorem of Lebowitz and Lieb. The numbered results for `N` particles and for stars assume no result of others. The spectral theorem for the Dirichlet operators `p²`, and in case (NR) the lower bound of the Hamiltonian and the finiteness of the Coulomb energy and of the free energy, which the paper takes from the literature, are proved here.

**Other hypotheses.** In case (R) the Hamiltonian is bounded below, as in the paper; Theorem 2.7 asks for this in all regions `FΩ` with a strain `F` near `1`, the paper only in the regions `LΩ`. In case (R) the free energies of finite systems are finite. In Theorem 2.7 and in the forms with the Coulomb energy (2.5) and (2.6) a state reaches the least energy. The energy per particle of matter in bulk is finite at every volume; for the isothermal modulus the supremum `e(s, v) = sup_T [f + Ts]` is reached at a positive temperature and both curves are twice differentiable in volume. With a further energy the total energy is bounded below at every volume. In `one_ninth_is_best` a state with the lowest kinetic energy has a negative Coulomb energy; for one electron and one proton in a cube this is proved. The matter of a star obeys `B_S ≤ 2P - (2/9)u` and `u ≤ 3P` at each place, as in the paper. Radiation and the classical crystal enter by their equations of state.

**Not in Lean.** Section 4 and the appendix (comparison with real matter), Table 1, and the points in the last section of [WHAT_TO_READ.md](WHAT_TO_READ.md).

`RegistryChallenge.lean` is the one file with open proofs. It states the 37 compared theorems, with all definitions, for an independent check with `lake comparator`, which runs `nanoda` as a second kernel.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 44 distinct declarations across 42 mapped rows (10 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 45 files with about 16,000 lines. Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
