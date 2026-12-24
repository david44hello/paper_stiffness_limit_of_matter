# Quantum mechanics caps how stiff matter made of electrons and nuclei can be

Lean 4 proofs of the numbered results of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25592988](https://doi.org/10.5281/zenodo.25592988)), those on matter for finitely many particles. For matter in bulk the main law and what follows from it are proved from the thermodynamic limit, which is a hypothesis. The lower bound of Corollary 2.4, Corollary 2.6 and Theorem 2.7 are not proved for matter in bulk. That lower bound is proved for finitely many nonrelativistic particles, with a number that is at most the density of kinetic energy of their ideal gas as input. That the value of the electrons alone, the simpler choice of the paper, is such a number is not proved.

How strongly can matter resist compression? For nonrelativistic electrons and nuclei with Coulomb forces in a closed container the adiabatic bulk modulus $`B_S`$ never exceeds $`2P - \tfrac29 E/V`$ wherever it exists, with the pressure $`P`$ and the energy $`E`$ counted from separated charges at rest. This follows from one fact: at fixed entropy, $`E V^{1/3}`$ is a concave function of $`V^{-1/3}`$. For relativistic particles the Hamiltonian is assumed to be bounded below, in the theorem on shear also in slightly strained regions.

## What is in this repository

- `lean/`: the Lean 4 library, the file with the compared statements, and a guide.

`lean/RegistryChallenge.lean` has the definitions and the theorems. It imports Mathlib only. The library in `lean/StiffnessLimit/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible. [`lean/README.md`](lean/README.md) says what is proved, what is assumed and what is not in Lean.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
