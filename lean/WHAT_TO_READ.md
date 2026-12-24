# What to read

`RegistryChallenge.lean` has all definitions and the compared theorems in one file. The same definitions are in `StiffnessLimit/Defs/Basic.lean`, the theorems with their proofs in `StiffnessLimit/Paper/Main.lean`, and the steps in `StiffnessLimit/Proofs/`.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The objects

| Paper | Lean | How it is defined |
| --- | --- | --- |
| particles, statistics, spin | `Matter` | kinds of identical particles with mass, charge, number of spin states, fermions or bosons |
| density matrix, entropy | `MixedState`, `IsState`, `entropy` | a list of eigenvalues and orthonormal eigenfunctions, with the zero function where the eigenvalue is zero; `- k_B ∑ w ln w`, which may be infinite |
| `p_i²` with Dirichlet walls | `IsGradient`, `IsResolvent`, `IsSpectralMeasure` | limits of smooth functions with compact support in the region, the resolvent in the weak sense, the spectral measure by its integrals of `1/(x + r)` |
| kinetic energy | `IsKineticEnergy` | (NR) the mean of `ħ² abs(∇ψ)² / 2m`, (R) the integral of `√(xc² + m²c⁴) - mc²` with the spectral measure |
| `E(S, V)` | `energy` | the infimum of `Tr ϱH` over all states with entropy at least `S` in the region of volume `V` with the shape of `Ω` |
| `P`, `B_S` | `pressure`, `bulkModulus` | `- ∂E/∂V` and `- V ∂P/∂V` |
| strained state, classes `𝒞_F`, `E(F)` | `strainState`, `IsStrainClass`, `strainEnergy` | the image under `x ↦ Fx`, with the factor that keeps the norm; for `F` near `1` the class `𝒞_F` has states of `FΩ` with entropy at least `S`, among them the images of all states of `𝒞_1`; the infimum of their energies |
| averages over directions | `dirAverage`, `pairAverage` | integrals over the angles, divided by `4π` and `8π²` |
| star or planet | `Star`, `Star.IsEquilibrium` | profiles on `[0, R]`, bounded, positive and piecewise continuous density and bulk modulus |
| `ω₀²` | `Star.IsLowestFrequencySq` | the infimum of the Rayleigh quotient over all continuous displacements `ξ` with `ξ(0) = 0`, differentiable except at finitely many places, with a finite integral `∫ (r ξ')² dr` |

For at least one particle in a bounded open region that is not empty, and for every `S`, there are states with finite energies and entropy at least `S` (`states_of_every_entropy_exist`), so the infimum `E(S, V)` is not taken over an empty set. For a star in equilibrium the integral in the Rayleigh quotient exists for every displacement (`stiffness_integrable`). `witness_matter`, `witness_shear` and `witness_star` in the library show that the hypotheses of Theorems 2.1, 2.7 and 3.1 can hold together, for the first two in case (NR): two interacting particles, one free particle whose state follows the strain, and a uniform sphere of ideal gas.

## Lists and density matrices

The Lean theorems are about lists `ϱ` of eigenvalues `wₖ` and eigenfunctions `ψₖ`. Every density matrix has such a list, with the zero function where `wₖ = 0`. It can have several: in another order, with another orthonormal basis of an eigenspace, or with zeros in between. Entropy, kinetic energy and Coulomb energy are the same for all lists of one density matrix, so `E(S, V)` is the infimum over density matrices. This is a remark and not a theorem of the library, and no proof uses it.

Two theorems have a function or a class of lists as input. This is how density matrices enter there:

- **A further energy** (`matter_with_addition_obeys_law`). An energy `B(D, ·)` of density matrices in the region `D` gives the function `A D ϱ = B(D, ∑ₖ wₖ |ψₖ⟩⟨ψₖ|)`, which has the same value for all lists of one density matrix. If `B` becomes `a B` when the density matrix is dilated by the factor `1/a`, then `A` fulfils the hypothesis of the theorem, because the dilated list is a list of the dilated density matrix.
- **The admitted states** (`IsStrainClass`, Theorem 2.7). A class of density matrices for each strain `F` gives the class `𝒞_F` of all lists of its members. If the strained images of the density matrices for `F = 1` belong to the class for `F`, the same is true for the lists.

The theorems do not ask that `A` or `𝒞_F` treats all lists of one density matrix alike. For an `A` or `𝒞_F` that does not, they are statements about lists only.

## Where a proof takes another route than the paper

1. **Theorem 2.7, case (R).** The paper solves the equation `XD + DX = X_F² - X²`. Here the square root is written as `√y = (1/π) ∫ s^(-1/2) y/(y+s) ds`, and for each `s > 0` the number `s ⟨ψ, p²/(p² + s) ψ⟩` is the minimum over `u` of `q(u) + s abs(ψ - u)²`, where `q` is the quadratic form of `p²`. The minimiser of the unstrained problem, strained, is a trial function for the strained one. The bound has the same leading term, with mean `pv/2`.
2. **Traces.** That the mean of the second-order term is `pv` is not computed from the state. It follows from the bound itself, because it touches the energy along dilations.
3. **Theorem 2.1.** The infimum is compared state by state from one region to the other, without a formula for `E/a` as an infimum over one fixed set.
4. **The bound of the bulk modulus in Theorem 2.7** follows from the concave function of Theorem 2.1 for one state and not from step (6).
5. **Theorem 3.1.** The lowest frequency of the uniform sphere is found from an identity with a square and not from the number of nodes.

## Hypotheses

- **Case (R): the Hamiltonian is bounded below.** The paper assumes this. In case (NR) it is proved (`nonrelativistic_bounded_below`). Theorem 2.7 asks for it in all regions `FΩ` with `F` near `1`; the paper names only the regions `LΩ`.
- **A state of least energy exists** where the statement speaks about its Coulomb energy: (2.5), (2.6) and Theorem 2.7.
- **Matter in bulk:** the free energy per particle has a limit for large systems. For neutral electrons and nuclei in case (NR) this is a theorem of Lebowitz and Lieb, the only result of others that is a hypothesis here (in `IsBulkLimit`). The energy per particle `e(s, v)` is assumed to be finite at every `v > 0`. It is the supremum over `T > 0`; the paper writes `T/b ≥ 0`.
- **The free energy is finite** in case (R), for the statements about `F` and about matter in bulk. In case (NR) this is proved.
- **"Wherever `B_S` exists"** means in most theorems that `E` is differentiable near `V` and `∂E/∂V` is differentiable at `V`. In the theorems on the constant 1/9 it has a wider sense: the pressure is the one-sided derivative of the energy, which always exists.
- **Further energies** (`matter_with_addition_obeys_law`): the total energy with the addition is bounded below at every volume.
- **The constant 1/9** (`one_ninth_is_best`): a state reaches the lowest kinetic energy, and its Coulomb energy is negative. For one electron and one proton in a cube this is proved (`one_ninth_electron_proton`). Both theorems are in case (NR) at entropy `S = 0`.
- **Star:** density and bulk modulus are bounded, positive and continuous except at finitely many radii. The matter obeys `B_S ≤ 2P - (2/9)u` and `u ≤ 3P` at each place. Theorem 3.1 of the paper asks for the same. That matter in local equilibrium does so, by Corollary 2.2, is said in the paper and is not a theorem here.

## What is not formalized

1. A magnetic field that is frozen into the matter. It changes the kinetic energy, so `matter_with_addition_obeys_law` does not cover it.
2. The crystal of classical point charges as the limit of large masses, and that its energy is `-A V^(-1/3)` with `A > 0`. Proposition 2.3 takes this formula.
3. Black-body radiation enters by its formula for a large cavity, and the exponent `(32 - 24β - 3β²)/(24 - 21β)` of a gas with radiation (Section 3), where `β` between 0 and 1 is the share of the gas in the pressure, is taken as given. That an ultrarelativistic gas has `E = A V^(-1/3)` (Introduction, (a)) is not proved.
4. That the thermodynamic limit exists, also for free particles in case (R).
5. For matter in bulk the library has the law and what follows from it: Corollary 2.2, the upper bound of Corollary 2.4, and Corollary 2.5. The lower bound of Corollary 2.4, Corollary 2.6 and Theorem 2.7 are for `N` particles in a region. The remark on the constant 1/9 is proved for one electron and one proton in a cube, and for other matter under the hypotheses of `one_ninth_is_best`. It is not proved for hydrogen in bulk.
6. That the value `k₁` of the electrons alone at zero temperature is a lower bound of the density of kinetic energy.
7. The moduli as speeds of sound, `M = B_S + (4/3)μ` in isotropic matter, and the choices (ii) and (iii) of the admitted states before Theorem 2.7. Of the two cases of equality the first is proved (`shear_equality`), the classical crystal is not.
8. That `ω₀²`, the infimum of the Rayleigh quotient, is the lower end of the spectrum of the radial oscillations, and that it is an eigenvalue. These are cited facts (Ledoux and Pekeris, Chandrasekhar). The library proves for fluid stars that no eigenvalue lies below it. Modes are defined for fluid stars only.
9. Table 1, Section 4 and the appendix.
