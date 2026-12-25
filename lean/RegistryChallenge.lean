/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Quantum mechanics caps how stiff matter made of electrons and nuclei can be

The definitions and the compared theorems of the paper. This file imports Mathlib only and has open proofs. The library in `StiffnessLimit/` proves the theorems, in
`StiffnessLimit/Paper/Main.lean`. `E3` is space, integrals are Lebesgue integrals, `∫` of a function that is not integrable and `deriv` of a function that is not differentiable are 0 in
Lean, and so is `sInf` of an empty set or of a set without a lower bound. So the definitions and theorems below ask for integrability, differentiability and lower bounds where it matters.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

/-! ## Particles, wave functions and states -/

/-- Euclidean space of three dimensions. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The positions of `N` particles. -/
abbrev Config (N : ℕ) := Fin N → E3

/-- Wave functions of `N` particles, each with a spin label below `d`: for all spin labels a complex function of the positions. -/
abbrev Wave (N d : ℕ) := (Fin N → Fin d) → Config N → ℂ

/-- The two kinetic energies of the paper: (NR) `p²/2m`, (R) `√(p²c² + m²c⁴) - mc²`. -/
inductive Kinetic
  | nonrelativistic
  | relativistic

/-- `N` point particles of several kinds, with the constants of nature. Particles of the same kind are identical: they have the same
mass, charge and number of spin states, and they are fermions or bosons. `G` is Newton's constant if the gravity between the particles
is counted in the energy; `G = 0` is the setting of the paper. -/
structure Matter (N : ℕ) where
  /-- Planck's constant over `2π`. -/
  hbar : ℝ
  /-- Boltzmann's constant. -/
  kB : ℝ
  /-- The speed of light. -/
  c : ℝ
  /-- Newton's constant, or zero if gravity between the particles is left out. -/
  G : ℝ
  /-- A common upper bound for the numbers of spin states of all kinds. -/
  d : ℕ
  /-- The kind of each particle. -/
  kind : Fin N → ℕ
  /-- The mass of a particle of each kind. -/
  mass : ℕ → ℝ
  /-- The charge of a particle of each kind. -/
  charge : ℕ → ℝ
  /-- The number of spin states of each kind. -/
  spinStates : ℕ → ℕ
  /-- Whether the particles of a kind are fermions. -/
  fermion : ℕ → Bool
  hbar_pos : 0 < hbar
  kB_pos : 0 < kB
  c_pos : 0 < c
  G_nonneg : 0 ≤ G
  mass_pos : ∀ k, 0 < mass k
  spinStates_pos : ∀ k, 0 < spinStates k
  spinStates_le : ∀ k, spinStates k ≤ d

namespace Matter

variable {N : ℕ} (sys : Matter N)

/-- The mass of particle `i`. -/
def m (i : Fin N) : ℝ := sys.mass (sys.kind i)

/-- The charge of particle `i`. -/
def q (i : Fin N) : ℝ := sys.charge (sys.kind i)

/-- The strength of the pair potential: `q_i q_j`, and `- G m_i m_j` in addition if gravity between the particles is counted, as the paper allows. -/
def coupling (i j : Fin N) : ℝ := sys.q i * sys.q j - sys.G * sys.m i * sys.m j

/-- The kinetic energy `t_i(p)` of particle `i` with momentum `p`. -/
def t (κ : Kinetic) (i : Fin N) (p : ℝ) : ℝ :=
  match κ with
  | .nonrelativistic => p ^ 2 / (2 * sys.m i)
  | .relativistic => √(p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) - sys.m i * sys.c ^ 2

end Matter

variable {N d : ℕ}

/-- All particles are in the region `D`. -/
def box (N : ℕ) (D : Set E3) : Set (Config N) := {x | ∀ i, x i ∈ D}

/-- The open cube with sides of length one. -/
def unitCube : Set E3 := {x | ∀ α, x α ∈ Ioo (0 : ℝ) 1}

/-- The inner product of two wave functions. -/
def ip (φ ψ : Wave N d) : ℂ := ∑ s, ∫ x, conj (φ s x) * ψ s x

/-- The square of the norm of a wave function. -/
def normSq (ψ : Wave N d) : ℝ := ∑ s, ∫ x, ‖ψ s x‖ ^ 2

/-- Square integrable wave functions. -/
def IsL2 (ψ : Wave N d) : Prop := ∀ s, MemLp (ψ s) 2 volume

/-- Test functions: smooth, with compact support inside the region. -/
def IsTest (D : Set E3) (φ : Wave N d) : Prop :=
  ∀ s, ContDiff ℝ ∞ (φ s) ∧ HasCompactSupport (φ s) ∧ tsupport (φ s) ⊆ box N D

/-- The partial derivative with respect to the coordinate `α` of particle `i`. -/
def partialD (i : Fin N) (α : Fin 3) (φ : Wave N d) : Wave N d :=
  fun s x ↦ fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single α 1))

/-- `ψ` is in the form domain of the Laplacian in the position of particle `i`, with Dirichlet conditions at the walls of `D`, and `g` is
its gradient with respect to this position: test functions converge to `ψ`, and their gradients to `g`, in the mean square. -/
def IsGradient (D : Set E3) (i : Fin N) (ψ : Wave N d) (g : Fin 3 → Wave N d) : Prop :=
  IsL2 ψ ∧ (∀ α, IsL2 (g α)) ∧ ∃ φ : ℕ → Wave N d, (∀ n, IsTest D (φ n)) ∧
    (∀ s, Tendsto (fun n ↦ eLpNorm (φ n s - ψ s) 2 volume) atTop (𝓝 0)) ∧
    ∀ α s, Tendsto (fun n ↦ eLpNorm (partialD i α (φ n) s - g α s) 2 volume) atTop (𝓝 0)

/-- A mixed state (density matrix) `ϱ = ∑ₖ wₖ |ψₖ⟩⟨ψₖ|`, written by a list of its eigenvalues `wₖ` and eigenfunctions `ψₖ`. One density matrix can have
several lists. All definitions and theorems here are about lists, and every density matrix has one. -/
structure MixedState (N d : ℕ) where
  /-- The eigenvalues. -/
  weight : ℕ → ℝ
  /-- The eigenfunctions. -/
  wave : ℕ → Wave N d

/-- `ϱ` is a density matrix of the given particles in the region `D`: the eigenvalues are nonnegative with sum one, the eigenfunctions of the nonzero
eigenvalues are orthonormal, and all functions vanish outside the region, use only the spin states that exist, and have the symmetry of the particles.
Where the eigenvalue is zero, the function is zero, too. So a state of finite rank is included, and a function that does not belong to the state has no
influence on its energies. -/
structure IsState (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) : Prop where
  weight_nonneg : ∀ k, 0 ≤ ϱ.weight k
  weight_sum : HasSum ϱ.weight 1
  isL2 : ∀ k, IsL2 (ϱ.wave k)
  orthonormal : ∀ k l, ϱ.weight k ≠ 0 → ϱ.weight l ≠ 0 → ip (ϱ.wave k) (ϱ.wave l) = if k = l then 1 else 0
  support : ∀ k s, ∀ᵐ x, x ∉ box N D → ϱ.wave k s x = 0
  spin : ∀ k s, (∃ i, sys.spinStates (sys.kind i) ≤ (s i : ℕ)) → ∀ᵐ x, ϱ.wave k s x = 0
  exchange : ∀ k i j, i ≠ j → sys.kind i = sys.kind j → ∀ s, ∀ᵐ x : Config N,
    ϱ.wave k (s ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = (if sys.fermion (sys.kind i) then -1 else 1) * ϱ.wave k s x
  zero : ∀ k, ϱ.weight k = 0 → ϱ.wave k = 0

/-- The entropy `S(ϱ) = - k_B Tr ϱ ln ϱ`; it may be infinite. -/
def entropy (sys : Matter N) (ϱ : MixedState N sys.d) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (sys.kB * Real.negMulLog (ϱ.weight k))

/-- The image of a wave function under the strain `x ↦ F x` of all positions. For invertible `F` it has the same norm. -/
def strainWave (F : E3 →L[ℝ] E3) (ψ : Wave N d) : Wave N d :=
  fun s x ↦ ((|F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ψ s (fun i ↦ F.inverse (x i))

/-- The image `ϱ_F` of a state under the strain `F`. -/
def strainState (F : E3 →L[ℝ] E3) (ϱ : MixedState N d) : MixedState N d where
  weight := ϱ.weight
  wave := fun k ↦ strainWave F (ϱ.wave k)

/-! ## Energies -/

/-- `u = (p_i² + r)⁻¹ ψ`, where `p_i² = - ħ² Δ_i` with Dirichlet conditions at the walls of `D`: `u` is in the form domain and solves the
equation in the weak sense, against all test functions. -/
def IsResolvent (sys : Matter N) (D : Set E3) (i : Fin N) (r : ℝ) (ψ u : Wave N sys.d) : Prop :=
  ∃ g, IsGradient D i u g ∧ ∀ φ, IsTest D φ →
    (sys.hbar : ℂ) ^ 2 * ∑ α, ip (partialD i α φ) (g α) + (r : ℂ) * ip φ u = ip φ ψ

/-- `μ` is the spectral measure of the operator `p_i²` in the wave function `ψ`: a measure on `[0, ∞)` with total mass `⟨ψ, ψ⟩` and
`∫ dμ(x) / (x + r) = ⟨ψ, (p_i² + r)⁻¹ ψ⟩` for every `r > 0`. -/
def IsSpectralMeasure (sys : Matter N) (D : Set E3) (i : Fin N) (ψ : Wave N sys.d) (μ : Measure ℝ) : Prop :=
  μ univ = ENNReal.ofReal (normSq ψ) ∧ μ (Iio 0) = 0 ∧ ∀ r : ℝ, 0 < r → ∃ u, IsResolvent sys D i r ψ u ∧ (∫ x, (x + r)⁻¹ ∂μ) = (ip ψ u).re

/-- The mean `Tr ϱ t_i(p_i)` of the kinetic energy of particle `i` exists and is `K`. In case (NR) it is the mean of `ħ² |∇_i ψ|² / 2m_i`.
In case (R) it is the mean of `∫ t_i(√x) dμ(x)` with the spectral measures `μ` of `p_i²`, and `Tr ϱ |p_i|` is finite. -/
def IsKineticEnergy (κ : Kinetic) (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (i : Fin N) (K : ℝ) : Prop :=
  match κ with
  | .nonrelativistic => ∃ g : ℕ → Fin 3 → Wave N sys.d, (∀ k, IsGradient D i (ϱ.wave k) (g k)) ∧
      HasSum (fun k ↦ ϱ.weight k * (sys.hbar ^ 2 * (∑ α, normSq (g k α)) / (2 * sys.m i))) K
  | .relativistic => ∃ μ : ℕ → Measure ℝ, (∀ k, IsSpectralMeasure sys D i (ϱ.wave k) (μ k)) ∧
      (∀ k, Integrable (fun x ↦ √x) (μ k)) ∧ Summable (fun k ↦ ϱ.weight k * ∫ x, √x ∂(μ k)) ∧
      HasSum (fun k ↦ ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(μ k)) K

/-- The mean of `1 / |x_i - x_j|` exists and is `A`. -/
def IsPairMean (ϱ : MixedState N d) (i j : Fin N) (A : ℝ) : Prop :=
  (∀ k s, Integrable (fun x : Config N ↦ ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖)) ∧
    HasSum (fun k ↦ ϱ.weight k * ∑ s, ∫ x : Config N, ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖) A

/-- The mean Coulomb energy `Tr ϱ U`, `U = ∑_{i<j} q_i q_j / |x_i - x_j|`, exists and is `U`. If gravity between the particles is counted (`G > 0`), its
energy is included in `U`. -/
def IsCoulombEnergy (sys : Matter N) (ϱ : MixedState N sys.d) (U : ℝ) : Prop :=
  ∃ A : Fin N → Fin N → ℝ, (∀ i j, i < j → IsPairMean ϱ i j (A i j)) ∧ U = ∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * A i j

/-- The state has the mean kinetic energy `K` and the mean Coulomb energy `U`. -/
def HasEnergies (κ : Kinetic) (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (K U : ℝ) : Prop :=
  (∃ k : Fin N → ℝ, (∀ i, IsKineticEnergy κ sys D ϱ i (k i)) ∧ K = ∑ i, k i) ∧ IsCoulombEnergy sys ϱ U

/-- The energies `Tr ϱ H` of all states in the region `D` with entropy at least `S`. States without a finite mean kinetic or Coulomb energy are left out. -/
def energies (κ : Kinetic) (sys : Matter N) (D : Set E3) (S : ℝ) : Set ℝ :=
  {e | ∃ ϱ K U, IsState sys D ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ ∧ HasEnergies κ sys D ϱ K U ∧ e = K + U}

/-- The energies `Tr ϱ H + A(ϱ)` of all states in the region `D` with entropy at least `S`, with a further energy `A`. -/
def energiesWithAddition (κ : Kinetic) (sys : Matter N) (D : Set E3) (A : Set E3 → MixedState N sys.d → ℝ) (S : ℝ) : Set ℝ :=
  {e | ∃ ϱ K U, IsState sys D ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ ∧ HasEnergies κ sys D ϱ K U ∧ e = K + U + A D ϱ}

/-- The Hamiltonian is bounded below in the region `LΩ` for every `L > 0`. This is the standing assumption of the paper. -/
def IsBoundedBelow (κ : Kinetic) (sys : Matter N) (Ω : Set E3) : Prop :=
  ∀ L : ℝ, 0 < L → BddBelow (energies κ sys (L • Ω) 0)

/-- The energy `E(S, V)` at entropy `S` in the region of volume `V` with the shape of `Ω` (`Ω` has volume one). For at least one
particle the set of energies is not empty (`states_of_every_entropy_exist`). -/
def energy (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (S V : ℝ) : ℝ := sInf (energies κ sys (V ^ (1 / 3 : ℝ) • Ω) S)

/-- The pressure `P = - ∂E/∂V` of a curve `E` of energy against volume at fixed entropy. -/
def pressure (E : ℝ → ℝ) (V : ℝ) : ℝ := -deriv E V

/-- The adiabatic bulk modulus `B_S = - V ∂P/∂V`. -/
def bulkModulus (E : ℝ → ℝ) (V : ℝ) : ℝ := -V * deriv (pressure E) V

/-- `E` is twice differentiable at `V`. -/
def TwiceDiffAt (E : ℝ → ℝ) (V : ℝ) : Prop := (∀ᶠ (W : ℝ) in 𝓝 V, DifferentiableAt ℝ E W) ∧ DifferentiableAt ℝ (deriv E) V

/-- The law of the paper for a curve `E` of energy against volume at fixed entropy: with `a = V^(-1/3)` the function `E / a` of `a` is concave,
and it does not decrease. -/
def ObeysLaw (E : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a) ∧ MonotoneOn (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a) (Ioi 0)

/-! ## Black-body radiation, free energy, the ideal gas of the same particles -/

/-- The constant `α = π² k_B⁴ / (15 ħ³ c³)` of black-body radiation, with energy density `α T⁴`. -/
def Matter.radiationConstant (sys : Matter N) : ℝ := Real.pi ^ 2 * sys.kB ^ 4 / (15 * sys.hbar ^ 3 * sys.c ^ 3)

/-- The energy of black-body radiation with entropy `s` in the volume `V`: `α T⁴ V` with `s = (4/3) α T³ V`. This is the
formula for a large cavity, not a sum over the modes of the region. -/
def radiationEnergy (sys : Matter N) (s V : ℝ) : ℝ :=
  sys.radiationConstant * V * (3 * s / (4 * sys.radiationConstant * V)) ^ (4 / 3 : ℝ)

/-- The energies of matter and black-body radiation together, with the total entropy at least `S`, in the volume `V`. -/
def energiesWithRadiation (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (S V : ℝ) : Set ℝ :=
  {e | ∃ ϱ K U s, IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ ∧ 0 ≤ s ∧ ENNReal.ofReal S ≤ entropy sys ϱ + ENNReal.ofReal s ∧
    HasEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U ∧ e = K + U + radiationEnergy sys s V}

/-- The energy of matter and black-body radiation in equilibrium at the total entropy `S`. -/
def energyWithRadiation (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (S V : ℝ) : ℝ :=
  sInf (energiesWithRadiation κ sys Ω S V)

/-- The values `Tr ϱ H - T S(ϱ)` of all states with finite entropy in the region `D`. -/
def freeEnergies (κ : Kinetic) (sys : Matter N) (D : Set E3) (T : ℝ) : Set ℝ :=
  {f | ∃ ϱ K U s, IsState sys D ϱ ∧ 0 ≤ s ∧ entropy sys ϱ = ENNReal.ofReal s ∧ HasEnergies κ sys D ϱ K U ∧ f = K + U - T * s}

/-- The free energy `F(T, V)`. -/
def freeEnergy (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (T V : ℝ) : ℝ := sInf (freeEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) T)

/-- `ϱ` is an equilibrium state at the temperature `T` in the volume `V`, with mean kinetic energy `K` and mean Coulomb energy `U`: among all
states of finite entropy it has the least value of `Tr ϱ H - T S(ϱ)`. -/
def IsEquilibriumState (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (T V : ℝ) (ϱ : MixedState N sys.d) (K U : ℝ) : Prop :=
  IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ ∧ HasEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U ∧
    ∃ s : ℝ, 0 ≤ s ∧ entropy sys ϱ = ENNReal.ofReal s ∧ IsLeast (freeEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) T) (K + U - T * s)

/-- `f T v` is the free energy per particle of bulk matter at the temperature `T` and the volume `v` per particle: the limit of the free energy
per particle of the systems `sys n` with `size n` particles in regions of the shapes `Ω n`, where the number of particles tends to infinity. In case (R) the
free energies of these systems are assumed to be finite; in case (NR) this is proved. For neutral systems of
electrons and nuclei of fixed composition in case (NR) this limit exists for suitable sequences of regions by a theorem of Lebowitz and Lieb. -/
def IsBulkLimit (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n)) (Ω : ℕ → Set E3) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ n, 0 < size n) ∧ Tendsto size atTop atTop ∧ (κ = .relativistic → ∀ (n : ℕ) (T V : ℝ), 0 < T → 0 < V → BddBelow (freeEnergies κ (sys n) (V ^ (1 / 3 : ℝ) • Ω n) T)) ∧
    ∀ T v : ℝ, 0 < T → 0 < v → Tendsto (fun n ↦ freeEnergy κ (sys n) (Ω n) T (size n * v) / size n) atTop (𝓝 (f T v))

/-- The energy per particle of bulk matter at the entropy `s` and the volume `v` per particle, `e = sup_{T > 0} [f + T s]`. -/
def bulkEnergy (f : ℝ → ℝ → ℝ) (s v : ℝ) : ℝ := sSup {e | ∃ T : ℝ, 0 < T ∧ e = f T v + T * s}

/-- The least nonrelativistic kinetic energy of a state with entropy at least `S` in the volume `V`. This is the energy of the ideal
gas of the same particles, with the same spins and statistics. -/
def idealEnergy (sys : Matter N) (Ω : Set E3) (S V : ℝ) : ℝ :=
  sInf {K | ∃ ϱ U, IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ ∧
    HasEnergies .nonrelativistic sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U}

/-! ## Strained matter -/

/-- The admitted states `𝒞_F` of the strained piece `F Ω`, for each strain `F` near `1`: they have entropy at least `S`, and the image `ϱ_F` of each
state `ϱ` in `𝒞_1` belongs to `𝒞_F`. A class of density matrices is the case that contains, with one list of a density matrix, all its lists. -/
structure IsStrainClass (sys : Matter N) (Ω : Set E3) (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d)) : Prop where
  isState : ∀ᶠ (F : E3 →L[ℝ] E3) in 𝓝 (1 : E3 →L[ℝ] E3), ∀ ϱ ∈ 𝒞 F, IsState sys (F '' Ω) ϱ
  entropy_ge : ∀ᶠ (F : E3 →L[ℝ] E3) in 𝓝 (1 : E3 →L[ℝ] E3), ∀ ϱ ∈ 𝒞 F, ENNReal.ofReal S ≤ entropy sys ϱ
  strain_mem : ∀ᶠ (F : E3 →L[ℝ] E3) in 𝓝 (1 : E3 →L[ℝ] E3), ∀ ϱ ∈ 𝒞 1, strainState F ϱ ∈ 𝒞 F

/-- The infimum `E(F)` of the energies in `𝒞_F`. -/
def strainEnergy (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d))
    (F : E3 →L[ℝ] E3) : ℝ :=
  sInf {e | ∃ ϱ ∈ 𝒞 F, ∃ K U, HasEnergies κ sys (F '' Ω) ϱ K U ∧ e = K + U}

/-- The function `E(F)` of the strain is twice differentiable at `F = 1`. -/
def StrainTwiceDiff (E : (E3 →L[ℝ] E3) → ℝ) : Prop :=
  (∀ᶠ (F : E3 →L[ℝ] E3) in 𝓝 (1 : E3 →L[ℝ] E3), DifferentiableAt ℝ E F) ∧ DifferentiableAt ℝ (fderiv ℝ E) 1

/-- The matrix `m nᵀ`, that is `x ↦ (n · x) m`. -/
def dyad (m n : E3) : E3 →L[ℝ] E3 := (innerSL ℝ n).smulRight m

/-- `(1/V) d²/dε² E(1 + ε m nᵀ)` at `ε = 0`. For unit vectors `m` and `n` this is a modulus of sound: for `m = n` the modulus `M_n` of longitudinal
waves along `n`, for `m ⊥ n` the modulus `μ_{n,m}` of transverse waves along `n` with displacement along `m`. -/
def waveModulus (E : (E3 →L[ℝ] E3) → ℝ) (V : ℝ) (m n : E3) : ℝ := (1 / V) * iteratedDeriv 2 (fun ε : ℝ ↦ E (1 + ε • dyad m n)) 0

/-- The unit vector with polar angle `θ` and azimuth `φ`. -/
def dir (θ φ : ℝ) : E3 := !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The unit vector orthogonal to `dir θ φ` at the angle `χ` around it. -/
def perp (θ φ χ : ℝ) : E3 :=
  !₂[Real.cos χ * (Real.cos θ * Real.cos φ) - Real.sin χ * Real.sin φ,
    Real.cos χ * (Real.cos θ * Real.sin φ) + Real.sin χ * Real.cos φ, -(Real.cos χ * Real.sin θ)]

/-- The average of `f n` over all unit vectors `n`. -/
def dirAverage (f : E3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, f (dir θ φ) * Real.sin θ

/-- The average of `f m n` over all pairs of orthogonal unit vectors `m`, `n`. -/
def pairAverage (f : E3 → E3 → ℝ) : ℝ :=
  (8 * Real.pi ^ 2)⁻¹ * ∫ χ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
    f (perp θ φ χ) (dir θ φ) * Real.sin θ

/-- The modulus `M` of longitudinal sound, averaged over all directions. -/
def longitudinalModulus (E : (E3 →L[ℝ] E3) → ℝ) (V : ℝ) : ℝ := dirAverage fun n ↦ waveModulus E V n n

/-- The shear modulus `μ`, averaged over all directions of the wave and of the displacement. -/
def shearModulus (E : (E3 →L[ℝ] E3) → ℝ) (V : ℝ) : ℝ := pairAverage fun m n ↦ waveModulus E V m n

/-- The energy of the piece as a function of its volume `v`, for the strains `F = λ 1`; the unstrained piece has the volume `V`. -/
def dilationCurve (E : (E3 →L[ℝ] E3) → ℝ) (V : ℝ) (v : ℝ) : ℝ := E ((v / V) ^ (1 / 3 : ℝ) • (1 : E3 →L[ℝ] E3))

/-- The spectral theorem for the operators `p_i²` with Dirichlet conditions at the walls of a bounded open region `D`: every square integrable
wave function that vanishes outside the region has a spectral measure.
It is proved in the library (`prove_spectralTheorem`), and no theorem here assumes it. -/
def SpectralTheorem (sys : Matter N) : Prop :=
  ∀ D : Set E3, IsOpen D → Bornology.IsBounded D → ∀ (i : Fin N) (ψ : Wave N sys.d), IsL2 ψ →
    (∀ s, ∀ᵐ x, x ∉ box N D → ψ s x = 0) → ∃ μ, IsSpectralMeasure sys D i ψ μ

/-! ## Stars and planets -/

/-- A function on `[0, R)` that is bounded, positive, and continuous except at finitely many places. -/
def IsLayered (f : ℝ → ℝ) (R : ℝ) : Prop :=
  (∃ C, ∀ r ∈ Ico 0 R, f r ≤ C) ∧ (∀ r ∈ Ico 0 R, 0 < f r) ∧ ∃ T : Finset ℝ, ContinuousOn f (Ico 0 R \ T)

/-- The profile of a spherical star or planet: its radius, Newton's constant, and as functions of the distance from the centre the mass
density, the pressure, the density of internal energy, the adiabatic bulk modulus and the shear modulus of solid layers. -/
structure Star where
  /-- The radius. -/
  R : ℝ
  /-- Newton's constant. -/
  G : ℝ
  /-- The mass density. -/
  ρ : ℝ → ℝ
  /-- The pressure. -/
  P : ℝ → ℝ
  /-- The density of the internal energy, counted from separated charges at rest. -/
  u : ℝ → ℝ
  /-- The adiabatic bulk modulus. -/
  B : ℝ → ℝ
  /-- The shear modulus of solid layers, zero in a fluid. -/
  μ : ℝ → ℝ

namespace Star

variable (st : Star)

/-- The mass inside the radius `r`. -/
def massInside (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * st.ρ s

/-- The star is in hydrostatic equilibrium in Newtonian gravity, `P' = - G m(r) ρ / r²`, with a pressure that is continuous
up to the surface and vanishes there. Density and bulk modulus are bounded, positive and piecewise continuous, the internal energy is integrable, and the shear modulus is nonnegative, bounded and measurable. -/
structure IsEquilibrium : Prop where
  R_pos : 0 < st.R
  G_pos : 0 < st.G
  density : IsLayered st.ρ st.R
  bulk : IsLayered st.B st.R
  pressure_continuous : ContinuousOn st.P (Icc 0 st.R)
  hydrostatic : ∃ T : Finset ℝ, ∀ r ∈ Ioo 0 st.R, r ∉ T → HasDerivAt st.P (-(st.G * st.massInside r * st.ρ r / r ^ 2)) r
  surface : st.P st.R = 0
  energy_integrable : IntervalIntegrable (fun r ↦ st.u r * r ^ 2) volume 0 st.R
  shear_nonneg : ∀ r ∈ Ioo 0 st.R, 0 ≤ st.μ r
  shear_bounded : ∃ C, ∀ r ∈ Ioo 0 st.R, st.μ r ≤ C
  shear_measurable : AEStronglyMeasurable st.μ (volume.restrict (Ioo 0 st.R))

/-- The internal energy `∫ u dV`. -/
def internalEnergy : ℝ := ∫ r in (0 : ℝ)..st.R, st.u r * (4 * Real.pi * r ^ 2)

/-- The gravitational energy `W = - ∫ (G m(r) / r) ρ dV`. -/
def gravitationalEnergy : ℝ := -∫ r in (0 : ℝ)..st.R, st.G * st.massInside r / r * st.ρ r * (4 * Real.pi * r ^ 2)

/-- The total energy. -/
def totalEnergy : ℝ := st.internalEnergy + st.gravitationalEnergy

/-- `I = ∫ ρ r² dV`. -/
def inertia : ℝ := ∫ r in (0 : ℝ)..st.R, st.ρ r * r ^ 2 * (4 * Real.pi * r ^ 2)

/-- A radial displacement `ξ(r)`: continuous, zero at the centre, differentiable except at finitely many places, with a finite integral
`∫ (r ξ')² dr`. In a star in equilibrium its elastic energy is then finite, too. -/
def IsDisplacement (ξ : ℝ → ℝ) : Prop :=
  ContinuousOn ξ (Icc 0 st.R) ∧ ξ 0 = 0 ∧ (∃ T : Finset ℝ, ∀ r ∈ Ioo 0 st.R, r ∉ T → DifferentiableAt ℝ ξ r) ∧
    IntervalIntegrable (fun r ↦ (r * deriv ξ r) ^ 2) volume 0 st.R

/-- `∫ [ (B/r²) ((r²ξ)')² + 4 r P' ξ² + (4/3) μ r² (ξ' - ξ/r)² ] dr`; the last term is the one of solid layers. -/
def stiffnessForm (ξ : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..st.R, (st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * ξ s) r ^ 2 + 4 * r * deriv st.P r * ξ r ^ 2 +
    4 / 3 * st.μ r * r ^ 2 * (deriv ξ r - ξ r / r) ^ 2)

/-- `∫ ρ ξ² r² dr`. -/
def massForm (ξ : ℝ → ℝ) : ℝ := ∫ r in (0 : ℝ)..st.R, st.ρ r * ξ r ^ 2 * r ^ 2

/-- `ω₀²`, the infimum of the Rayleigh quotient of the adiabatic radial oscillations over all displacements. That this is the lower end of their
spectrum, and the lowest eigenvalue if the spectrum begins with one, is the principle of Ledoux and Pekeris (1941) and Chandrasekhar (1964), which is
cited and not proved here. -/
def IsLowestFrequencySq (ω2 : ℝ) : Prop :=
  IsGLB {x | ∃ ξ, st.IsDisplacement ξ ∧ st.massForm ξ ≠ 0 ∧ x = st.stiffnessForm ξ / st.massForm ξ} ω2

/-- `ξ` is an adiabatic radial mode of a fluid star with the squared frequency `ω2`: `((B/r²)(r²ξ)')' - (4/r) P' ξ + ω2 ρ ξ = 0`, the function
`Q = (B/r²)(r²ξ)'`, which is minus the change of the pressure, is continuous, and it vanishes at the surface. -/
def IsMode (ω2 : ℝ) (ξ : ℝ → ℝ) : Prop :=
  st.IsDisplacement ξ ∧ st.massForm ξ ≠ 0 ∧ ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 st.R) ∧ Q st.R = 0 ∧
    ∃ T : Finset ℝ, ∀ r ∈ Ioo 0 st.R, r ∉ T → Q r = st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * ξ s) r ∧
      HasDerivAt Q (4 / r * deriv st.P r * ξ r - ω2 * st.ρ r * ξ r) r

end Star

/-! ## Theorem 2.1 -/

/-- "This always holds in case (NR) for finite `N`": the Hamiltonian is bounded below in the region `LΩ` for every `L > 0` and every set `Ω`. -/
theorem nonrelativistic_bounded_below (sys : Matter N) (Ω : Set E3) : IsBoundedBelow .nonrelativistic sys Ω := by
  sorry

/-- "Its Coulomb energy is then finite too": in case (NR) every state with a finite mean kinetic energy has a finite mean Coulomb energy. -/
theorem nonrelativistic_coulomb_finite (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (k : Fin N → ℝ)
    (hk : ∀ i, IsKineticEnergy .nonrelativistic sys D ϱ i (k i)) : ∃ U, IsCoulombEnergy sys ϱ U := by
  sorry

/-- For at least one particle in a bounded open region that is not empty, there are states with finite energies and an entropy as large as one
likes. So `E(S, V)` is the infimum of a set that is not empty. -/
theorem states_of_every_entropy_exist (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (S : ℝ) : (energies κ sys Ω S).Nonempty := by
  sorry

/-- **Theorem 2.1.** For at least one particle, a bounded open region `Ω` of volume one and every entropy `S`, in the cases (NR) and (R), the
function `a ↦ E(S, a⁻³) / a` is concave on `(0, ∞)`. In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L > 0`, as in
the paper; in case (NR) this is proved. -/
theorem thm_concave (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S : ℝ) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ energy κ sys Ω S (a ^ (-3 : ℝ)) / a) := by
  sorry

/-- The energy of at least one particle in a bounded open region `Ω` of volume one obeys the law at every entropy: `E / a` is concave in `a =
V^(-1/3)`, and it does not decrease (step 4 of Corollary 2.2). In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L >
0`, as in the paper; in case (NR) this is proved. -/
theorem matter_obeys_law (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S : ℝ) : ObeysLaw (energy κ sys Ω S) := by
  sorry

/-- "What may be added", for matter in a bounded open region `Ω` of volume one: the energy of matter together with black-body radiation in the same
region, whose entropy is part of `S`, obeys the law. In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L > 0`, as in
the paper; in case (NR) this is proved. -/
theorem matter_with_radiation_obeys_law (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S : ℝ) : ObeysLaw (energyWithRadiation κ sys Ω S) := by
  sorry

/-- "Matter in bulk", first step, for a bounded open region `Ω` of volume one: `F / a` is jointly concave in `(a, T/a)` for `a > 0` and `T > 0`. In
case (R) the free energy is assumed to be finite (the values `Tr ϱ H - T S(ϱ)` are bounded below at all `T, V > 0`); in case (NR) this is proved. -/
theorem free_energy_jointly_concave (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1)
    (hb : κ = .relativistic → ∀ T V : ℝ, 0 < T → 0 < V → BddBelow (freeEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) T)) :
    ConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ ↦ freeEnergy κ sys Ω (p.2 * p.1) (p.1 ^ (-3 : ℝ)) / p.1) := by
  sorry

/-- "Matter in bulk", for systems in bounded open regions of the shapes `Ω n` of volume one: where the free energy per particle has a limit `f` for
large systems (`IsBulkLimit`, a hypothesis; in case (R) it also asks that the free energies of these systems are finite), the energy per particle
`e(s, v) = sup_{T > 0} [f + T s]` obeys the law at every entropy `s` per particle at which it is finite for all `v > 0`. -/
theorem bulk_obeys_law (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n)) (Ω : ℕ → Set E3) (hΩ : ∀ n, IsOpen (Ω n))
    (hbd : ∀ n, Bornology.IsBounded (Ω n)) (hvol : ∀ n, volume (Ω n) = 1) (f : ℝ → ℝ → ℝ) (hf : IsBulkLimit κ size sys Ω f)
    (s : ℝ) (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = f T v + T * s}) :
    ObeysLaw (bulkEnergy f s) := by
  sorry

/-- "Matter in bulk" with black-body radiation, whose free energy is `- (α/3) T⁴ v` with a constant `α ≥ 0`, for systems in bounded open regions of
volume one: where the free energy per particle of the matter has a limit `f` for large systems (`IsBulkLimit`, a hypothesis; in case (R) it also
asks that the free energies of these systems are finite), the energy per particle of matter and radiation obeys the law at every entropy `s` per
particle at which it is finite for all `v > 0`. -/
theorem bulk_with_radiation_obeys_law (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n)) (Ω : ℕ → Set E3)
    (hΩ : ∀ n, IsOpen (Ω n)) (hbd : ∀ n, Bornology.IsBounded (Ω n)) (hvol : ∀ n, volume (Ω n) = 1) (f : ℝ → ℝ → ℝ)
    (hf : IsBulkLimit κ size sys Ω f) (α : ℝ) (hα : 0 ≤ α) (s : ℝ)
    (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = (f T v - α / 3 * T ^ 4 * v) + T * s}) :
    ObeysLaw (bulkEnergy (fun T v ↦ f T v - α / 3 * T ^ 4 * v) s) := by
  sorry

/-- "What may be added", for at least one particle in a bounded open region `Ω` of volume one: every further energy `A` that becomes proportional to
`a` when the state is dilated by the factor `1/a`, such as Newtonian gravity between the particles or the energy in a uniform background of charge.
The infimum of the energies with this addition obeys the law, if they are bounded below at every volume. `A` is a function of the list of
eigenvalues and eigenfunctions. An energy of density matrices is the case in which `A` has the same value for all lists of one density matrix, so
the theorem covers it. -/
theorem matter_with_addition_obeys_law (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (A : Set E3 → MixedState N sys.d → ℝ)
    (hA : ∀ (D : Set E3) (ϱ : MixedState N sys.d) (a : ℝ), 0 < a → IsState sys D ϱ → A (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) = a * A D ϱ)
    (S : ℝ) (hb : ∀ V : ℝ, 0 < V → BddBelow (energiesWithAddition κ sys (V ^ (1 / 3 : ℝ) • Ω) A S)) :
    ObeysLaw (fun V ↦ sInf (energiesWithAddition κ sys (V ^ (1 / 3 : ℝ) • Ω) A S)) := by
  sorry

/-! ## Corollary 2.2, Proposition 2.3 -/

/-- **Corollary 2.2**, the limit of stiffness, for a curve `E` that obeys the law, at a volume `V > 0` where `E` is twice differentiable: `B_S ≤ 2P
- (2/9) E/V`; for `P > 0` in the form `Γ₁ ≤ 2 - (2/9) E/(PV)`; and for `P = 0` in the form `B_S V ≤ (2/9) |E|`. -/
theorem cor_stiff (E : ℝ → ℝ) (hE : ObeysLaw E) (V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt E V) :
    bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) ∧
    (0 < pressure E V → bulkModulus E V / pressure E V ≤ 2 - 2 / 9 * (E V / (pressure E V * V))) ∧
    (pressure E V = 0 → bulkModulus E V * V ≤ 2 / 9 * |E V|) := by
  sorry

/-- The two forms (1.1) and (1.2) of the law in the introduction are equivalent for a curve that is twice differentiable at every volume `V > 0`: `E
V^(1/3)` is a concave function of `V^(-1/3)` if and only if `B_S ≤ 2P - (2/9) E/V` at every volume. -/
theorem law_iff_stiffness_limit (E : ℝ → ℝ) (h2 : ∀ V, 0 < V → TwiceDiffAt E V) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a) ↔
      ∀ V, 0 < V → bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) := by
  sorry

/-- Corollary 2.2 for the isothermal modulus of bulk matter in equilibrium. Assume that the energy `e(s, v) = sup_{T > 0} [f(T, v) + T s]` obeys the
law and is finite for every `v > 0`, that the supremum at `V > 0` is reached at a temperature `T₀ > 0`, and that `e(s, ·)` and `f(T₀, ·)` are twice
differentiable at `V`. Then the pressure `- ∂f/∂V` at constant temperature is the pressure at constant entropy, the isothermal modulus is at most
the adiabatic one, and it obeys the same limit. -/
theorem cor_stiff_isothermal (f : ℝ → ℝ → ℝ) (s : ℝ) (hE : ObeysLaw (bulkEnergy f s))
    (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = f T v + T * s}) (T₀ V : ℝ) (hT : 0 < T₀) (hV : 0 < V)
    (heq : bulkEnergy f s V = f T₀ V + T₀ * s) (h2 : TwiceDiffAt (bulkEnergy f s) V) (hf : TwiceDiffAt (f T₀) V) :
    pressure (f T₀) V = pressure (bulkEnergy f s) V ∧ bulkModulus (f T₀) V ≤ bulkModulus (bulkEnergy f s) V ∧
      bulkModulus (f T₀) V ≤ 2 * pressure (f T₀) V - 2 / 9 * (bulkEnergy f s V / V) := by
  sorry

/-- Corollary 2.2 for the energy itself of at least one particle in a bounded open region `Ω` of volume one, at a volume `V > 0` where it is twice
differentiable. In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L > 0`, as in the paper; in case (NR) this is
proved. -/
theorem cor_stiff_matter (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt (energy κ sys Ω S) V) :
    bulkModulus (energy κ sys Ω S) V ≤ 2 * pressure (energy κ sys Ω S) V - 2 / 9 * (energy κ sys Ω S V / V) := by
  sorry

/-- **Corollary 2.2** without a second derivative, for a curve `E` that obeys the law: `E` has one-sided derivatives at every `V > 0`, and with the
pressure `p` taken from either side, `(3PV - E) V^(2/3)` never decreases when matter expands at constant entropy. Moreover `3P - u ≥ 0`. -/
theorem cor_stiff_one_sided (E : ℝ → ℝ) (hE : ObeysLaw E) :
    (∀ V, 0 < V → (∃ p, HasDerivWithinAt E (-p) (Ioi V) V) ∧ ∃ p, HasDerivWithinAt E (-p) (Iio V) V) ∧
    (∀ V₁ V₂ p₁ p₂, 0 < V₁ → V₁ < V₂ → (HasDerivWithinAt E (-p₁) (Ioi V₁) V₁ ∨ HasDerivWithinAt E (-p₁) (Iio V₁) V₁) →
      (HasDerivWithinAt E (-p₂) (Ioi V₂) V₂ ∨ HasDerivWithinAt E (-p₂) (Iio V₂) V₂) →
      (3 * p₁ * V₁ - E V₁) * V₁ ^ (2 / 3 : ℝ) ≤ (3 * p₂ * V₂ - E V₂) * V₂ ^ (2 / 3 : ℝ)) ∧
    ∀ V p, 0 < V → (HasDerivWithinAt E (-p) (Ioi V) V ∨ HasDerivWithinAt E (-p) (Iio V) V) → 0 ≤ 3 * p - E V / V := by
  sorry

/-- Equations (2.5) and (2.6), with radiation, for matter in a bounded open region `Ω` of volume one: let the energy at the volume `V > 0` and the
entropy `S` be twice differentiable in `V` and be reached by a state with the mean kinetic energy `K` and the mean Coulomb energy `U` together with
radiation of entropy `s`. Then `B_S ≤ (4/3)P + (2/9)(3P - u)`, `B_S ≤ (5/3)P - (1/9)(u_C + u_rad)`, and for `P > 0 ≥ u_C` this is `Γ₁ ≤ 5/3 + (|u_C|
- u_rad) / (9P)`. In case (NR) `3P - u = K/V`, and the first bound is `(10/9)K/V + (4/9)U/V + (4/9)u_rad`. In case (R) the Hamiltonian is assumed to
be bounded below in every region `LΩ`, `L > 0`, as in the paper; in case (NR) this is proved. -/
theorem cor_coulomb_radiation (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt (energyWithRadiation κ sys Ω S) V)
    (ϱ : MixedState N sys.d) (K U s : ℝ) (hϱ : IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ) (hs : 0 ≤ s)
    (hS : ENNReal.ofReal S ≤ entropy sys ϱ + ENNReal.ofReal s) (hKU : HasEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U)
    (hmin : energyWithRadiation κ sys Ω S V = K + U + radiationEnergy sys s V) :
    bulkModulus (energyWithRadiation κ sys Ω S) V ≤ 4 / 3 * pressure (energyWithRadiation κ sys Ω S) V +
        2 / 9 * (3 * pressure (energyWithRadiation κ sys Ω S) V - energyWithRadiation κ sys Ω S V / V) ∧
      bulkModulus (energyWithRadiation κ sys Ω S) V ≤ 5 / 3 * pressure (energyWithRadiation κ sys Ω S) V -
        1 / 9 * (U / V + radiationEnergy sys s V / V) ∧
      (0 < pressure (energyWithRadiation κ sys Ω S) V → U ≤ 0 →
        bulkModulus (energyWithRadiation κ sys Ω S) V / pressure (energyWithRadiation κ sys Ω S) V ≤
          5 / 3 + (|U / V| - radiationEnergy sys s V / V) / (9 * pressure (energyWithRadiation κ sys Ω S) V)) ∧
      (κ = .nonrelativistic → 3 * pressure (energyWithRadiation κ sys Ω S) V - energyWithRadiation κ sys Ω S V / V = K / V ∧
        bulkModulus (energyWithRadiation κ sys Ω S) V ≤ 10 / 9 * (K / V) + 4 / 9 * (U / V) + 4 / 9 * (radiationEnergy sys s V / V)) := by
  sorry

/-- Equations (2.5) and (2.6) without radiation, for matter in a bounded open region `Ω` of volume one: let the energy at the volume `V > 0` and the
entropy `S` be twice differentiable in `V` and be reached by a state with the mean kinetic energy `K` and the mean Coulomb energy `U`. Then `B_S ≤
(5/3)P - (1/9)U/V`, for `P > 0 ≥ U` this is `Γ₁ ≤ 5/3 + |u_C| / (9P)`, and in case (NR) `3PV = 2K + U` and `B_S ≤ (10/9)K/V + (4/9)U/V`. In case (R)
the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L > 0`, as in the paper; in case (NR) this is proved. -/
theorem cor_coulomb (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt (energy κ sys Ω S) V)
    (ϱ : MixedState N sys.d) (K U : ℝ) (hϱ : IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ) (hS : ENNReal.ofReal S ≤ entropy sys ϱ)
    (hKU : HasEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U) (hmin : energy κ sys Ω S V = K + U) :
    bulkModulus (energy κ sys Ω S) V ≤ 5 / 3 * pressure (energy κ sys Ω S) V - 1 / 9 * (U / V) ∧
      (0 < pressure (energy κ sys Ω S) V → U ≤ 0 → bulkModulus (energy κ sys Ω S) V / pressure (energy κ sys Ω S) V ≤
        5 / 3 + |U / V| / (9 * pressure (energy κ sys Ω S) V)) ∧
      (κ = .nonrelativistic → 3 * pressure (energy κ sys Ω S) V * V = 2 * K + U ∧
        bulkModulus (energy κ sys Ω S) V ≤ 10 / 9 * (K / V) + 4 / 9 * (U / V)) := by
  sorry

/-- **Proposition 2.3** (best constants). The ideal gas has `E = A V^(-2/3)`, black-body radiation `E = A V^(-1/3)` with `A > 0`, and the crystal of
point charges in a uniform background `E = - A V^(-1/3)`; these equations of state are taken as given. If `B_S ≤ αP - βu` holds for these three at
every volume, then `β ≥ 2/9` and `α = 4/3 + 3β`, and for every curve that obeys the law, where it is differentiable, the right side is at least `2P
- (2/9)u`. -/
theorem prop_best (α β A₁ A₂ A₃ : ℝ) (h₁ : 0 < A₁) (h₂ : 0 < A₂) (h₃ : 0 < A₃)
    (gas : ∀ V, 0 < V → bulkModulus (fun W ↦ A₁ * W ^ (-(2 / 3) : ℝ)) V ≤
      α * pressure (fun W ↦ A₁ * W ^ (-(2 / 3) : ℝ)) V - β * (A₁ * V ^ (-(2 / 3) : ℝ) / V))
    (radiation : ∀ V, 0 < V → bulkModulus (fun W ↦ A₂ * W ^ (-(1 / 3) : ℝ)) V ≤
      α * pressure (fun W ↦ A₂ * W ^ (-(1 / 3) : ℝ)) V - β * (A₂ * V ^ (-(1 / 3) : ℝ) / V))
    (crystal : ∀ V, 0 < V → bulkModulus (fun W ↦ -A₃ * W ^ (-(1 / 3) : ℝ)) V ≤
      α * pressure (fun W ↦ -A₃ * W ^ (-(1 / 3) : ℝ)) V - β * (-A₃ * V ^ (-(1 / 3) : ℝ) / V)) :
    2 / 9 ≤ β ∧ α = 4 / 3 + 3 * β ∧
      ∀ E : ℝ → ℝ, ObeysLaw E → ∀ V, 0 < V → DifferentiableAt ℝ E V →
        2 * pressure E V - 2 / 9 * (E V / V) ≤ α * pressure E V - β * (E V / V) := by
  sorry

/-- Black-body radiation, `E = A V^(-1/3)` with `A > 0`, and the crystal of classical point charges, the same with `A < 0`, reach the limit at every
volume `V > 0`: `B_S = 2P - (2/9)E/V`. -/
theorem radiation_and_crystal_reach_limit (A V : ℝ) (hV : 0 < V) :
    bulkModulus (fun W ↦ A * W ^ (-(1 / 3) : ℝ)) V =
      2 * pressure (fun W ↦ A * W ^ (-(1 / 3) : ℝ)) V - 2 / 9 * (A * V ^ (-(1 / 3) : ℝ) / V) := by
  sorry

/-- The equation of state of the nonrelativistic ideal gas used in Proposition 2.3, for at least one particle in a bounded open region `Ω` of volume
one: without forces between different particles, `E(S, V) = E(S, 1) V^(-2/3)` at every entropy and any degree of degeneracy, the gas reaches the
limit, `B_S = 2P - (2/9)E/V`, and its energy is positive. -/
theorem ideal_gas_curve (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hfree : ∀ i j, i < j → sys.coupling i j = 0) (S : ℝ) :
    (∀ V, 0 < V → energy .nonrelativistic sys Ω S V = energy .nonrelativistic sys Ω S 1 * V ^ (-(2 / 3) : ℝ)) ∧
      (∀ V, 0 < V → bulkModulus (energy .nonrelativistic sys Ω S) V =
        2 * pressure (energy .nonrelativistic sys Ω S) V - 2 / 9 * (energy .nonrelativistic sys Ω S V / V)) ∧
      0 < energy .nonrelativistic sys Ω S 1 := by
  sorry

/-- The remark after Proposition 2.3, in case (NR) and at entropy `S = 0`, for a bounded open region `Ω` of volume one: the constant `1/9` in `B_S ≤
(5/3)P - (1/9)U/V` is best possible also at high density and positive pressure. Assume that the lowest kinetic energy `k` in the region of volume
one is reached by a state whose mean Coulomb energy `-w` is negative. (The paper shows this for equal numbers of electrons and protons that fill the
same orbitals; here it is a hypothesis, see the next theorem for one electron and one proton.) Then for no `c < 1/9` does `B_S ≤ (5/3)P - c U/V`
hold at all high densities at which `B_S` exists: at some volume `V` below any given `V₀ > 0` it exists, as `- V dP/dV` with the pressure taken as
the one-sided derivative of the energy, which exists everywhere, the pressure is positive, and `B_S` exceeds that bound. Here `U` stands for `2E -
3PV`. By the virial theorem this is the mean Coulomb energy of every state that reaches the least energy at this volume; that there is such a state
is not part of the theorem. -/
theorem one_ninth_is_best (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (k w : ℝ) (hw : 0 < w)
    (hk : ∀ ϱ K U, IsState sys Ω ϱ → HasEnergies .nonrelativistic sys Ω ϱ K U → k ≤ K)
    (ϱ₀ : MixedState N sys.d) (h₀ : IsState sys Ω ϱ₀) (hE₀ : HasEnergies .nonrelativistic sys Ω ϱ₀ k (-w))
    (c : ℝ) (hc : c < 1 / 9) (V₀ : ℝ) (hV₀ : 0 < V₀) :
    ∃ V B, 0 < V ∧ V < V₀ ∧ DifferentiableAt ℝ (energy .nonrelativistic sys Ω 0) V ∧ 0 < pressure (energy .nonrelativistic sys Ω 0) V ∧
      HasDerivAt (fun W ↦ -derivWithin (energy .nonrelativistic sys Ω 0) (Ioi W) W) (-(B / V)) V ∧
      5 / 3 * pressure (energy .nonrelativistic sys Ω 0) V -
        c * ((2 * energy .nonrelativistic sys Ω 0 V - 3 * pressure (energy .nonrelativistic sys Ω 0) V * V) / V) < B := by
  sorry

/-- The remark after Proposition 2.3 for one electron and one proton (any two particles of different kinds with charges of opposite sign) in a cube,
in case (NR) and at entropy `S = 0`: for no `c < 1/9` does `B_S ≤ (5/3)P - c U/V` hold at all high densities at which `B_S` exists. Pressure, `B_S`
and `U` are as in `one_ninth_is_best`. In the proof both particles are in the lowest orbital of the cube: this state has the lowest kinetic energy,
and its Coulomb energy is negative. -/
theorem one_ninth_electron_proton (sys : Matter 2) (hkind : sys.kind 0 ≠ sys.kind 1) (hq : sys.q 0 * sys.q 1 < 0) (c : ℝ) (hc : c < 1 / 9)
    (V₀ : ℝ) (hV₀ : 0 < V₀) :
    ∃ V B, 0 < V ∧ V < V₀ ∧ DifferentiableAt ℝ (energy .nonrelativistic sys unitCube 0) V ∧
      0 < pressure (energy .nonrelativistic sys unitCube 0) V ∧
      HasDerivAt (fun W ↦ -derivWithin (energy .nonrelativistic sys unitCube 0) (Ioi W) W) (-(B / V)) V ∧
      5 / 3 * pressure (energy .nonrelativistic sys unitCube 0) V -
        c * ((2 * energy .nonrelativistic sys unitCube 0 V - 3 * pressure (energy .nonrelativistic sys unitCube 0) V * V) / V) < B := by
  sorry

/-! ## Corollaries 2.4 to 2.6 -/

/-- **Corollary 2.4** (one state), the upper bound (2.7), for a curve `E` that obeys the law: `V₁` is the known volume, `0 < V ≤ V₁`, so `y = V₁/V ≥
1`, and `E` is differentiable at both. Moreover `P ≥ P₁` if `E` is convex. -/
theorem cor_band_upper (E : ℝ → ℝ) (hE : ObeysLaw E) (V V₁ : ℝ) (hV : 0 < V) (hVV : V ≤ V₁) (h₁ : DifferentiableAt ℝ E V₁)
    (h : DifferentiableAt ℝ E V) :
    pressure E V ≤ (2 * pressure E V₁ - 2 / 3 * (E V₁ / V₁)) * (V₁ / V) ^ (5 / 3 : ℝ) +
        (2 / 3 * (E V₁ / V₁) - pressure E V₁) * (V₁ / V) ^ (4 / 3 : ℝ) ∧
      (ConvexOn ℝ (Ioi 0) E → pressure E V₁ ≤ pressure E V) := by
  sorry

/-- **Corollary 2.4** (one state), the lower bound (2.8) in case (NR), for at least one particle in a bounded open region `Ω` of volume one, at
every entropy `S` and every volume `0 < V ≤ V₁` at which the energy is differentiable. `k₁` is the density of kinetic energy of the ideal gas of the
same particles at the volume `V₁` and the same entropy, or any smaller number. (The paper names for bulk matter the value of the electrons alone at
zero temperature. That this is a smaller number is not proved here, and the theorem is for finitely many particles.) -/
theorem cor_band_lower (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (S V V₁ k₁ : ℝ) (hV : 0 < V) (hVV : V ≤ V₁)
    (hk : k₁ ≤ idealEnergy sys Ω S V₁ / V₁)
    (h : DifferentiableAt ℝ (energy .nonrelativistic sys Ω S) V) :
    2 / 3 * k₁ * (V₁ / V) ^ (5 / 3 : ℝ) + 1 / 3 * (energy .nonrelativistic sys Ω S V₁ / V₁ - k₁) * (V₁ / V) ^ (4 / 3 : ℝ) ≤
      pressure (energy .nonrelativistic sys Ω S) V := by
  sorry

/-- **Corollary 2.5** (two states), for a curve `E` that obeys the law. `G₁, G₂` are the values of `G = E/a` at `0 < a₁ < a₂`, `G₁'` its slope to
the right of `a₁` and `G₂'` its slope to the left of `a₂`. For `a₁ < a < a₂`, where `E` is differentiable at the volume `V = a⁻³` with the pressure
`P`, `3PV/a` lies between the two bounds. Moreover `P₁ ≤ P` and `P ≤ P₂` if `E` is convex, where `P₁` and `P₂` exist. -/
theorem cor_two (E : ℝ → ℝ) (hE : ObeysLaw E) (a₁ a₂ a G₁' G₂' : ℝ) (h₁ : 0 < a₁) (h₁a : a₁ < a) (ha₂ : a < a₂)
    (hG₁ : HasDerivWithinAt (fun b : ℝ ↦ E (b ^ (-3 : ℝ)) / b) G₁' (Ioi a₁) a₁)
    (hG₂ : HasDerivWithinAt (fun b : ℝ ↦ E (b ^ (-3 : ℝ)) / b) G₂' (Iio a₂) a₂)
    (h : DifferentiableAt ℝ E (a ^ (-3 : ℝ))) :
    let G₁ := E (a₁ ^ (-3 : ℝ)) / a₁
    let G₂ := E (a₂ ^ (-3 : ℝ)) / a₂
    let g := min (G₁ + G₁' * (a - a₁)) (G₂ - G₂' * (a₂ - a))
    let σ := (G₂ - G₁) / (a₂ - a₁)
    let g₀ := G₁ + σ * (a - a₁)
    min (g₀ + a * σ) (g + a * ((G₂ - g) / (a₂ - a))) ≤ 3 * pressure E (a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) / a ∧
      3 * pressure E (a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) / a ≤ g + a * ((g - G₁) / (a - a₁)) ∧
      (ConvexOn ℝ (Ioi 0) E → (DifferentiableAt ℝ E (a₁ ^ (-3 : ℝ)) → pressure E (a₁ ^ (-3 : ℝ)) ≤ pressure E (a ^ (-3 : ℝ))) ∧
        (DifferentiableAt ℝ E (a₂ ^ (-3 : ℝ)) → pressure E (a ^ (-3 : ℝ)) ≤ pressure E (a₂ ^ (-3 : ℝ)))) := by
  sorry

/-- **Corollary 2.5**, the bounds cannot be improved at any `a₁ < a < a₂` if nothing but the two states and the concavity is used: for data `G₁, G₂,
G₁', G₂'` that belong to some concave function on `(0, ∞)` there are concave functions `H` with the same data for which `H(a) + a H'(a)`, which is
`3PV/a`, comes as close as one likes to the upper bound, and others for which it comes as close as one likes to the lower bound. -/
theorem cor_two_sharp (G : ℝ → ℝ) (hG : ConcaveOn ℝ (Ioi 0) G) (a₁ a₂ a G₁' G₂' : ℝ) (h₁ : 0 < a₁) (h₁a : a₁ < a) (ha₂ : a < a₂)
    (hG₁ : HasDerivWithinAt G G₁' (Ioi a₁) a₁) (hG₂ : HasDerivWithinAt G G₂' (Iio a₂) a₂) (η : ℝ) (hη : 0 < η) :
    let g := min (G a₁ + G₁' * (a - a₁)) (G a₂ - G₂' * (a₂ - a))
    let σ := (G a₂ - G a₁) / (a₂ - a₁)
    let g₀ := G a₁ + σ * (a - a₁)
    (∃ H H', ConcaveOn ℝ (Ioi 0) H ∧ H a₁ = G a₁ ∧ H a₂ = G a₂ ∧ HasDerivWithinAt H G₁' (Ioi a₁) a₁ ∧
      HasDerivWithinAt H G₂' (Iio a₂) a₂ ∧ HasDerivAt H H' a ∧ g + a * ((g - G a₁) / (a - a₁)) - η < H a + a * H') ∧
    ∃ H H', ConcaveOn ℝ (Ioi 0) H ∧ H a₁ = G a₁ ∧ H a₂ = G a₂ ∧ HasDerivWithinAt H G₁' (Ioi a₁) a₁ ∧
      HasDerivWithinAt H G₂' (Iio a₂) a₂ ∧ HasDerivAt H H' a ∧ H a + a * H' < min (g₀ + a * σ) (g + a * ((G a₂ - g) / (a₂ - a))) + η := by
  sorry

/-- **Corollary 2.6** (any two states). In case (NR) let `ϱ₁, ϱ₂` be equilibrium states of the same particles in the regions of volumes `V₁, V₂ > 0`
with the shape of a bounded open region `Ω` of volume one, at the temperatures `T₁, T₂ > 0`, with the kinetic energies `K₁, K₂` and the Coulomb
energies `U₁, U₂`, and `a_j = V_j^(-1/3)`. Then the inequality (2.9) holds. -/
theorem cor_pair (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (T₁ T₂ V₁ V₂ K₁ K₂ U₁ U₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (ϱ₁ ϱ₂ : MixedState N sys.d)
    (h₁ : IsEquilibriumState .nonrelativistic sys Ω T₁ V₁ ϱ₁ K₁ U₁) (h₂ : IsEquilibriumState .nonrelativistic sys Ω T₂ V₂ ϱ₂ K₂ U₂) :
    let a₁ := V₁ ^ (-(1 / 3) : ℝ)
    let a₂ := V₂ ^ (-(1 / 3) : ℝ)
    (a₁ ^ 2 / T₁ - a₂ ^ 2 / T₂) * (K₁ / a₁ ^ 2 - K₂ / a₂ ^ 2) + (a₁ / T₁ - a₂ / T₂) * (U₁ / a₁ - U₂ / a₂) ≤ 0 := by
  sorry

/-- The energies in Corollary 2.6 from pressure and energy, for an equilibrium state in case (NR) at a temperature `T > 0` in the region of volume
`V > 0` with the shape of a bounded open region `Ω` of volume one: `K = 3PV - E` and `U = 2E - 3PV`, with `P = - ∂F/∂V` at fixed temperature, where
this derivative exists. -/
theorem equilibrium_virial (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (T V K U : ℝ) (hT : 0 < T) (hV : 0 < V) (ϱ : MixedState N sys.d)
    (h : IsEquilibriumState .nonrelativistic sys Ω T V ϱ K U) (hd : DifferentiableAt ℝ (freeEnergy .nonrelativistic sys Ω T) V) :
    K = 3 * pressure (freeEnergy .nonrelativistic sys Ω T) V * V - (K + U) ∧
      U = 2 * (K + U) - 3 * pressure (freeEnergy .nonrelativistic sys Ω T) V * V := by
  sorry

/-! ## Theorem 2.7 -/

/-- Choice (i) before Theorem 2.7, matter in equilibrium: all states of the strained piece with entropy at least `S` are an admitted class. -/
theorem all_states_strain_class (sys : Matter N) (Ω : Set E3) (S : ℝ) :
    IsStrainClass sys Ω S (fun F ↦ {ϱ | IsState sys (F '' Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ}) := by
  sorry

/-- **Theorem 2.7** (limits for the bulk modulus, the shear modulus and the modulus of longitudinal waves), for a bounded open piece `Ω` that is not
empty, in the cases (NR) and (R) and without radiation. Let `𝒞` be an admitted class of states of the strained pieces `FΩ`, let the infimum `E(F)`
of its energies be twice differentiable at `F = 1`, and let it be reached at `F = 1` by a state with the mean kinetic energy `K` and the mean
Coulomb energy `U`. Then the bulk modulus and the shear modulus and the longitudinal modulus, the last two averaged over all directions, obey
(2.10), and the bulk modulus obeys `B_S ≤ 2P - (2/9)E/V`. In case (R) the Hamiltonian is assumed to be bounded below in the region `FΩ` for every
strain `F` near `1`; the paper asks this for the regions `LΩ`. In case (NR) this is proved. -/
theorem thm_shear (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hb : κ = .relativistic → ∀ᶠ (F : E3 →L[ℝ] E3) in 𝓝 (1 : E3 →L[ℝ] E3), BddBelow (energies κ sys (F '' Ω) 0))
    (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d)) (h𝒞 : IsStrainClass sys Ω S 𝒞)
    (h2 : StrainTwiceDiff (strainEnergy κ sys Ω 𝒞)) (ϱ : MixedState N sys.d) (hϱ : ϱ ∈ 𝒞 1) (K U : ℝ)
    (hKU : HasEnergies κ sys Ω ϱ K U) (hmin : strainEnergy κ sys Ω 𝒞 1 = K + U) :
    let V := volume.real Ω
    let E := strainEnergy κ sys Ω 𝒞
    let P := pressure (dilationCurve E V) V
    let B := bulkModulus (dilationCurve E V) V
    B ≤ 5 / 3 * P - 1 / 9 * (U / V) ∧ shearModulus E V ≤ P - 7 / 15 * (U / V) ∧
      longitudinalModulus E V ≤ 3 * P - 11 / 15 * (U / V) ∧ B ≤ 2 * P - 2 / 9 * ((K + U) / V) := by
  sorry

/-- **Theorem 2.7**, equation (2.11), in case (NR) and under the hypotheses of `thm_shear`: a bounded open piece `Ω` that is not empty, an admitted
class for which the infimum `E(F)` of the energies is twice differentiable at `F = 1` and is reached there by a state with the mean energies `K` and
`U`. Then `U/V = 2u - 3P` with `u = E/V`, and the limits are `B_S ≤ 2P - (2/9)u`, `μ ≤ (12/5)P - (14/15)u` and `M ≤ (26/5)P - (22/15)u`. -/
theorem thm_shear_nonrelativistic (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d)) (h𝒞 : IsStrainClass sys Ω S 𝒞)
    (h2 : StrainTwiceDiff (strainEnergy .nonrelativistic sys Ω 𝒞)) (ϱ : MixedState N sys.d) (hϱ : ϱ ∈ 𝒞 1) (K U : ℝ)
    (hKU : HasEnergies .nonrelativistic sys Ω ϱ K U) (hmin : strainEnergy .nonrelativistic sys Ω 𝒞 1 = K + U) :
    let V := volume.real Ω
    let E := strainEnergy .nonrelativistic sys Ω 𝒞
    let P := pressure (dilationCurve E V) V
    let u := E 1 / V
    U / V = 2 * u - 3 * P ∧ bulkModulus (dilationCurve E V) V ≤ 2 * P - 2 / 9 * u ∧
      shearModulus E V ≤ 12 / 5 * P - 14 / 15 * u ∧ longitudinalModulus E V ≤ 26 / 5 * P - 22 / 15 * u := by
  sorry

/-- "Two cases of equality", the first: in case (NR), for a bounded open piece that is not empty and a state with finite mean energies `K` and `U`,
if the only admitted state of the strained piece is the image of this state, as in an ideal gas whose particles do not collide during the strain,
and its energy is twice differentiable in the strain at `F = 1`, then the limits for the shear modulus and for the longitudinal modulus are reached.
For `U = 0` they are `μ = P` and `M = 3P`. -/
theorem shear_equality (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (ϱ : MixedState N sys.d) (hϱ : IsState sys Ω ϱ) (K U : ℝ) (hKU : HasEnergies .nonrelativistic sys Ω ϱ K U)
    (h2 : StrainTwiceDiff (strainEnergy .nonrelativistic sys Ω fun F ↦ {strainState F ϱ})) :
    let V := volume.real Ω
    let E := strainEnergy .nonrelativistic sys Ω fun F ↦ {strainState F ϱ}
    let P := pressure (dilationCurve E V) V
    shearModulus E V = P - 7 / 15 * (U / V) ∧ longitudinalModulus E V = 3 * P - 11 / 15 * (U / V) := by
  sorry

/-! ## Theorem 3.1 -/

/-- **Theorem 3.1** (breathing mode). For a star or planet in hydrostatic equilibrium with the regular profiles of `Star.IsEquilibrium`, in
Newtonian gravity and with no pressure at its surface, whose matter obeys `B_S ≤ 2P - (2/9)u` and `u ≤ 3P` at each place, the infimum `ω₀²` of the
Rayleigh quotient of the adiabatic radial oscillations (it exists by `star_frequency_exists`) obeys `ω₀² ≤ 2|E_tot|/I`, and `E_tot ≤ 0`. This is a
bound for the variational infimum. That it is the lower end of the spectrum is cited in the paper and not proved here. Solid layers with a
nonnegative, bounded, measurable shear modulus are included. -/
theorem thm_star (st : Star) (h : st.IsEquilibrium) (hstiff : ∀ r ∈ Ioo 0 st.R, st.B r ≤ 2 * st.P r - 2 / 9 * st.u r)
    (hu : ∀ r ∈ Ioo 0 st.R, st.u r ≤ 3 * st.P r) (ω2 : ℝ) (hω : st.IsLowestFrequencySq ω2) :
    ω2 ≤ 2 * |st.totalEnergy| / st.inertia ∧ st.totalEnergy ≤ 0 := by
  sorry

/-- The virial theorem of a star in hydrostatic equilibrium (`Star.IsEquilibrium`), `3 ∫ P dV = - W`. -/
theorem star_virial (st : Star) (h : st.IsEquilibrium) :
    3 * ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2) = -st.gravitationalEnergy := by
  sorry

/-- For a star in hydrostatic equilibrium (`Star.IsEquilibrium`) the infimum in the definition of `ω₀²` exists, and it is at least `- (16π/3) G C`
for every upper bound `C` of the density. -/
theorem star_frequency_exists (st : Star) (h : st.IsEquilibrium) : ∃ ω2, st.IsLowestFrequencySq ω2 ∧
    ∀ C, (∀ r ∈ Ico 0 st.R, st.ρ r ≤ C) → -(16 * Real.pi / 3 * st.G * C) ≤ ω2 := by
  sorry

/-- Step 2 of the proof of Theorem 3.1, for a fluid star in hydrostatic equilibrium (`Star.IsEquilibrium`, zero shear modulus inside): for every
adiabatic radial mode the squared frequency is the Rayleigh quotient of its displacement. So no eigenvalue lies below `ω₀²`. -/
theorem star_mode (st : Star) (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0) (ω2 : ℝ) (ξ : ℝ → ℝ) (hξ : st.IsMode ω2 ξ) :
    ω2 = st.stiffnessForm ξ / st.massForm ξ ∧ ∀ ω₀2, st.IsLowestFrequencySq ω₀2 → ω₀2 ≤ ω2 := by
  sorry

/-- **Theorem 3.1**, equality: in a fluid sphere of uniform density in hydrostatic equilibrium (`Star.IsEquilibrium`, so with no pressure at its
surface) made of a nonrelativistic monatomic ideal gas, `u = (3/2)P` and `B_S = (5/3)P`, the displacement `ξ = r` is a mode, its squared frequency
`(4π/3) G ρ` is the lowest one (the infimum of the Rayleigh quotient), and it equals `2|E_tot|/I`. -/
theorem star_uniform (st : Star) (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0) (ρ₀ : ℝ) (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀)
    (hu : ∀ r ∈ Icc 0 st.R, st.u r = 3 / 2 * st.P r) (hB : ∀ r ∈ Ico 0 st.R, st.B r = 5 / 3 * st.P r) :
    st.IsMode (4 * Real.pi / 3 * st.G * ρ₀) (fun r ↦ r) ∧ st.IsLowestFrequencySq (4 * Real.pi / 3 * st.G * ρ₀) ∧
      4 * Real.pi / 3 * st.G * ρ₀ = 2 * |st.totalEnergy| / st.inertia := by
  sorry

end StiffnessLimit
