/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-! # Matter made of point charges, its energy at given entropy, strained matter, and stars

All definitions that the statements of the paper use. A state (density matrix) is written by its eigenvalues and an orthonormal
sequence of eigenfunctions. Wave functions are functions on the whole configuration space that vanish outside the region, momenta act
with Dirichlet conditions, and the Coulomb energy is the integral of the pair potential. -/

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

end StiffnessLimit
