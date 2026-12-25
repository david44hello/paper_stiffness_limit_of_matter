/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic
public import StiffnessLimit.Proofs.Addition
public import StiffnessLimit.Proofs.Bulk
public import StiffnessLimit.Proofs.Further
public import StiffnessLimit.Proofs.Hydrogen
public import StiffnessLimit.Proofs.Isothermal
public import StiffnessLimit.Proofs.Link
public import StiffnessLimit.Proofs.LowerBound
public import StiffnessLimit.Proofs.Pair
public import StiffnessLimit.Proofs.Shear
public import StiffnessLimit.Proofs.ShearEqual
public import StiffnessLimit.Proofs.Spectral
public import StiffnessLimit.Proofs.StarMode
public import StiffnessLimit.Proofs.Two
public import StiffnessLimit.Proofs.TwoSharp

/-! # The theorems of the paper -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N : ℕ}

/-! ## Theorem 2.1 -/

/-- "This always holds in case (NR) for finite `N`": the Hamiltonian is bounded below in the region `LΩ` for every `L > 0` and every set `Ω`. -/
theorem nonrelativistic_bounded_below (sys : Matter N) (Ω : Set E3) : IsBoundedBelow .nonrelativistic sys Ω :=
  prove_nonrelativistic_bounded_below sys Ω

/-- "Its Coulomb energy is then finite too": in case (NR) every state with a finite mean kinetic energy has a finite mean Coulomb energy. -/
theorem nonrelativistic_coulomb_finite (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (k : Fin N → ℝ)
    (hk : ∀ i, IsKineticEnergy .nonrelativistic sys D ϱ i (k i)) : ∃ U, IsCoulombEnergy sys ϱ U :=
  prove_nonrelativistic_coulomb_finite sys D ϱ hϱ k hk

/-- For at least one particle in a bounded open region that is not empty, there are states with finite energies and an entropy as large as one
likes. So `E(S, V)` is the infimum of a set that is not empty. -/
theorem states_of_every_entropy_exist (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (S : ℝ) : (energies κ sys Ω S).Nonempty :=
  energies_nonempty κ sys hN Ω hΩ hbd hne S

/-- **Theorem 2.1.** For at least one particle, a bounded open region `Ω` of volume one and every entropy `S`, in the cases (NR) and (R), the
function `a ↦ E(S, a⁻³) / a` is concave on `(0, ∞)`. In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L > 0`, as in
the paper; in case (NR) this is proved. -/
theorem thm_concave (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S : ℝ) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ energy κ sys Ω S (a ^ (-3 : ℝ)) / a) :=
  (prove_matter_obeys_law κ sys Ω (bounded_below κ sys Ω hb) S).1

/-- The energy of at least one particle in a bounded open region `Ω` of volume one obeys the law at every entropy: `E / a` is concave in `a =
V^(-1/3)`, and it does not decrease (step 4 of Corollary 2.2). In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L >
0`, as in the paper; in case (NR) this is proved. -/
theorem matter_obeys_law (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S : ℝ) : ObeysLaw (energy κ sys Ω S) :=
  prove_matter_obeys_law κ sys Ω (bounded_below κ sys Ω hb) S

/-- "What may be added", for matter in a bounded open region `Ω` of volume one: the energy of matter together with black-body radiation in the same
region, whose entropy is part of `S`, obeys the law. In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L > 0`, as in
the paper; in case (NR) this is proved. -/
theorem matter_with_radiation_obeys_law (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S : ℝ) : ObeysLaw (energyWithRadiation κ sys Ω S) :=
  prove_matter_with_radiation κ sys Ω (bounded_below κ sys Ω hb) S

/-- "Matter in bulk", first step, for a bounded open region `Ω` of volume one: `F / a` is jointly concave in `(a, T/a)` for `a > 0` and `T > 0`. In
case (R) the free energy is assumed to be finite (the values `Tr ϱ H - T S(ϱ)` are bounded below at all `T, V > 0`); in case (NR) this is proved. -/
theorem free_energy_jointly_concave (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1)
    (hb : κ = .relativistic → ∀ T V : ℝ, 0 < T → 0 < V → BddBelow (freeEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) T)) :
    ConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ ↦ freeEnergy κ sys Ω (p.2 * p.1) (p.1 ^ (-3 : ℝ)) / p.1) :=
  (prove_free_energy κ sys Ω (free_energy_bounded_below κ sys Ω hbd hb)).1

/-- "Matter in bulk", for systems in bounded open regions of the shapes `Ω n` of volume one: where the free energy per particle has a limit `f` for
large systems (`IsBulkLimit`, a hypothesis; in case (R) it also asks that the free energies of these systems are finite), the energy per particle
`e(s, v) = sup_{T > 0} [f + T s]` obeys the law at every entropy `s` per particle at which it is finite for all `v > 0`. -/
theorem bulk_obeys_law (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n)) (Ω : ℕ → Set E3) (hΩ : ∀ n, IsOpen (Ω n))
    (hbd : ∀ n, Bornology.IsBounded (Ω n)) (hvol : ∀ n, volume (Ω n) = 1) (f : ℝ → ℝ → ℝ) (hf : IsBulkLimit κ size sys Ω f)
    (s : ℝ) (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = f T v + T * s}) :
    ObeysLaw (bulkEnergy f s) :=
  prove_bulk_obeys_law κ size sys Ω hΩ hbd hvol f hf s hfin

/-- "Matter in bulk" with black-body radiation, whose free energy is `- (α/3) T⁴ v` with a constant `α ≥ 0`, for systems in bounded open regions of
volume one: where the free energy per particle of the matter has a limit `f` for large systems (`IsBulkLimit`, a hypothesis; in case (R) it also
asks that the free energies of these systems are finite), the energy per particle of matter and radiation obeys the law at every entropy `s` per
particle at which it is finite for all `v > 0`. -/
theorem bulk_with_radiation_obeys_law (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n)) (Ω : ℕ → Set E3)
    (hΩ : ∀ n, IsOpen (Ω n)) (hbd : ∀ n, Bornology.IsBounded (Ω n)) (hvol : ∀ n, volume (Ω n) = 1) (f : ℝ → ℝ → ℝ)
    (hf : IsBulkLimit κ size sys Ω f) (α : ℝ) (hα : 0 ≤ α) (s : ℝ)
    (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = (f T v - α / 3 * T ^ 4 * v) + T * s}) :
    ObeysLaw (bulkEnergy (fun T v ↦ f T v - α / 3 * T ^ 4 * v) s) :=
  prove_bulk_with_radiation_obeys_law κ size sys Ω hΩ hbd hvol f hf α hα s hfin

/-- "What may be added", for at least one particle in a bounded open region `Ω` of volume one: every further energy `A` that becomes proportional to
`a` when the state is dilated by the factor `1/a`, such as Newtonian gravity between the particles or the energy in a uniform background of charge.
The infimum of the energies with this addition obeys the law, if they are bounded below at every volume. `A` is a function of the list of
eigenvalues and eigenfunctions. An energy of density matrices is the case in which `A` has the same value for all lists of one density matrix, so
the theorem covers it. -/
theorem matter_with_addition_obeys_law (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (A : Set E3 → MixedState N sys.d → ℝ)
    (hA : ∀ (D : Set E3) (ϱ : MixedState N sys.d) (a : ℝ), 0 < a → IsState sys D ϱ → A (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) = a * A D ϱ)
    (S : ℝ) (hb : ∀ V : ℝ, 0 < V → BddBelow (energiesWithAddition κ sys (V ^ (1 / 3 : ℝ) • Ω) A S)) :
    ObeysLaw (fun V ↦ sInf (energiesWithAddition κ sys (V ^ (1 / 3 : ℝ) • Ω) A S)) :=
  prove_matter_with_addition_obeys_law κ sys Ω hΩ hbd hvol A hA S hb

/-! ## Corollary 2.2, Proposition 2.3 -/

/-- **Corollary 2.2**, the limit of stiffness, for a curve `E` that obeys the law, at a volume `V > 0` where `E` is twice differentiable: `B_S ≤ 2P
- (2/9) E/V`; for `P > 0` in the form `Γ₁ ≤ 2 - (2/9) E/(PV)`; and for `P = 0` in the form `B_S V ≤ (2/9) |E|`. -/
theorem cor_stiff (E : ℝ → ℝ) (hE : ObeysLaw E) (V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt E V) :
    bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) ∧
    (0 < pressure E V → bulkModulus E V / pressure E V ≤ 2 - 2 / 9 * (E V / (pressure E V * V))) ∧
    (pressure E V = 0 → bulkModulus E V * V ≤ 2 / 9 * |E V|) := by
  have h := prove_cor_stiff E hE V hV h2
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The two forms (1.1) and (1.2) of the law in the introduction are equivalent for a curve that is twice differentiable at every volume `V > 0`: `E
V^(1/3)` is a concave function of `V^(-1/3)` if and only if `B_S ≤ 2P - (2/9) E/V` at every volume. -/
theorem law_iff_stiffness_limit (E : ℝ → ℝ) (h2 : ∀ V, 0 < V → TwiceDiffAt E V) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a) ↔
      ∀ V, 0 < V → bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) :=
  prove_law_iff_stiffness_limit E h2

/-- Corollary 2.2 for the isothermal modulus of bulk matter in equilibrium. Assume that the energy `e(s, v) = sup_{T > 0} [f(T, v) + T s]` obeys the
law and is finite for every `v > 0`, that the supremum at `V > 0` is reached at a temperature `T₀ > 0`, and that `e(s, ·)` and `f(T₀, ·)` are twice
differentiable at `V`. Then the pressure `- ∂f/∂V` at constant temperature is the pressure at constant entropy, the isothermal modulus is at most
the adiabatic one, and it obeys the same limit. -/
theorem cor_stiff_isothermal (f : ℝ → ℝ → ℝ) (s : ℝ) (hE : ObeysLaw (bulkEnergy f s))
    (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = f T v + T * s}) (T₀ V : ℝ) (hT : 0 < T₀) (hV : 0 < V)
    (heq : bulkEnergy f s V = f T₀ V + T₀ * s) (h2 : TwiceDiffAt (bulkEnergy f s) V) (hf : TwiceDiffAt (f T₀) V) :
    pressure (f T₀) V = pressure (bulkEnergy f s) V ∧ bulkModulus (f T₀) V ≤ bulkModulus (bulkEnergy f s) V ∧
      bulkModulus (f T₀) V ≤ 2 * pressure (f T₀) V - 2 / 9 * (bulkEnergy f s V / V) :=
  prove_cor_stiff_isothermal f s hE hfin T₀ V hT hV heq h2 hf

/-- Corollary 2.2 for the energy itself of at least one particle in a bounded open region `Ω` of volume one, at a volume `V > 0` where it is twice
differentiable. In case (R) the Hamiltonian is assumed to be bounded below in every region `LΩ`, `L > 0`, as in the paper; in case (NR) this is
proved. -/
theorem cor_stiff_matter (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) (S V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt (energy κ sys Ω S) V) :
    bulkModulus (energy κ sys Ω S) V ≤ 2 * pressure (energy κ sys Ω S) V - 2 / 9 * (energy κ sys Ω S V / V) :=
  (prove_cor_stiff _ (prove_matter_obeys_law κ sys Ω (bounded_below κ sys Ω hb) S) V hV h2).1

/-- **Corollary 2.2** without a second derivative, for a curve `E` that obeys the law: `E` has one-sided derivatives at every `V > 0`, and with the
pressure `p` taken from either side, `(3PV - E) V^(2/3)` never decreases when matter expands at constant entropy. Moreover `3P - u ≥ 0`. -/
theorem cor_stiff_one_sided (E : ℝ → ℝ) (hE : ObeysLaw E) :
    (∀ V, 0 < V → (∃ p, HasDerivWithinAt E (-p) (Ioi V) V) ∧ ∃ p, HasDerivWithinAt E (-p) (Iio V) V) ∧
    (∀ V₁ V₂ p₁ p₂, 0 < V₁ → V₁ < V₂ → (HasDerivWithinAt E (-p₁) (Ioi V₁) V₁ ∨ HasDerivWithinAt E (-p₁) (Iio V₁) V₁) →
      (HasDerivWithinAt E (-p₂) (Ioi V₂) V₂ ∨ HasDerivWithinAt E (-p₂) (Iio V₂) V₂) →
      (3 * p₁ * V₁ - E V₁) * V₁ ^ (2 / 3 : ℝ) ≤ (3 * p₂ * V₂ - E V₂) * V₂ ^ (2 / 3 : ℝ)) ∧
    ∀ V p, 0 < V → (HasDerivWithinAt E (-p) (Ioi V) V ∨ HasDerivWithinAt E (-p) (Iio V) V) → 0 ≤ 3 * p - E V / V :=
  prove_cor_stiff_one_sided E hE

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
  have h := prove_cor_coulomb_radiation κ sys Ω hΩ hbd hvol (bounded_below κ sys Ω hb) S V hV h2 ϱ K U s hϱ hs hS hKU hmin
  refine ⟨h.1, h.2.1, fun hP hU ↦ ?_, h.2.2⟩
  have hUV : |U / V| = -(U / V) := abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hU hV.le)
  rw [hUV, div_le_iff₀ hP]
  refine h.2.1.trans (le_of_eq ?_)
  field_simp
  ring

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
        bulkModulus (energy κ sys Ω S) V ≤ 10 / 9 * (K / V) + 4 / 9 * (U / V)) :=
  prove_cor_coulomb κ sys Ω hΩ hbd hvol (bounded_below κ sys Ω hb) S V hV h2 ϱ K U hϱ hS hKU hmin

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
        2 * pressure E V - 2 / 9 * (E V / V) ≤ α * pressure E V - β * (E V / V) :=
  prove_prop_best α β A₁ A₂ A₃ h₁ h₂ h₃ gas radiation crystal

/-- Black-body radiation, `E = A V^(-1/3)` with `A > 0`, and the crystal of classical point charges, the same with `A < 0`, reach the limit at every
volume `V > 0`: `B_S = 2P - (2/9)E/V`. -/
theorem radiation_and_crystal_reach_limit (A V : ℝ) (hV : 0 < V) :
    bulkModulus (fun W ↦ A * W ^ (-(1 / 3) : ℝ)) V =
      2 * pressure (fun W ↦ A * W ^ (-(1 / 3) : ℝ)) V - 2 / 9 * (A * V ^ (-(1 / 3) : ℝ) / V) :=
  prove_radiation_and_crystal_reach_limit A V hV

/-- The equation of state of the nonrelativistic ideal gas used in Proposition 2.3, for at least one particle in a bounded open region `Ω` of volume
one: without forces between different particles, `E(S, V) = E(S, 1) V^(-2/3)` at every entropy and any degree of degeneracy, the gas reaches the
limit, `B_S = 2P - (2/9)E/V`, and its energy is positive. -/
theorem ideal_gas_curve (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hfree : ∀ i j, i < j → sys.coupling i j = 0) (S : ℝ) :
    (∀ V, 0 < V → energy .nonrelativistic sys Ω S V = energy .nonrelativistic sys Ω S 1 * V ^ (-(2 / 3) : ℝ)) ∧
      (∀ V, 0 < V → bulkModulus (energy .nonrelativistic sys Ω S) V =
        2 * pressure (energy .nonrelativistic sys Ω S) V - 2 / 9 * (energy .nonrelativistic sys Ω S V / V)) ∧
      0 < energy .nonrelativistic sys Ω S 1 := by
  have h := prove_ideal_gas_curve sys Ω hΩ hbd hvol hfree S
  exact ⟨h.1, h.2, ideal_gas_energy_pos sys Ω hbd hfree S hN
    (energies_nonempty _ sys hN Ω hΩ hbd (nonempty_of_volume Ω hvol) S)⟩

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
        c * ((2 * energy .nonrelativistic sys Ω 0 V - 3 * pressure (energy .nonrelativistic sys Ω 0) V * V) / V) < B :=
  one_ninth_positive_pressure sys Ω hΩ hbd hvol (prove_nonrelativistic_bounded_below sys Ω) k w hw hk ϱ₀ h₀ hE₀ c hc V₀ hV₀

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
  obtain ⟨hΩ, hbd, hvol⟩ := unitCube_basic
  obtain ⟨k, w, ϱ₀, hw, h₀, hE₀, hk⟩ := lowest_orbital sys hkind hq
  exact one_ninth_positive_pressure sys unitCube hΩ hbd hvol (prove_nonrelativistic_bounded_below sys unitCube) k w hw hk ϱ₀ h₀ hE₀ c hc V₀ hV₀

/-! ## Corollaries 2.4 to 2.6 -/

/-- **Corollary 2.4** (one state), the upper bound (2.7), for a curve `E` that obeys the law: `V₁` is the known volume, `0 < V ≤ V₁`, so `y = V₁/V ≥
1`, and `E` is differentiable at both. Moreover `P ≥ P₁` if `E` is convex. -/
theorem cor_band_upper (E : ℝ → ℝ) (hE : ObeysLaw E) (V V₁ : ℝ) (hV : 0 < V) (hVV : V ≤ V₁) (h₁ : DifferentiableAt ℝ E V₁)
    (h : DifferentiableAt ℝ E V) :
    pressure E V ≤ (2 * pressure E V₁ - 2 / 3 * (E V₁ / V₁)) * (V₁ / V) ^ (5 / 3 : ℝ) +
        (2 / 3 * (E V₁ / V₁) - pressure E V₁) * (V₁ / V) ^ (4 / 3 : ℝ) ∧
      (ConvexOn ℝ (Ioi 0) E → pressure E V₁ ≤ pressure E V) :=
  prove_cor_band_upper E hE V V₁ hV hVV h₁ h

/-- **Corollary 2.4** (one state), the lower bound (2.8) in case (NR), for at least one particle in a bounded open region `Ω` of volume one, at
every entropy `S` and every volume `0 < V ≤ V₁` at which the energy is differentiable. `k₁` is the density of kinetic energy of the ideal gas of the
same particles at the volume `V₁` and the same entropy, or any smaller number. (The paper names for bulk matter the value of the electrons alone at
zero temperature. That this is a smaller number is not proved here, and the theorem is for finitely many particles.) -/
theorem cor_band_lower (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (S V V₁ k₁ : ℝ) (hV : 0 < V) (hVV : V ≤ V₁)
    (hk : k₁ ≤ idealEnergy sys Ω S V₁ / V₁)
    (h : DifferentiableAt ℝ (energy .nonrelativistic sys Ω S) V) :
    2 / 3 * k₁ * (V₁ / V) ^ (5 / 3 : ℝ) + 1 / 3 * (energy .nonrelativistic sys Ω S V₁ / V₁ - k₁) * (V₁ / V) ^ (4 / 3 : ℝ) ≤
      pressure (energy .nonrelativistic sys Ω S) V :=
  prove_cor_band_lower sys Ω hΩ hbd hvol (prove_nonrelativistic_bounded_below sys Ω) S V V₁ k₁ hV hVV
    (energies_nonempty _ sys hN Ω hΩ hbd (nonempty_of_volume Ω hvol) S) hk h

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
        (DifferentiableAt ℝ E (a₂ ^ (-3 : ℝ)) → pressure E (a ^ (-3 : ℝ)) ≤ pressure E (a₂ ^ (-3 : ℝ)))) :=
  prove_cor_two E hE a₁ a₂ a G₁' G₂' h₁ h₁a ha₂ hG₁ hG₂ h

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
      HasDerivWithinAt H G₂' (Iio a₂) a₂ ∧ HasDerivAt H H' a ∧ H a + a * H' < min (g₀ + a * σ) (g + a * ((G a₂ - g) / (a₂ - a))) + η :=
  prove_cor_two_sharp G hG a₁ a₂ a G₁' G₂' h₁ h₁a ha₂ hG₁ hG₂ η hη

/-- **Corollary 2.6** (any two states). In case (NR) let `ϱ₁, ϱ₂` be equilibrium states of the same particles in the regions of volumes `V₁, V₂ > 0`
with the shape of a bounded open region `Ω` of volume one, at the temperatures `T₁, T₂ > 0`, with the kinetic energies `K₁, K₂` and the Coulomb
energies `U₁, U₂`, and `a_j = V_j^(-1/3)`. Then the inequality (2.9) holds. -/
theorem cor_pair (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (T₁ T₂ V₁ V₂ K₁ K₂ U₁ U₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (ϱ₁ ϱ₂ : MixedState N sys.d)
    (h₁ : IsEquilibriumState .nonrelativistic sys Ω T₁ V₁ ϱ₁ K₁ U₁) (h₂ : IsEquilibriumState .nonrelativistic sys Ω T₂ V₂ ϱ₂ K₂ U₂) :
    let a₁ := V₁ ^ (-(1 / 3) : ℝ)
    let a₂ := V₂ ^ (-(1 / 3) : ℝ)
    (a₁ ^ 2 / T₁ - a₂ ^ 2 / T₂) * (K₁ / a₁ ^ 2 - K₂ / a₂ ^ 2) + (a₁ / T₁ - a₂ / T₂) * (U₁ / a₁ - U₂ / a₂) ≤ 0 :=
  prove_cor_pair sys Ω hΩ hbd hvol T₁ T₂ V₁ V₂ K₁ K₂ U₁ U₂ hT₁ hT₂ hV₁ hV₂ ϱ₁ ϱ₂ h₁ h₂

/-- The energies in Corollary 2.6 from pressure and energy, for an equilibrium state in case (NR) at a temperature `T > 0` in the region of volume
`V > 0` with the shape of a bounded open region `Ω` of volume one: `K = 3PV - E` and `U = 2E - 3PV`, with `P = - ∂F/∂V` at fixed temperature, where
this derivative exists. -/
theorem equilibrium_virial (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (T V K U : ℝ) (hT : 0 < T) (hV : 0 < V) (ϱ : MixedState N sys.d)
    (h : IsEquilibriumState .nonrelativistic sys Ω T V ϱ K U) (hd : DifferentiableAt ℝ (freeEnergy .nonrelativistic sys Ω T) V) :
    K = 3 * pressure (freeEnergy .nonrelativistic sys Ω T) V * V - (K + U) ∧
      U = 2 * (K + U) - 3 * pressure (freeEnergy .nonrelativistic sys Ω T) V * V :=
  prove_equilibrium_virial sys Ω hΩ hbd hvol T V K U hT hV ϱ h hd

/-! ## Theorem 2.7 -/

/-- Choice (i) before Theorem 2.7, matter in equilibrium: all states of the strained piece with entropy at least `S` are an admitted class. -/
theorem all_states_strain_class (sys : Matter N) (Ω : Set E3) (S : ℝ) :
    IsStrainClass sys Ω S (fun F ↦ {ϱ | IsState sys (F '' Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ}) :=
  prove_all_states_strain_class sys Ω S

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
      longitudinalModulus E V ≤ 3 * P - 11 / 15 * (U / V) ∧ B ≤ 2 * P - 2 / 9 * ((K + U) / V) :=
  prove_thm_shear κ sys Ω hΩ hbd hne (fun _ ↦ prove_spectralTheorem sys) (bounded_below_strained κ sys Ω hb) S 𝒞 h𝒞 h2 ϱ hϱ K U hKU hmin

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
      shearModulus E V ≤ 12 / 5 * P - 14 / 15 * u ∧ longitudinalModulus E V ≤ 26 / 5 * P - 22 / 15 * u :=
  prove_thm_shear_nonrelativistic sys Ω hΩ hbd hne (bounded_below_strained _ sys Ω (by simp)) S 𝒞 h𝒞 h2 ϱ hϱ K U hKU hmin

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
    shearModulus E V = P - 7 / 15 * (U / V) ∧ longitudinalModulus E V = 3 * P - 11 / 15 * (U / V) :=
  prove_shear_equality sys Ω hΩ hbd hne ϱ hϱ K U hKU h2

/-! ## Theorem 3.1 -/

/-- Section 3: for a monatomic gas with radiation, with the share `0 ≤ β ≤ 1` of the gas in the pressure, the exact exponent `(32 - 24β - 3β²)/(24 -
21β)`, a known formula that is taken as given, is at most the limit `4/3 + β/3`, with equality only at `β = 0` and `β = 1`. -/
theorem gas_with_radiation_exponent (β : ℝ) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    (32 - 24 * β - 3 * β ^ 2) / (24 - 21 * β) ≤ 4 / 3 + β / 3 ∧
      ((32 - 24 * β - 3 * β ^ 2) / (24 - 21 * β) = 4 / 3 + β / 3 ↔ β = 0 ∨ β = 1) :=
  prove_gas_with_radiation_exponent β h₀ h₁

/-- **Theorem 3.1** (breathing mode). For a star or planet in hydrostatic equilibrium with the regular profiles of `Star.IsEquilibrium`, in
Newtonian gravity and with no pressure at its surface, whose matter obeys `B_S ≤ 2P - (2/9)u` and `u ≤ 3P` at each place, the infimum `ω₀²` of the
Rayleigh quotient of the adiabatic radial oscillations (it exists by `star_frequency_exists`) obeys `ω₀² ≤ 2|E_tot|/I`, and `E_tot ≤ 0`. This is a
bound for the variational infimum. That it is the lower end of the spectrum is cited in the paper and not proved here. Solid layers with a
nonnegative, bounded, measurable shear modulus are included. -/
theorem thm_star (st : Star) (h : st.IsEquilibrium) (hstiff : ∀ r ∈ Ioo 0 st.R, st.B r ≤ 2 * st.P r - 2 / 9 * st.u r)
    (hu : ∀ r ∈ Ioo 0 st.R, st.u r ≤ 3 * st.P r) (ω2 : ℝ) (hω : st.IsLowestFrequencySq ω2) :
    ω2 ≤ 2 * |st.totalEnergy| / st.inertia ∧ st.totalEnergy ≤ 0 :=
  prove_thm_star st h hstiff hu ω2 hω

/-- The virial theorem of a star in hydrostatic equilibrium (`Star.IsEquilibrium`), `3 ∫ P dV = - W`. -/
theorem star_virial (st : Star) (h : st.IsEquilibrium) :
    3 * ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2) = -st.gravitationalEnergy :=
  prove_star_virial st h

/-- For a star in hydrostatic equilibrium (`Star.IsEquilibrium`) the infimum in the definition of `ω₀²` exists, and it is at least `- (16π/3) G C`
for every upper bound `C` of the density. -/
theorem star_frequency_exists (st : Star) (h : st.IsEquilibrium) : ∃ ω2, st.IsLowestFrequencySq ω2 ∧
    ∀ C, (∀ r ∈ Ico 0 st.R, st.ρ r ≤ C) → -(16 * Real.pi / 3 * st.G * C) ≤ ω2 := by
  obtain ⟨ω2, hω⟩ := prove_star_frequency_exists st h
  exact ⟨ω2, hω, fun C hC ↦ star_frequency_lower st h ω2 hω C hC⟩

/-- Step 2 of the proof of Theorem 3.1, for a fluid star in hydrostatic equilibrium (`Star.IsEquilibrium`, zero shear modulus inside): for every
adiabatic radial mode the squared frequency is the Rayleigh quotient of its displacement. So no eigenvalue lies below `ω₀²`. -/
theorem star_mode (st : Star) (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0) (ω2 : ℝ) (ξ : ℝ → ℝ) (hξ : st.IsMode ω2 ξ) :
    ω2 = st.stiffnessForm ξ / st.massForm ξ ∧ ∀ ω₀2, st.IsLowestFrequencySq ω₀2 → ω₀2 ≤ ω2 := by
  have h1 := prove_star_mode st h hfluid ω2 ξ hξ
  exact ⟨h1, fun _ hω ↦ hω.1 ⟨ξ, hξ.1, hξ.2.1, h1⟩⟩

/-- **Theorem 3.1**, equality: in a fluid sphere of uniform density in hydrostatic equilibrium (`Star.IsEquilibrium`, so with no pressure at its
surface) made of a nonrelativistic monatomic ideal gas, `u = (3/2)P` and `B_S = (5/3)P`, the displacement `ξ = r` is a mode, its squared frequency
`(4π/3) G ρ` is the lowest one (the infimum of the Rayleigh quotient), and it equals `2|E_tot|/I`. -/
theorem star_uniform (st : Star) (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0) (ρ₀ : ℝ) (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀)
    (hu : ∀ r ∈ Icc 0 st.R, st.u r = 3 / 2 * st.P r) (hB : ∀ r ∈ Ico 0 st.R, st.B r = 5 / 3 * st.P r) :
    st.IsMode (4 * Real.pi / 3 * st.G * ρ₀) (fun r ↦ r) ∧ st.IsLowestFrequencySq (4 * Real.pi / 3 * st.G * ρ₀) ∧
      4 * Real.pi / 3 * st.G * ρ₀ = 2 * |st.totalEnergy| / st.inertia :=
  prove_star_uniform st h hfluid ρ₀ hρ hu hB

end StiffnessLimit
