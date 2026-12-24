/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.CurveNR
public import StiffnessLimit.Proofs.CurveRel
public import StiffnessLimit.Proofs.StrainCoulomb

/-! # The energy of the dilated states -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-- Steps (1) to (4) of the proof of Theorem 2.1 for one state. -/
theorem state_curve (κ : Kinetic) (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (K U : ℝ)
    (h : HasEnergies κ sys D ϱ K U) :
    ∃ Kf : ℝ → ℝ, Kf 1 = K ∧
      (∀ a : ℝ, 0 < a → IsState sys (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) ∧
        HasEnergies κ sys (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) (Kf a) (a * U)) ∧
      ConcaveOn ℝ (Ioi 0) (fun a ↦ Kf a / a) ∧ MonotoneOn (fun a ↦ Kf a / a) (Ioi 0) ∧ (∃ pv, HasDerivAt Kf pv 1 ∧ pv ≤ 2 * K) ∧
      (κ = .nonrelativistic → 0 ≤ K ∧ ∀ a : ℝ, 0 < a → Kf a = a ^ 2 * K) := by
  rcases h with ⟨⟨k, hk, hK⟩, hU⟩
  cases κ with
  | nonrelativistic =>
    have hnr : ∀ i, 0 ≤ k i ∧
        ∀ a : ℝ, 0 < a → IsKineticEnergy .nonrelativistic sys (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) i (a ^ 2 * k i) :=
      fun i ↦ kinetic_curve_nr sys D ϱ hϱ i (k i) (hk i)
    have hK_nonneg : 0 ≤ K := by
      rw [hK]
      exact Finset.sum_nonneg fun i _ ↦ (hnr i).1
    have hdiv : ∀ t : ℝ, 0 < t → t ^ 2 * K / t = t * K := fun t ht ↦
      (div_eq_iff ht.ne').mpr (by ring)
    refine ⟨fun a ↦ a ^ 2 * K, by ring, ?_, ?_, ?_, ?_, fun _ ↦ ⟨hK_nonneg, fun _ _ ↦ rfl⟩⟩
    · intro a ha
      refine ⟨isState_dilation sys D ϱ a⁻¹ (inv_pos.mpr ha) hϱ,
        ⟨⟨fun i ↦ a ^ 2 * k i, fun i ↦ (hnr i).2 a ha, ?_⟩, coulomb_dilation sys ϱ U a ha hU⟩⟩
      dsimp only
      rw [hK, Finset.mul_sum]
    · refine ⟨convex_Ioi 0, ?_⟩
      intro x hx y hy c d hc hd hcd
      simp only [smul_eq_mul, mem_Ioi] at hx hy ⊢
      have hxy : 0 < c * x + d * y := by
        rcases hc.eq_or_lt with rfl | hc'
        · have hd1 : d = 1 := by linarith
          rw [hd1]
          linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hc' hx) (mul_nonneg hd hy.le)
      rw [hdiv x hx, hdiv y hy, hdiv _ hxy]
      exact le_of_eq (by ring)
    · intro x hx y hy hxy
      simp only [mem_Ioi] at hx hy ⊢
      rw [hdiv x hx, hdiv y hy]
      exact mul_le_mul_of_nonneg_right hxy hK_nonneg
    · refine ⟨2 * K, ?_, le_rfl⟩
      have hd := (hasDerivAt_pow 2 (1 : ℝ)).mul_const K
      have hval : ((2 : ℕ) : ℝ) * (1 : ℝ) ^ (2 - 1) * K = 2 * K := by
        rw [show (2 : ℕ) - 1 = 1 from rfl]
        simp
      rwa [hval] at hd
  | relativistic =>
    choose kf hkf using fun i ↦ kinetic_curve_rel sys D ϱ hϱ i (k i) (hk i)
    choose pv hpv using fun i ↦ (hkf i).2.2.2.2
    refine ⟨fun a ↦ ∑ i, kf i a, ?_, ?_, ?_, ?_, ?_, fun h ↦ by cases h⟩
    · rw [hK]
      exact Finset.sum_congr rfl fun i _ ↦ (hkf i).1
    · intro a ha
      exact ⟨isState_dilation sys D ϱ a⁻¹ (inv_pos.mpr ha) hϱ,
        ⟨⟨fun i ↦ kf i a, fun i ↦ (hkf i).2.1 a ha, rfl⟩, coulomb_dilation sys ϱ U a ha hU⟩⟩
    · refine ⟨convex_Ioi 0, ?_⟩
      intro x hx y hy c d hc hd hcd
      simp only [smul_eq_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul] using (hkf i).2.2.1.2 hx hy hc hd hcd
    · intro x hx y hy hxy
      simp only [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ ↦ (hkf i).2.2.2.1 hx hy hxy
    · refine ⟨∑ i, pv i, HasDerivAt.fun_sum fun i _ ↦ (hpv i).1, ?_⟩
      rw [hK, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hpv i).2

end StiffnessLimit
