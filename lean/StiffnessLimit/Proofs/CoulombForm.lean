/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Concave
public import StiffnessLimit.Proofs.Stiff

/-! # The limit of stiffness with the Coulomb energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma rpow_scale (V a : ℝ) (hV : 0 < V) (ha : 0 < a) :
    (V * a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = a⁻¹ * V ^ (1 / 3 : ℝ) := by
  rw [Real.mul_rpow hV.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le]
  have h1 : (-3 : ℝ) * (1 / 3 : ℝ) = -1 := by norm_num
  rw [h1, Real.rpow_neg_one, mul_comm]

private lemma box_scale (Ω : Set E3) (V a : ℝ) (hV : 0 < V) (ha : 0 < a) :
    a⁻¹ • (V ^ (1 / 3 : ℝ) • Ω) = (V * a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω := by
  rw [smul_smul, ← rpow_scale V a hV ha]

private lemma bddBelow_energies (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hb : IsBoundedBelow κ sys Ω)
    (S W : ℝ) (hW : 0 < W) : BddBelow (energies κ sys (W ^ (1 / 3 : ℝ) • Ω) S) := by
  obtain ⟨c, hc⟩ := hb (W ^ (1 / 3 : ℝ)) (Real.rpow_pos_of_pos hW _)
  refine ⟨c, ?_⟩
  rintro e ⟨ϱ, K, U, hϱ, _, hKU, rfl⟩
  apply hc
  exact ⟨ϱ, K, U, hϱ, by simp, hKU, rfl⟩

private lemma bddBelow_energiesWithRadiation (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hb : IsBoundedBelow κ sys Ω)
    (S W : ℝ) (hW : 0 < W) : BddBelow (energiesWithRadiation κ sys Ω S W) := by
  obtain ⟨c, hc⟩ := hb (W ^ (1 / 3 : ℝ)) (Real.rpow_pos_of_pos hW _)
  refine ⟨c, ?_⟩
  rintro e ⟨ϱ, K, U, s, hϱ, hs, _, hKU, rfl⟩
  have h1 : c ≤ K + U := by
    apply hc
    exact ⟨ϱ, K, U, hϱ, by simp, hKU, rfl⟩
  have h2 : 0 ≤ radiationEnergy sys s W := (radiationEnergy_scaling sys s W 1 hs hW zero_lt_one).1
  linarith

private lemma coulomb_of_touch (κ : Kinetic) (E Kf : ℝ → ℝ) (V K U : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt E V)
    (hKf1 : Kf 1 = K) (hconc : ConcaveOn ℝ (Ioi 0) (fun a ↦ Kf a / a))
    (hpv : ∃ pv, HasDerivAt Kf pv 1 ∧ pv ≤ 2 * K)
    (hnr : κ = .nonrelativistic → 0 ≤ K ∧ ∀ a : ℝ, 0 < a → Kf a = a ^ 2 * K)
    (hle : ∀ a : ℝ, 0 < a → E (V * a ^ (-3 : ℝ)) ≤ Kf a + a * U) (heq : E V = K + U) :
    bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) ∧
      bulkModulus E V ≤ 5 / 3 * pressure E V - 1 / 9 * (U / V) ∧
      (κ = .nonrelativistic → 3 * pressure E V * V = 2 * K + U ∧
        bulkModulus E V ≤ 10 / 9 * (K / V) + 4 / 9 * (U / V)) := by
  have hB : bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) := by
    apply stiff_of_touch E (fun a ↦ Kf a / a + U) V hV h2
    · exact hconc.add (concaveOn_const U (convex_Ioi (0 : ℝ)))
    · filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
      have h1 : E (V * a ^ (-3 : ℝ)) ≤ Kf a + a * U := hle a ha
      have h2' : (Kf a / a + U) * a = Kf a + a * U := by
        rw [add_mul, div_mul_cancel₀ _ ha.ne', mul_comm U a]
      exact (div_le_iff₀ ha).mpr (h1.trans_eq h2'.symm)
    · rw [hKf1, div_one, heq]
  obtain ⟨pv, hK, hpv_le⟩ := hpv
  have hvir : 3 * pressure E V * V = pv + U := by
    apply virial_of_touch E Kf V U pv hV h2.1.self_of_nhds hK
    · exact (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).mono hle
    · rw [hKf1, heq]
  have hP_div : 3 * pressure E V = pv / V + U / V := by
    rw [← add_div, ← hvir, mul_div_cancel_right₀ _ hV.ne']
  have hE_div : E V / V = K / V + U / V := by
    rw [heq, add_div]
  have hpv_div : pv / V ≤ 2 * (K / V) := by
    calc pv / V ≤ (2 * K) / V := div_le_div_of_nonneg_right hpv_le hV.le
      _ = 2 * (K / V) := mul_div_assoc 2 K V
  refine ⟨hB, by linarith, fun hκ ↦ ?_⟩
  obtain ⟨_, hKf_nr⟩ := hnr hκ
  have hd_sq : HasDerivAt (fun a : ℝ ↦ a ^ 2 * K) (2 * K) 1 := by
    convert (hasDerivAt_pow 2 (1 : ℝ)).mul_const K using 1
    norm_num
  have hev : Kf =ᶠ[𝓝 (1 : ℝ)] fun a ↦ a ^ 2 * K :=
    (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).mono hKf_nr
  have hpv_eq : pv = 2 * K := hK.unique (hd_sq.congr_of_eventuallyEq hev)
  have hP_div' : 3 * pressure E V = 2 * (K / V) + U / V := by
    rw [hP_div, hpv_eq, mul_div_assoc]
  exact ⟨by rw [hvir, hpv_eq], by linarith⟩

theorem prove_cor_coulomb_radiation (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : IsBoundedBelow κ sys Ω) (S V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt (energyWithRadiation κ sys Ω S) V)
    (ϱ : MixedState N sys.d) (K U s : ℝ) (hϱ : IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ) (hs : 0 ≤ s)
    (hS : ENNReal.ofReal S ≤ entropy sys ϱ + ENNReal.ofReal s) (hKU : HasEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U)
    (hmin : energyWithRadiation κ sys Ω S V = K + U + radiationEnergy sys s V) :
    bulkModulus (energyWithRadiation κ sys Ω S) V ≤ 4 / 3 * pressure (energyWithRadiation κ sys Ω S) V +
        2 / 9 * (3 * pressure (energyWithRadiation κ sys Ω S) V - energyWithRadiation κ sys Ω S V / V) ∧
      bulkModulus (energyWithRadiation κ sys Ω S) V ≤ 5 / 3 * pressure (energyWithRadiation κ sys Ω S) V -
        1 / 9 * (U / V + radiationEnergy sys s V / V) ∧
      (κ = .nonrelativistic → 3 * pressure (energyWithRadiation κ sys Ω S) V - energyWithRadiation κ sys Ω S V / V = K / V ∧
        bulkModulus (energyWithRadiation κ sys Ω S) V ≤ 10 / 9 * (K / V) + 4 / 9 * (U / V) + 4 / 9 * (radiationEnergy sys s V / V)) := by
  obtain ⟨Kf, hKf1, hKf_st, hconc, _, hpv, hnr⟩ := state_curve κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ hϱ K U hKU
  have hle : ∀ a : ℝ, 0 < a →
      energyWithRadiation κ sys Ω S (V * a ^ (-3 : ℝ)) ≤ Kf a + a * (U + radiationEnergy sys s V) := by
    intro a ha
    have hW : 0 < V * a ^ (-3 : ℝ) := mul_pos hV (Real.rpow_pos_of_pos ha _)
    obtain ⟨hϱa, hKUa⟩ := hKf_st a ha
    rw [box_scale Ω V a hV ha] at hϱa hKUa
    have hrad := (radiationEnergy_scaling sys s V a hs hV ha).2
    have hmem : Kf a + a * (U + radiationEnergy sys s V) ∈
        energiesWithRadiation κ sys Ω S (V * a ^ (-3 : ℝ)) := by
      refine ⟨strainState (a⁻¹ • 1) ϱ, Kf a, a * U, s, hϱa, hs, ?_, hKUa, ?_⟩
      · rw [entropy_strain]
        exact hS
      · rw [hrad]
        ring
    exact csInf_le (bddBelow_energiesWithRadiation κ sys Ω hb S _ hW) hmem
  obtain ⟨h1, h2', h3⟩ := coulomb_of_touch κ (energyWithRadiation κ sys Ω S) Kf V K (U + radiationEnergy sys s V)
    hV h2 hKf1 hconc hpv hnr hle (by rw [hmin, add_assoc])
  refine ⟨by linarith, ?_, fun hκ ↦ ?_⟩
  · rw [add_div] at h2'
    exact h2'
  · obtain ⟨hvir, hBnr⟩ := h3 hκ
    refine ⟨?_, ?_⟩
    · have hP_div : 3 * pressure (energyWithRadiation κ sys Ω S) V =
          (2 * K + (U + radiationEnergy sys s V)) / V := by
        rw [← hvir, mul_div_cancel_right₀ _ hV.ne']
      have hE_div : energyWithRadiation κ sys Ω S V / V =
          (K + (U + radiationEnergy sys s V)) / V := by
        rw [hmin, add_assoc]
      rw [hP_div, hE_div, ← sub_div]
      congr 1
      ring
    · rw [add_div] at hBnr
      linarith

theorem prove_cor_coulomb (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : IsBoundedBelow κ sys Ω) (S V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt (energy κ sys Ω S) V)
    (ϱ : MixedState N sys.d) (K U : ℝ) (hϱ : IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ) (hS : ENNReal.ofReal S ≤ entropy sys ϱ)
    (hKU : HasEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U) (hmin : energy κ sys Ω S V = K + U) :
    bulkModulus (energy κ sys Ω S) V ≤ 5 / 3 * pressure (energy κ sys Ω S) V - 1 / 9 * (U / V) ∧
      (0 < pressure (energy κ sys Ω S) V → U ≤ 0 → bulkModulus (energy κ sys Ω S) V / pressure (energy κ sys Ω S) V ≤
        5 / 3 + |U / V| / (9 * pressure (energy κ sys Ω S) V)) ∧
      (κ = .nonrelativistic → 3 * pressure (energy κ sys Ω S) V * V = 2 * K + U ∧
        bulkModulus (energy κ sys Ω S) V ≤ 10 / 9 * (K / V) + 4 / 9 * (U / V)) := by
  obtain ⟨Kf, hKf1, hKf_st, hconc, _, hpv, hnr⟩ := state_curve κ sys (V ^ (1 / 3 : ℝ) • Ω) ϱ hϱ K U hKU
  have hle : ∀ a : ℝ, 0 < a → energy κ sys Ω S (V * a ^ (-3 : ℝ)) ≤ Kf a + a * U := by
    intro a ha
    have hW : 0 < V * a ^ (-3 : ℝ) := mul_pos hV (Real.rpow_pos_of_pos ha _)
    obtain ⟨hϱa, hKUa⟩ := hKf_st a ha
    rw [box_scale Ω V a hV ha] at hϱa hKUa
    have hmem : Kf a + a * U ∈ energies κ sys ((V * a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω) S := by
      refine ⟨strainState (a⁻¹ • 1) ϱ, Kf a, a * U, hϱa, ?_, hKUa, rfl⟩
      rw [entropy_strain]
      exact hS
    exact csInf_le (bddBelow_energies κ sys Ω hb S _ hW) hmem
  obtain ⟨_, h2', h3⟩ := coulomb_of_touch κ (energy κ sys Ω S) Kf V K U hV h2 hKf1 hconc hpv hnr hle hmin
  refine ⟨h2', fun hP hU ↦ ?_, h3⟩
  have habs : |U / V| = -(U / V) := abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hU hV.le)
  have hrhs : (5 / 3 + |U / V| / (9 * pressure (energy κ sys Ω S) V)) * pressure (energy κ sys Ω S) V =
      5 / 3 * pressure (energy κ sys Ω S) V - 1 / 9 * (U / V) := by
    rw [habs, add_mul, ← div_div, div_mul_cancel₀ _ hP.ne']
    ring
  exact (div_le_iff₀ hP).mpr (h2'.trans_eq hrhs.symm)

end StiffnessLimit
