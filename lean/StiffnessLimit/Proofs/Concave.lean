/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StateCurve

/-! # Theorem 2.1, with radiation, and the free energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma rpow_neg_three_one_third {a : ℝ} (ha : 0 < a) :
    (a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = a⁻¹ := by
  rw [← Real.rpow_mul ha.le, show (-3 : ℝ) * (1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma smul_div_inv_smul {a b : ℝ} (ha : 0 < a) {Ω : Set E3} :
    (b / a)⁻¹ • (a⁻¹ • Ω) = b⁻¹ • Ω := by
  rw [smul_smul]
  congr 1
  rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul]

private lemma mul_div_div_add {a b x U : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    b * ((x / (b / a) + U) / a) = x + b / a * U := by
  have h1 : x / (b / a) = x * a * b⁻¹ := by
    rw [div_eq_mul_inv, inv_div, div_eq_mul_inv]; ring
  rw [h1]
  calc b * ((x * a * b⁻¹ + U) / a)
      = x * (a * a⁻¹) * (b * b⁻¹) + b / a * U := by
          simp only [div_eq_mul_inv]; ring
    _ = x + b / a * U := by
          rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]; ring

private lemma concaveOn_comp_div_add_div {H : ℝ → ℝ} {a U : ℝ} (ha : 0 < a)
    (hH : ConcaveOn ℝ (Ioi 0) H) :
    ConcaveOn ℝ (Ioi 0) (fun b ↦ (H (b / a) + U) / a) := by
  refine ⟨convex_Ioi 0, fun b₁ hb₁ b₂ hb₂ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hconc := hH.2 (div_pos hb₁ ha) (div_pos hb₂ ha) ht₁ ht₂ ht
  simp only [smul_eq_mul] at hconc ⊢
  have harg : t₁ * (b₁ / a) + t₂ * (b₂ / a) = (t₁ * b₁ + t₂ * b₂) / a := by ring
  rw [harg] at hconc
  have h1 : t₁ * ((H (b₁ / a) + U) / a) + t₂ * ((H (b₂ / a) + U) / a) =
      (t₁ * H (b₁ / a) + t₂ * H (b₂ / a) + U) / a := by
    calc t₁ * ((H (b₁ / a) + U) / a) + t₂ * ((H (b₂ / a) + U) / a)
        = (t₁ * H (b₁ / a) + t₂ * H (b₂ / a) + (t₁ + t₂) * U) / a := by ring
      _ = (t₁ * H (b₁ / a) + t₂ * H (b₂ / a) + U) / a := by rw [ht, one_mul]
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

private lemma monotoneOn_comp_div_add_div {H : ℝ → ℝ} {a U : ℝ} (ha : 0 < a)
    (hH : MonotoneOn H (Ioi 0)) :
    MonotoneOn (fun b ↦ (H (b / a) + U) / a) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hle
  have h1 : H (b₁ / a) ≤ H (b₂ / a) :=
    hH (div_pos hb₁ ha) (div_pos hb₂ ha) (div_le_div_of_nonneg_right hle ha.le)
  exact div_le_div_of_nonneg_right (by linarith) ha.le

private lemma concaveOn_free_bound {H : ℝ → ℝ} {a U s : ℝ} (ha : 0 < a)
    (hH : ConcaveOn ℝ (Ioi 0) H) :
    ConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ ↦ (H (p.1 / a) + U) / a - p.2 * s) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)), fun p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hconc := (concaveOn_comp_div_add_div (U := U) ha hH).2 hp₁.1 hp₂.1 ht₁ ht₂ ht
  change t₁ • ((H (p₁.1 / a) + U) / a - p₁.2 * s) + t₂ • ((H (p₂.1 / a) + U) / a - p₂.2 * s) ≤
    (H ((t₁ • p₁.1 + t₂ • p₂.1) / a) + U) / a - (t₁ • p₁.2 + t₂ • p₂.2) * s
  simp only [smul_eq_mul] at hconc ⊢
  have h1 : t₁ * ((H (p₁.1 / a) + U) / a - p₁.2 * s) + t₂ * ((H (p₂.1 / a) + U) / a - p₂.2 * s) =
      (t₁ * ((H (p₁.1 / a) + U) / a) + t₂ * ((H (p₂.1 / a) + U) / a)) -
        (t₁ * p₁.2 + t₂ * p₂.2) * s := by
    ring
  rw [h1]
  linarith

private lemma monotoneOn_free_bound {H : ℝ → ℝ} {a U τ s : ℝ} (ha : 0 < a)
    (hH : MonotoneOn H (Ioi 0)) :
    MonotoneOn (fun b ↦ (H (b / a) + U) / a - τ * s) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hle
  have h1 := monotoneOn_comp_div_add_div (U := U) ha hH hb₁ hb₂ hle
  linarith

private lemma concaveOn_sInf_div {P : Type*} [AddCommGroup P] [Module ℝ P]
    {s : Set P} (hs : Convex ℝ s) {E : P → Set ℝ} {w : P → ℝ}
    (hw : ∀ p ∈ s, 0 < w p) (hbdd : ∀ p ∈ s, BddBelow (E p))
    (htrans : ∀ p ∈ s, ∀ e ∈ E p,
      ∃ g : P → ℝ, g p = e / w p ∧ ConcaveOn ℝ s g ∧ ∀ q ∈ s, w q * g q ∈ E q) :
    ConcaveOn ℝ s (fun p ↦ sInf (E p) / w p) := by
  refine ⟨hs, fun p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  let p := t₁ • p₁ + t₂ • p₂
  have hp : p ∈ s := hs hp₁ hp₂ ht₁ ht₂ ht
  by_cases hne : (E p).Nonempty
  · rw [le_div_iff₀ (hw p hp)]
    refine le_csInf hne fun e he ↦ ?_
    rw [← le_div_iff₀ (hw p hp)]
    obtain ⟨g, hgp, hg_conc, hg_mem⟩ := htrans p hp e he
    have h₁ : sInf (E p₁) / w p₁ ≤ g p₁ := by
      rw [div_le_iff₀ (hw p₁ hp₁), mul_comm]
      exact csInf_le (hbdd p₁ hp₁) (hg_mem p₁ hp₁)
    have h₂ : sInf (E p₂) / w p₂ ≤ g p₂ := by
      rw [div_le_iff₀ (hw p₂ hp₂), mul_comm]
      exact csInf_le (hbdd p₂ hp₂) (hg_mem p₂ hp₂)
    calc t₁ • (sInf (E p₁) / w p₁) + t₂ • (sInf (E p₂) / w p₂)
        = t₁ * (sInf (E p₁) / w p₁) + t₂ * (sInf (E p₂) / w p₂) := by simp only [smul_eq_mul]
      _ ≤ t₁ * g p₁ + t₂ * g p₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ ht₁) (mul_le_mul_of_nonneg_left h₂ ht₂)
      _ = t₁ • g p₁ + t₂ • g p₂ := by simp only [smul_eq_mul]
      _ ≤ g p := hg_conc.2 hp₁ hp₂ ht₁ ht₂ ht
      _ = e / w p := hgp
  · have hempty : ∀ q ∈ s, E q = ∅ := fun q hq ↦ by
      by_contra h
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr h
      obtain ⟨g, -, -, hg_mem⟩ := htrans q hq e he
      exact hne ⟨w p * g p, hg_mem p hp⟩
    simp only [hempty (t₁ • p₁ + t₂ • p₂) hp, hempty p₁ hp₁, hempty p₂ hp₂, Real.sInf_empty,
      zero_div, smul_zero, add_zero, le_refl]

private lemma monotoneOn_sInf_div {E : ℝ → Set ℝ}
    (hbdd : ∀ a ∈ Ioi (0 : ℝ), BddBelow (E a))
    (htrans : ∀ a ∈ Ioi (0 : ℝ), ∀ e ∈ E a,
      ∃ g : ℝ → ℝ, g a = e / a ∧ MonotoneOn g (Ioi 0) ∧ ∀ b ∈ Ioi (0 : ℝ), b * g b ∈ E b) :
    MonotoneOn (fun a : ℝ ↦ sInf (E a) / a) (Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hle
  by_cases hne : (E a₂).Nonempty
  · rw [le_div_iff₀ ha₂]
    refine le_csInf hne fun e he ↦ ?_
    rw [← le_div_iff₀ ha₂]
    obtain ⟨g, hga₂, hg_mono, hg_mem⟩ := htrans a₂ ha₂ e he
    have h₁ : sInf (E a₁) / a₁ ≤ g a₁ := by
      rw [div_le_iff₀ ha₁, mul_comm]
      exact csInf_le (hbdd a₁ ha₁) (hg_mem a₁ ha₁)
    calc sInf (E a₁) / a₁ ≤ g a₁ := h₁
      _ ≤ g a₂ := hg_mono ha₁ ha₂ hle
      _ = e / a₂ := hga₂
  · have hE₂ : E a₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hE₁ : E a₁ = ∅ := by
      by_contra h
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr h
      obtain ⟨g, -, -, hg_mem⟩ := htrans a₁ ha₁ e he
      exact hne ⟨a₂ * g a₂, hg_mem a₂ ha₂⟩
    simp only [hE₁, hE₂, Real.sInf_empty, zero_div, le_refl]

private lemma obeysLaw_sInf {E : ℝ → Set ℝ}
    (hbdd : ∀ a ∈ Ioi (0 : ℝ), BddBelow (E a))
    (htrans : ∀ a ∈ Ioi (0 : ℝ), ∀ e ∈ E a,
      ∃ g : ℝ → ℝ, g a = e / a ∧ ConcaveOn ℝ (Ioi 0) g ∧ MonotoneOn g (Ioi 0) ∧
        ∀ b ∈ Ioi (0 : ℝ), b * g b ∈ E b) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ sInf (E a) / a) ∧
      MonotoneOn (fun a : ℝ ↦ sInf (E a) / a) (Ioi 0) :=
  ⟨concaveOn_sInf_div (convex_Ioi (0 : ℝ)) (w := fun a ↦ a) (fun _ ha ↦ ha) hbdd
      (fun a ha e he ↦ by
        obtain ⟨g, h1, h2, -, h4⟩ := htrans a ha e he
        exact ⟨g, h1, h2, h4⟩),
    monotoneOn_sInf_div hbdd
      (fun a ha e he ↦ by
        obtain ⟨g, h1, -, h3, h4⟩ := htrans a ha e he
        exact ⟨g, h1, h3, h4⟩)⟩

private lemma radiationConstant_pos (sys : Matter N) : 0 < sys.radiationConstant := by
  unfold Matter.radiationConstant
  have hpi := Real.pi_pos
  have hkB := sys.kB_pos
  have hhbar := sys.hbar_pos
  have hc := sys.c_pos
  positivity

theorem prove_matter_obeys_law (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hb : IsBoundedBelow κ sys Ω) (S : ℝ) :
    ObeysLaw (energy κ sys Ω S) := by
  let E : ℝ → Set ℝ := fun a ↦ energies κ sys ((a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω) S
  have hbdd : ∀ a ∈ Ioi (0 : ℝ), BddBelow (E a) := fun a ha ↦ by
    dsimp only [E]
    rw [rpow_neg_three_one_third ha]
    exact (hb a⁻¹ (inv_pos.mpr ha)).mono fun e he ↦ by
      obtain ⟨ϱ, K, U, hϱ, -, hKU, rfl⟩ := he
      exact ⟨ϱ, K, U, hϱ, by rw [ENNReal.ofReal_zero]; exact zero_le, hKU, rfl⟩
  have htrans : ∀ a ∈ Ioi (0 : ℝ), ∀ e ∈ E a,
      ∃ g : ℝ → ℝ, g a = e / a ∧ ConcaveOn ℝ (Ioi 0) g ∧ MonotoneOn g (Ioi 0) ∧
        ∀ b ∈ Ioi (0 : ℝ), b * g b ∈ E b := by
    intro a ha e he
    obtain ⟨ϱ, K, U, hϱ, hS, hKU, rfl⟩ := he
    rw [rpow_neg_three_one_third ha] at hϱ hKU
    obtain ⟨Kf, hKf1, hKf_mem, hKf_conc, hKf_mono, -, -⟩ :=
      state_curve κ sys (a⁻¹ • Ω) ϱ hϱ K U hKU
    refine ⟨fun b ↦ (Kf (b / a) / (b / a) + U) / a, ?_,
      concaveOn_comp_div_add_div ha hKf_conc, monotoneOn_comp_div_add_div ha hKf_mono, ?_⟩
    · dsimp only
      rw [div_self ha.ne', hKf1, div_one]
    · intro b hb'
      have hc : 0 < b / a := div_pos hb' ha
      obtain ⟨hstate, henerg⟩ := hKf_mem (b / a) hc
      have hreg : (b / a)⁻¹ • (a⁻¹ • Ω) = (b ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω := by
        rw [smul_div_inv_smul ha, rpow_neg_three_one_third hb']
      rw [hreg] at hstate henerg
      refine ⟨strainState ((b / a)⁻¹ • 1) ϱ, Kf (b / a), (b / a) * U, hstate, ?_, henerg, ?_⟩
      · rw [entropy_strain]; exact hS
      · exact mul_div_div_add ha.ne' hb'.ne'
  exact obeysLaw_sInf hbdd htrans

theorem radiationEnergy_scaling (sys : Matter N) (s V a : ℝ) (hs : 0 ≤ s) (hV : 0 < V) (ha : 0 < a) :
    0 ≤ radiationEnergy sys s V ∧ radiationEnergy sys s (V * a ^ (-3 : ℝ)) = a * radiationEnergy sys s V := by
  unfold radiationEnergy
  have hα : 0 < sys.radiationConstant := radiationConstant_pos sys
  set α := sys.radiationConstant
  have hx : 0 ≤ 3 * s / (4 * α * V) := by positivity
  refine ⟨mul_nonneg (mul_nonneg hα.le hV.le) (Real.rpow_nonneg hx _), ?_⟩
  have harg : 3 * s / (4 * α * (V * a ^ (-3 : ℝ))) = (3 * s / (4 * α * V)) * a ^ (3 : ℝ) := by
    have hinv : (a ^ (-3 : ℝ))⁻¹ = a ^ (3 : ℝ) := by
      rw [Real.rpow_neg ha.le, inv_inv]
    calc 3 * s / (4 * α * (V * a ^ (-3 : ℝ)))
        = 3 * s / (4 * α * V) * (a ^ (-3 : ℝ))⁻¹ := by
            simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ = (3 * s / (4 * α * V)) * a ^ (3 : ℝ) := by rw [hinv]
  rw [harg, Real.mul_rpow hx (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
    show (3 : ℝ) * (4 / 3 : ℝ) = 4 by norm_num]
  have hpow : a ^ (-3 : ℝ) * a ^ (4 : ℝ) = a := by
    rw [← Real.rpow_add ha, show (-3 : ℝ) + 4 = 1 by norm_num, Real.rpow_one]
  calc α * (V * a ^ (-3 : ℝ)) * ((3 * s / (4 * α * V)) ^ (4 / 3 : ℝ) * a ^ (4 : ℝ))
      = (a ^ (-3 : ℝ) * a ^ (4 : ℝ)) * (α * V * (3 * s / (4 * α * V)) ^ (4 / 3 : ℝ)) := by ring
    _ = a * (α * V * (3 * s / (4 * α * V)) ^ (4 / 3 : ℝ)) := by rw [hpow]

theorem prove_matter_with_radiation (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hb : IsBoundedBelow κ sys Ω) (S : ℝ) :
    ObeysLaw (energyWithRadiation κ sys Ω S) := by
  let E : ℝ → Set ℝ := fun a ↦ energiesWithRadiation κ sys Ω S (a ^ (-3 : ℝ))
  have hbdd : ∀ a ∈ Ioi (0 : ℝ), BddBelow (E a) := fun a ha ↦ by
    obtain ⟨M, hM⟩ := hb a⁻¹ (inv_pos.mpr ha)
    refine ⟨M, fun e he ↦ ?_⟩
    obtain ⟨ϱ, K, U, s, hϱ, hs, -, hKU, rfl⟩ := he
    rw [rpow_neg_three_one_third ha] at hϱ hKU
    have h1 : M ≤ K + U :=
      hM ⟨ϱ, K, U, hϱ, by rw [ENNReal.ofReal_zero]; exact zero_le, hKU, rfl⟩
    have h2 : 0 ≤ radiationEnergy sys s (a ^ (-3 : ℝ)) :=
      (radiationEnergy_scaling sys s (a ^ (-3 : ℝ)) 1 hs (Real.rpow_pos_of_pos ha _) one_pos).1
    linarith
  have htrans : ∀ a ∈ Ioi (0 : ℝ), ∀ e ∈ E a,
      ∃ g : ℝ → ℝ, g a = e / a ∧ ConcaveOn ℝ (Ioi 0) g ∧ MonotoneOn g (Ioi 0) ∧
        ∀ b ∈ Ioi (0 : ℝ), b * g b ∈ E b := by
    intro a ha e he
    obtain ⟨ϱ, K, U, s, hϱ, hs, hS, hKU, rfl⟩ := he
    rw [rpow_neg_three_one_third ha] at hϱ hKU
    obtain ⟨Kf, hKf1, hKf_mem, hKf_conc, hKf_mono, -, -⟩ :=
      state_curve κ sys (a⁻¹ • Ω) ϱ hϱ K U hKU
    let R := radiationEnergy sys s (a ^ (-3 : ℝ))
    refine ⟨fun b ↦ (Kf (b / a) / (b / a) + (U + R)) / a, ?_,
      concaveOn_comp_div_add_div ha hKf_conc, monotoneOn_comp_div_add_div ha hKf_mono, ?_⟩
    · dsimp only [R]
      rw [div_self ha.ne', hKf1, div_one]
      ring
    · intro b hb'
      have hc : 0 < b / a := div_pos hb' ha
      obtain ⟨hstate, henerg⟩ := hKf_mem (b / a) hc
      have hreg : (b / a)⁻¹ • (a⁻¹ • Ω) = (b ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω := by
        rw [smul_div_inv_smul ha, rpow_neg_three_one_third hb']
      rw [hreg] at hstate henerg
      have hab : a * (b / a) = b := by
        rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one]
      have hV : b ^ (-3 : ℝ) = a ^ (-3 : ℝ) * (b / a) ^ (-3 : ℝ) := by
        rw [← Real.mul_rpow ha.le hc.le, hab]
      have hrad : radiationEnergy sys s (b ^ (-3 : ℝ)) = b / a * R := by
        rw [hV]
        exact (radiationEnergy_scaling sys s (a ^ (-3 : ℝ)) (b / a) hs
          (Real.rpow_pos_of_pos ha _) hc).2
      refine ⟨strainState ((b / a)⁻¹ • 1) ϱ, Kf (b / a), (b / a) * U, s,
        hstate, hs, ?_, henerg, ?_⟩
      · rw [entropy_strain]; exact hS
      · rw [hrad, mul_div_div_add ha.ne' hb'.ne']; ring
  exact obeysLaw_sInf hbdd htrans

/-- `F / a` is jointly concave in `(a, T/a)`, and at fixed `T/a` it does not decrease with `a`. -/
theorem prove_free_energy (κ : Kinetic) (sys : Matter N) (Ω : Set E3)
    (hb : ∀ T V : ℝ, 0 < T → 0 < V → BddBelow (freeEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) T)) :
    ConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ ↦ freeEnergy κ sys Ω (p.2 * p.1) (p.1 ^ (-3 : ℝ)) / p.1) ∧
      ∀ τ : ℝ, 0 < τ → MonotoneOn (fun a : ℝ ↦ freeEnergy κ sys Ω (τ * a) (a ^ (-3 : ℝ)) / a) (Ioi 0) := by
  let E : ℝ × ℝ → Set ℝ := fun p ↦ freeEnergies κ sys ((p.1 ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω) (p.2 * p.1)
  have hbdd : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), BddBelow (E p) := fun p hp ↦
    hb (p.2 * p.1) (p.1 ^ (-3 : ℝ)) (mul_pos hp.2 hp.1) (Real.rpow_pos_of_pos hp.1 _)
  have htrans : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ∀ f ∈ E p,
      ∃ g : ℝ × ℝ → ℝ, g p = f / p.1 ∧ ConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) g ∧
        MonotoneOn (fun b ↦ g (b, p.2)) (Ioi 0) ∧
        ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), q.1 * g q ∈ E q := by
    intro p hp f hf
    obtain ⟨ϱ, K, U, s, hϱ, hs, hent, hKU, rfl⟩ := hf
    rw [rpow_neg_three_one_third hp.1] at hϱ hKU
    obtain ⟨Kf, hKf1, hKf_mem, hKf_conc, hKf_mono, -, -⟩ :=
      state_curve κ sys (p.1⁻¹ • Ω) ϱ hϱ K U hKU
    refine ⟨fun q ↦ (Kf (q.1 / p.1) / (q.1 / p.1) + U) / p.1 - q.2 * s, ?_,
      concaveOn_free_bound hp.1 hKf_conc, monotoneOn_free_bound hp.1 hKf_mono, ?_⟩
    · dsimp only
      rw [div_self hp.1.ne', hKf1, div_one, sub_div]
      have h1 : p.2 * p.1 * s / p.1 = p.2 * s := by
        calc p.2 * p.1 * s / p.1
            = p.2 * s * (p.1 * p.1⁻¹) := by simp only [div_eq_mul_inv]; ring
          _ = p.2 * s := by rw [mul_inv_cancel₀ hp.1.ne', mul_one]
      rw [h1]
    · intro q hq
      have hc : 0 < q.1 / p.1 := div_pos hq.1 hp.1
      obtain ⟨hstate, henerg⟩ := hKf_mem (q.1 / p.1) hc
      have hreg : (q.1 / p.1)⁻¹ • (p.1⁻¹ • Ω) = (q.1 ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω := by
        rw [smul_div_inv_smul hp.1, rpow_neg_three_one_third hq.1]
      rw [hreg] at hstate henerg
      refine ⟨strainState ((q.1 / p.1)⁻¹ • 1) ϱ, Kf (q.1 / p.1), (q.1 / p.1) * U, s,
        hstate, hs, ?_, henerg, ?_⟩
      · rw [entropy_strain]; exact hent
      · rw [mul_sub, mul_div_div_add hp.1.ne' hq.1.ne']; ring
  refine ⟨concaveOn_sInf_div ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)))
      (E := E) (w := Prod.fst) (fun _ hp ↦ hp.1) hbdd
      (fun p hp f hf ↦ by
        obtain ⟨g, h1, h2, -, h4⟩ := htrans p hp f hf
        exact ⟨g, h1, h2, h4⟩),
    fun τ hτ ↦ monotoneOn_sInf_div (E := fun a ↦ E (a, τ))
      (fun a ha ↦ hbdd (a, τ) ⟨ha, hτ⟩)
      (fun a ha f hf ↦ by
        obtain ⟨g, h1, -, h3, h4⟩ := htrans (a, τ) ⟨ha, hτ⟩ f hf
        exact ⟨fun b ↦ g (b, τ), h1, h3, fun b hb' ↦ h4 (b, τ) ⟨hb', hτ⟩⟩)⟩

end StiffnessLimit
