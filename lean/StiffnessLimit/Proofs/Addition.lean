/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Concave

/-! # Further energies that become proportional to a -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

theorem prove_matter_with_addition_obeys_law (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (A : Set E3 → MixedState N sys.d → ℝ)
    (hA : ∀ (D : Set E3) (ϱ : MixedState N sys.d) (a : ℝ), 0 < a → IsState sys D ϱ → A (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) = a * A D ϱ)
    (S : ℝ) (hb : ∀ V : ℝ, 0 < V → BddBelow (energiesWithAddition κ sys (V ^ (1 / 3 : ℝ) • Ω) A S)) :
    ObeysLaw (fun V ↦ sInf (energiesWithAddition κ sys (V ^ (1 / 3 : ℝ) • Ω) A S)) := by
  let ESet (a : ℝ) : Set ℝ := energiesWithAddition κ sys (a⁻¹ • Ω) A S
  let G (a : ℝ) : ℝ := sInf (ESet a) / a
  have hrpow : ∀ {a : ℝ}, 0 < a → (a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = a⁻¹ := by
    intro a ha
    rw [← Real.rpow_mul ha.le, show (-3 : ℝ) * (1 / 3 : ℝ) = -(1 : ℝ) by norm_num,
      Real.rpow_neg ha.le, Real.rpow_one]
  have hbdd : ∀ {a : ℝ}, 0 < a → BddBelow (ESet a) := by
    intro a ha
    have h := hb (a ^ (-3 : ℝ)) (Real.rpow_pos_of_pos ha (-3 : ℝ))
    rw [hrpow ha] at h
    exact h
  have hG_eq : ∀ {a : ℝ}, 0 < a →
      sInf (energiesWithAddition κ sys ((a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω) A S) / a = G a := by
    intro a ha
    dsimp only [G, ESet]
    rw [hrpow ha]
  have htrans : ∀ {a e : ℝ}, 0 < a → e ∈ ESet a →
      ∃ H : ℝ → ℝ, ∃ R : ℝ,
        H 1 + R = e ∧
        ConcaveOn ℝ (Ioi 0) H ∧
        MonotoneOn H (Ioi 0) ∧
        ∀ {b : ℝ}, 0 < b → (ESet b).Nonempty ∧ G b ≤ (H (b / a) + R) / a := by
    intro a e ha he
    rcases he with ⟨ϱ, K, U, hϱ, hS, hKU, rfl⟩
    rcases state_curve κ sys (a⁻¹ • Ω) ϱ hϱ K U hKU with
      ⟨Kf, hKf1, hKf_dil, hKf_conc, hKf_mono, _, _⟩
    refine ⟨fun x ↦ Kf x / x, U + A (a⁻¹ • Ω) ϱ, ?_, hKf_conc, hKf_mono, ?_⟩
    · dsimp only
      rw [hKf1, div_one, ← add_assoc]
    · intro b hb_pos
      dsimp only
      set x : ℝ := b / a with hx_def
      have hx : 0 < x := div_pos hb_pos ha
      have hb_eq : b = x * a := (div_eq_iff ha.ne').mp hx_def.symm
      have hscal : x⁻¹ * a⁻¹ = b⁻¹ := by
        apply mul_left_cancel₀ hb_pos.ne'
        rw [mul_inv_cancel₀ hb_pos.ne', hb_eq]
        have h1 : x * a * (x⁻¹ * a⁻¹) = (x * x⁻¹) * (a * a⁻¹) := by ring
        rw [h1, mul_inv_cancel₀ hx.ne', mul_inv_cancel₀ ha.ne', one_mul]
      have hD : x⁻¹ • (a⁻¹ • Ω) = b⁻¹ • Ω := by
        rw [smul_smul, hscal]
      have hdil := hKf_dil x hx
      rw [hD] at hdil
      have hS' : ENNReal.ofReal S ≤ entropy sys (strainState (x⁻¹ • 1) ϱ) := by
        rwa [entropy_strain]
      have hA' : A (b⁻¹ • Ω) (strainState (x⁻¹ • 1) ϱ) = x * A (a⁻¹ • Ω) ϱ := by
        rw [← hD]
        exact hA (a⁻¹ • Ω) ϱ x hx hϱ
      have hmem : Kf x + x * U + x * A (a⁻¹ • Ω) ϱ ∈ ESet b :=
        ⟨strainState (x⁻¹ • 1) ϱ, Kf x, x * U, hdil.1, hS', hdil.2, by rw [hA']⟩
      refine ⟨⟨_, hmem⟩, ?_⟩
      have hle_inf : sInf (ESet b) ≤ Kf x + x * U + x * A (a⁻¹ • Ω) ϱ :=
        csInf_le (hbdd hb_pos) hmem
      have hdiv : sInf (ESet b) / b ≤ (Kf x + x * U + x * A (a⁻¹ • Ω) ϱ) / b :=
        div_le_div_of_nonneg_right hle_inf hb_pos.le
      have halg : (Kf x + x * U + x * A (a⁻¹ • Ω) ϱ) / b =
          (Kf x / x + (U + A (a⁻¹ • Ω) ϱ)) / a := by
        rw [div_eq_iff hb_pos.ne', hb_eq]
        have h1 : (Kf x / x + (U + A (a⁻¹ • Ω) ϱ)) / a * (x * a) =
            (Kf x / x + (U + A (a⁻¹ • Ω) ϱ)) * x * (a / a) := by ring
        rw [h1, div_self ha.ne', mul_one]
        have h2 : (Kf x / x + (U + A (a⁻¹ • Ω) ϱ)) * x =
            Kf x * (x / x) + x * U + x * A (a⁻¹ • Ω) ϱ := by ring
        rw [h2, div_self hx.ne']
        ring
      exact hdiv.trans_eq halg
  have hempty : ∀ {a b : ℝ}, 0 < a → 0 < b → ¬ (ESet a).Nonempty → G b = 0 := by
    intro a b ha hb_pos hna
    have hnb : ¬ (ESet b).Nonempty := by
      rintro ⟨e, he⟩
      rcases htrans hb_pos he with ⟨_, _, _, _, _, hbound⟩
      exact hna (hbound ha).1
    have heb : ESet b = ∅ := Set.not_nonempty_iff_eq_empty.mp hnb
    rw [show G b = sInf (ESet b) / b from rfl, heb, Real.sInf_empty, zero_div]
  constructor
  · refine ⟨convex_Ioi 0, ?_⟩
    intro a₁ ha₁ a₂ ha₂ t₁ t₂ ht₁ ht₂ ht
    have ha₁' : 0 < a₁ := ha₁
    have ha₂' : 0 < a₂ := ha₂
    have ha_mem : t₁ • a₁ + t₂ • a₂ ∈ Ioi (0 : ℝ) := convex_Ioi (0 : ℝ) ha₁ ha₂ ht₁ ht₂ ht
    simp only [smul_eq_mul] at ha_mem ⊢
    set a : ℝ := t₁ * a₁ + t₂ * a₂ with ha_def
    have ha : 0 < a := ha_mem
    rw [hG_eq ha₁', hG_eq ha₂', hG_eq ha]
    by_cases hne : (ESet a).Nonempty
    · rw [show G a = sInf (ESet a) / a from rfl, le_div_iff₀ ha]
      refine le_csInf hne fun e he ↦ ?_
      rw [← le_div_iff₀ ha]
      rcases htrans ha he with ⟨H, R, hH1, hH_conc, _, hbound⟩
      have h1 : G a₁ ≤ (H (a₁ / a) + R) / a := (hbound ha₁').2
      have h2 : G a₂ ≤ (H (a₂ / a) + R) / a := (hbound ha₂').2
      have hx₁ : a₁ / a ∈ Ioi (0 : ℝ) := div_pos ha₁' ha
      have hx₂ : a₂ / a ∈ Ioi (0 : ℝ) := div_pos ha₂' ha
      have hcomb : t₁ * (a₁ / a) + t₂ * (a₂ / a) = 1 := by
        have hnum : t₁ * (a₁ / a) + t₂ * (a₂ / a) = (t₁ * a₁ + t₂ * a₂) / a := by ring
        rw [hnum, ← ha_def, div_self ha.ne']
      have hconc := hH_conc.2 hx₁ hx₂ ht₁ ht₂ ht
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      calc t₁ * G a₁ + t₂ * G a₂
          ≤ t₁ * ((H (a₁ / a) + R) / a) + t₂ * ((H (a₂ / a) + R) / a) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 ht₁) (mul_le_mul_of_nonneg_left h2 ht₂)
        _ = (t₁ * H (a₁ / a) + t₂ * H (a₂ / a) + (t₁ + t₂) * R) / a := by ring
        _ = (t₁ * H (a₁ / a) + t₂ * H (a₂ / a) + R) / a := by rw [ht, one_mul]
        _ ≤ (H 1 + R) / a := div_le_div_of_nonneg_right (add_le_add hconc le_rfl) ha.le
        _ = e / a := by rw [hH1]
    · rw [hempty ha ha₁' hne, hempty ha ha₂' hne, hempty ha ha hne]
      simp
  · intro a₁ ha₁ a₂ ha₂ hle
    have ha₁' : 0 < a₁ := ha₁
    have ha₂' : 0 < a₂ := ha₂
    dsimp only
    rw [hG_eq ha₁', hG_eq ha₂']
    by_cases hne : (ESet a₂).Nonempty
    · rw [show G a₂ = sInf (ESet a₂) / a₂ from rfl, le_div_iff₀ ha₂']
      refine le_csInf hne fun e he ↦ ?_
      rw [← le_div_iff₀ ha₂']
      rcases htrans ha₂' he with ⟨H, R, hH1, _, hH_mono, hbound⟩
      have h1 : G a₁ ≤ (H (a₁ / a₂) + R) / a₂ := (hbound ha₁').2
      have hx : a₁ / a₂ ∈ Ioi (0 : ℝ) := div_pos ha₁' ha₂'
      have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
      have hx_le : a₁ / a₂ ≤ 1 := (div_le_one ha₂').mpr hle
      have hmono : H (a₁ / a₂) ≤ H 1 := hH_mono hx h1_mem hx_le
      calc G a₁
          ≤ (H (a₁ / a₂) + R) / a₂ := h1
        _ ≤ (H 1 + R) / a₂ := div_le_div_of_nonneg_right (add_le_add hmono le_rfl) ha₂'.le
        _ = e / a₂ := by rw [hH1]
    · rw [hempty ha₂' ha₁' hne, hempty ha₂' ha₂' hne]

end StiffnessLimit
