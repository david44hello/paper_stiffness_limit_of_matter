/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Stiff

/-! # Corollary 2.5, the bounds -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma rpow_neg_three {b : ℝ} (hb : 0 < b) : b ^ (-3 : ℝ) = (b ^ 3)⁻¹ := by
  rw [Real.rpow_neg hb.le]
  congr 1
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.rpow_add hb, Real.rpow_add hb, Real.rpow_one]
  ring

private lemma rpow_neg_three_pos {b : ℝ} (hb : 0 < b) : 0 < b ^ (-3 : ℝ) := by
  rw [rpow_neg_three hb]
  exact inv_pos.2 (pow_pos hb 3)

private lemma rpow_neg_three_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y ^ (-3 : ℝ) < x ^ (-3 : ℝ) := by
  have hy : 0 < y := hx.trans hxy
  rw [rpow_neg_three hx, rpow_neg_three hy]
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hy3 : 0 < y ^ 3 := pow_pos hy 3
  have hcube : x ^ 3 < y ^ 3 := by
    have h1 : 0 < y - x := by linarith
    have h2 : 0 < y ^ 2 + y * x + x ^ 2 := by nlinarith
    have h3 : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
    nlinarith [mul_pos h1 h2]
  have hmul : (y ^ 3)⁻¹ * (x ^ 3 * y ^ 3) < (x ^ 3)⁻¹ * (x ^ 3 * y ^ 3) := by
    have hx3_ne : x ^ 3 ≠ 0 := hx3.ne'
    have hy3_ne : y ^ 3 ≠ 0 := hy3.ne'
    have h1 : (y ^ 3)⁻¹ * (x ^ 3 * y ^ 3) = x ^ 3 := by field_simp <;> ring
    have h2 : (x ^ 3)⁻¹ * (x ^ 3 * y ^ 3) = y ^ 3 := by field_simp <;> ring
    linarith
  exact lt_of_mul_lt_mul_right hmul (mul_pos hx3 hy3).le

private lemma concave_chord {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {x y z : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
    f x + (f z - f x) / (z - x) * (y - x) ≤ f y := by
  have hxz : 0 < z - x := by linarith
  have hxz_ne : z - x ≠ 0 := hxz.ne'
  let w₁ : ℝ := (z - y) / (z - x)
  let w₂ : ℝ := (y - x) / (z - x)
  have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hxz.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hxz.le
  have hsum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    field_simp <;> ring
  have hcomb : w₁ • x + w₂ • z = y := by
    simp only [w₁, w₂, smul_eq_mul]
    field_simp <;> ring
  have h := hf.2 hx hz hw₁ hw₂ hsum
  rw [hcomb] at h
  simp only [w₁, w₂, smul_eq_mul] at h
  have heq : f x + (f z - f x) / (z - x) * (y - x) =
      (z - y) / (z - x) * f x + (y - x) / (z - x) * f z := by
    field_simp <;> ring
  linarith

private lemma concave_secant_le_left {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {x y z : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
    (f z - f x) / (z - x) ≤ (f y - f x) / (y - x) := by
  have hc := concave_chord hf hx hz hxy hyz
  rw [le_div_iff₀ (by linarith : 0 < y - x)]
  linarith

private lemma concave_right_le_secant {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {x y z : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
    (f z - f y) / (z - y) ≤ (f z - f x) / (z - x) := by
  have hc := concave_chord hf hx hz hxy hyz
  have hxz_ne : z - x ≠ 0 := by linarith
  rw [div_le_iff₀ (by linarith : 0 < z - y)]
  have heq : f z - (f x + (f z - f x) / (z - x) * (y - x)) =
      (f z - f x) / (z - x) * (z - y) := by
    field_simp <;> ring
  linarith

private lemma concave_secant_le_derivWithin_Ioi {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {x z f' : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxz : x < z)
    (hd : HasDerivWithinAt f f' (Ioi x) x) :
    (f z - f x) / (z - x) ≤ f' := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hdiff : Ioi x \ {x} = Ioi x := by
    ext y
    simp only [mem_diff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    intro hy
    exact ne_of_gt hy
  rw [hdiff] at ht
  have hmem : Ioi x ∩ Iio z ∈ 𝓝[Ioi x] x :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hxz))
  have hev : ∀ᶠ y in 𝓝[Ioi x] x, (f z - f x) / (z - x) ≤ slope f x y := by
    filter_upwards [hmem] with y ⟨hxy, hyz⟩
    rw [slope_def_field]
    exact concave_secant_le_left hf hx hz hxy hyz
  exact ge_of_tendsto ht hev

private lemma concave_derivWithin_Iio_le_secant {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {x z f' : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxz : x < z)
    (hd : HasDerivWithinAt f f' (Iio z) z) :
    f' ≤ (f z - f x) / (z - x) := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hdiff : Iio z \ {z} = Iio z := by
    ext y
    simp only [mem_diff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]
    intro hy
    exact ne_of_lt hy
  rw [hdiff] at ht
  have hmem : Iio z ∩ Ioi x ∈ 𝓝[Iio z] z :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hxz))
  have hev : ∀ᶠ y in 𝓝[Iio z] z, slope f z y ≤ (f z - f x) / (z - x) := by
    filter_upwards [hmem] with y ⟨hyz, hxy⟩
    rw [mem_Iio] at hyz
    rw [mem_Ioi] at hxy
    rw [slope_def_field]
    have h1 : y - z ≠ 0 := by linarith
    have h2 : z - y ≠ 0 := by linarith
    have heq : (f y - f z) / (y - z) = (f z - f y) / (z - y) := by
      field_simp <;> ring
    rw [heq]
    exact concave_right_le_secant hf hx hz hxy hyz
  exact le_of_tendsto ht hev

private lemma pressure_le_of_convex {E : ℝ → ℝ} (hconv : ConvexOn ℝ (Ioi 0) E)
    {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hdu : DifferentiableAt ℝ E u) (hdv : DifferentiableAt ℝ E v) :
    pressure E v ≤ pressure E u := by
  have hv : 0 < v := hu.trans huv
  have hneg : ConcaveOn ℝ (Ioi 0) (fun x ↦ -E x) := by
    refine ⟨hconv.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith
  have h1 : (-E v - -E u) / (v - u) ≤ -deriv E u :=
    concave_secant_le_derivWithin_Ioi hneg hu hv huv hdu.hasDerivAt.neg.hasDerivWithinAt
  have h2 : -deriv E v ≤ (-E v - -E u) / (v - u) :=
    concave_derivWithin_Iio_le_secant hneg hu hv huv hdv.hasDerivAt.neg.hasDerivWithinAt
  dsimp only [pressure]
  linarith

theorem prove_cor_two (E : ℝ → ℝ) (hE : ObeysLaw E) (a₁ a₂ a G₁' G₂' : ℝ) (h₁ : 0 < a₁) (h₁a : a₁ < a) (ha₂ : a < a₂)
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
  intro G₁ G₂ g σ g₀
  have ha : 0 < a := h₁.trans h₁a
  have h₂ : 0 < a₂ := ha.trans ha₂
  let G : ℝ → ℝ := fun b ↦ E (b ^ (-3 : ℝ)) / b
  have hconc : ConcaveOn ℝ (Ioi 0) G := hE.1
  have hpow_deriv : HasDerivAt (fun b : ℝ ↦ b ^ (-3 : ℝ)) (-3 / a ^ 4) a := by
    have h1 : HasDerivAt (fun b : ℝ ↦ b ^ 3) (((3 : ℕ) : ℝ) * a ^ (3 - 1)) a := hasDerivAt_pow 3 a
    have h2 : HasDerivAt (fun b : ℝ ↦ (b ^ 3)⁻¹)
        (-(((3 : ℕ) : ℝ) * a ^ (3 - 1)) / (a ^ 3) ^ 2) a :=
      h1.inv (pow_ne_zero 3 ha.ne')
    have h3 : (fun b : ℝ ↦ b ^ (-3 : ℝ)) =ᶠ[𝓝 a] (fun b : ℝ ↦ (b ^ 3)⁻¹) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ha) fun b hb ↦ rpow_neg_three hb
    have h4 := h2.congr_of_eventuallyEq h3
    have heq : -(((3 : ℕ) : ℝ) * a ^ (3 - 1)) / (a ^ 3) ^ 2 = -3 / a ^ 4 := by
      have ha_ne : a ≠ 0 := ha.ne'
      push_cast
      change -(3 * a ^ 2) / (a ^ 3) ^ 2 = -3 / a ^ 4
      field_simp <;> ring
    rwa [heq] at h4
  let G' : ℝ := (deriv E (a ^ (-3 : ℝ)) * (-3 / a ^ 4) * a - E (a ^ (-3 : ℝ)) * 1) / a ^ 2
  have hG_a : HasDerivAt G G' a := by
    have hcomp : HasDerivAt (fun b : ℝ ↦ E (b ^ (-3 : ℝ)))
        (deriv E (a ^ (-3 : ℝ)) * (-3 / a ^ 4)) a :=
      HasDerivAt.comp a h.hasDerivAt hpow_deriv
    exact hcomp.div (hasDerivAt_id a) ha.ne'
  have hGa_eq : G a + a * G' = 3 * pressure E (a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) / a := by
    have ha_ne : a ≠ 0 := ha.ne'
    dsimp only [G, G', pressure]
    rw [rpow_neg_three ha]
    field_simp <;> ring
  have hg₀_le : g₀ ≤ G a := concave_chord hconc h₁ h₂ h₁a ha₂
  have hGa_le₁ : G a ≤ G₁ + G₁' * (a - a₁) := by
    have hs := concave_secant_le_derivWithin_Ioi hconc h₁ ha h₁a hG₁
    change (G a - G₁) / (a - a₁) ≤ G₁' at hs
    rw [div_le_iff₀ (by linarith : 0 < a - a₁)] at hs
    linarith
  have hGa_le₂ : G a ≤ G₂ - G₂' * (a₂ - a) := by
    have hs := concave_derivWithin_Iio_le_secant hconc ha h₂ ha₂ hG₂
    change G₂' ≤ (G₂ - G a) / (a₂ - a) at hs
    rw [le_div_iff₀ (by linarith : 0 < a₂ - a)] at hs
    linarith
  have hGa_le_g : G a ≤ g := le_min hGa_le₁ hGa_le₂
  have hG'_ge : (G₂ - G a) / (a₂ - a) ≤ G' :=
    concave_secant_le_derivWithin_Ioi hconc ha h₂ ha₂ hG_a.hasDerivWithinAt
  have hG'_le : G' ≤ (G a - G₁) / (a - a₁) :=
    concave_derivWithin_Iio_le_secant hconc h₁ ha h₁a hG_a.hasDerivWithinAt
  refine ⟨?_, ?_, ?_⟩
  · rw [← hGa_eq]
    have hstep : G a + a * ((G₂ - G a) / (a₂ - a)) ≤ G a + a * G' := by
      have := mul_le_mul_of_nonneg_left hG'_ge ha.le
      linarith
    refine le_trans ?_ hstep
    have ha₂a : 0 < a₂ - a := by linarith
    have ha₂a_ne : a₂ - a ≠ 0 := ha₂a.ne'
    have ha₂a₁ : 0 < a₂ - a₁ := by linarith
    have ha₂a₁_ne : a₂ - a₁ ≠ 0 := ha₂a₁.ne'
    by_cases hsign : 0 ≤ a₂ - 2 * a
    · refine le_trans (min_le_left _ _) ?_
      have hℓ₀ : g₀ + a * σ = g₀ + a * ((G₂ - g₀) / (a₂ - a)) := by
        dsimp only [g₀, σ]
        field_simp <;> ring
      have hdiff : (G a + a * ((G₂ - G a) / (a₂ - a))) - (g₀ + a * ((G₂ - g₀) / (a₂ - a))) =
          (G a - g₀) * (a₂ - 2 * a) / (a₂ - a) := by
        field_simp <;> ring
      have hnn : 0 ≤ (G a - g₀) * (a₂ - 2 * a) / (a₂ - a) :=
        div_nonneg (mul_nonneg (by linarith) hsign) ha₂a.le
      linarith
    · push_neg at hsign
      refine le_trans (min_le_right _ _) ?_
      have hdiff : (G a + a * ((G₂ - G a) / (a₂ - a))) - (g + a * ((G₂ - g) / (a₂ - a))) =
          (g - G a) * (2 * a - a₂) / (a₂ - a) := by
        field_simp <;> ring
      have hnn : 0 ≤ (g - G a) * (2 * a - a₂) / (a₂ - a) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) ha₂a.le
      linarith
  · rw [← hGa_eq]
    have hstep₁ : G a + a * G' ≤ G a + a * ((G a - G₁) / (a - a₁)) := by
      have := mul_le_mul_of_nonneg_left hG'_le ha.le
      linarith
    have hdiv : (G a - G₁) / (a - a₁) ≤ (g - G₁) / (a - a₁) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hstep₂ : a * ((G a - G₁) / (a - a₁)) ≤ a * ((g - G₁) / (a - a₁)) :=
      mul_le_mul_of_nonneg_left hdiv ha.le
    linarith
  · intro hconv
    refine ⟨fun h₁d ↦ ?_, fun h₂d ↦ ?_⟩
    · exact pressure_le_of_convex hconv (rpow_neg_three_pos ha) (rpow_neg_three_lt h₁ h₁a) h h₁d
    · exact pressure_le_of_convex hconv (rpow_neg_three_pos h₂) (rpow_neg_three_lt ha ha₂) h₂d h

end StiffnessLimit
