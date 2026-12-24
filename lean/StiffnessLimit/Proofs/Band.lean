/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Concave
public import StiffnessLimit.Proofs.Stiff

/-! # Corollary 2.4 -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma rpow_neg_three_one_third {b : ℝ} (hb : 0 < b) :
    (b ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = b⁻¹ := by
  rw [← Real.rpow_mul hb.le, show (-3 : ℝ) * (1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma inv_rpow_one_third_rpow_neg_three {V : ℝ} (hV : 0 < V) :
    ((V ^ (1 / 3 : ℝ))⁻¹) ^ (-3 : ℝ) = V := by
  rw [← Real.rpow_neg hV.le, ← Real.rpow_mul hV.le,
    show -(1 / 3 : ℝ) * (-3 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma ratio_eq_rpow_one_third {V V₁ : ℝ} (hV : 0 < V) (hV₁ : 0 < V₁) :
    (V ^ (1 / 3 : ℝ))⁻¹ / (V₁ ^ (1 / 3 : ℝ))⁻¹ = (V₁ / V) ^ (1 / 3 : ℝ) := by
  rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv, ← Real.div_rpow hV₁.le hV.le]

private lemma mul_rpow_one_third_sq {y : ℝ} (hy : 0 < y) :
    y * (y ^ (1 / 3 : ℝ)) ^ 2 = y ^ (5 / 3 : ℝ) := by
  calc
    y * (y ^ (1 / 3 : ℝ)) ^ 2 = y ^ (1 : ℝ) * (y ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ)) := by
      rw [Real.rpow_one, sq]
    _ = y ^ (1 : ℝ) * y ^ ((1 / 3 : ℝ) + (1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hy]
    _ = y ^ ((1 : ℝ) + ((1 / 3 : ℝ) + (1 / 3 : ℝ))) := by
      rw [← Real.rpow_add hy]
    _ = y ^ (5 / 3 : ℝ) := by
      congr 1; norm_num

private lemma mul_rpow_one_third {y : ℝ} (hy : 0 < y) :
    y * y ^ (1 / 3 : ℝ) = y ^ (4 / 3 : ℝ) := by
  calc
    y * y ^ (1 / 3 : ℝ) = y ^ (1 : ℝ) * y ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
    _ = y ^ ((1 : ℝ) + (1 / 3 : ℝ)) := by rw [← Real.rpow_add hy]
    _ = y ^ (4 / 3 : ℝ) := by congr 1; norm_num

private lemma hasDerivAt_div_rpow (E : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (hE : DifferentiableAt ℝ E (a ^ (-3 : ℝ))) :
    HasDerivAt (fun x : ℝ ↦ E (x ^ (-3 : ℝ)) / x)
      ((3 * pressure E (a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) - E (a ^ (-3 : ℝ))) / a ^ 2) a := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-3 : ℝ)) ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) a :=
    Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl ha.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ E (x ^ (-3 : ℝ)))
      (deriv E (a ^ (-3 : ℝ)) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1))) a :=
    HasDerivAt.comp a hE.hasDerivAt h1
  have h3 : HasDerivAt (fun x : ℝ ↦ E (x ^ (-3 : ℝ)) / x)
      ((deriv E (a ^ (-3 : ℝ)) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) * a -
        E (a ^ (-3 : ℝ)) * 1) / a ^ 2) a :=
    h2.div (hasDerivAt_id a) ha.ne'
  have hsub : a ^ ((-3 : ℝ) - 1) = a ^ (-3 : ℝ) / a := by
    rw [Real.rpow_sub ha, Real.rpow_one]
  have hEq : (deriv E (a ^ (-3 : ℝ)) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) * a -
      E (a ^ (-3 : ℝ)) * 1) / a ^ 2 =
      (3 * pressure E (a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) - E (a ^ (-3 : ℝ))) / a ^ 2 := by
    rw [hsub, pressure]
    congr 1
    have hmul : a ^ (-3 : ℝ) / a * a = a ^ (-3 : ℝ) := div_mul_cancel₀ _ ha.ne'
    calc
      deriv E (a ^ (-3 : ℝ)) * (-3 * (a ^ (-3 : ℝ) / a)) * a - E (a ^ (-3 : ℝ)) * 1
        = -3 * deriv E (a ^ (-3 : ℝ)) * (a ^ (-3 : ℝ) / a * a) - E (a ^ (-3 : ℝ)) := by ring
      _ = 3 * -deriv E (a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) - E (a ^ (-3 : ℝ)) := by rw [hmul]; ring
  rwa [hEq] at h3

private lemma convexOn_hasDerivAt_le_secant {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {x y dx : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) (hdx : HasDerivAt f dx x) :
    dx * (y - x) ≤ f y - f x := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t * (y - x)) - (f x + t * (f y - f x))
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t * (y - x)) (1 * (y - x)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
  have hdx0 : HasDerivAt f dx (x + 0 * (y - x)) := by
    rw [zero_mul, add_zero]
    exact hdx
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t * (y - x))) (dx * (1 * (y - x))) 0 :=
    HasDerivAt.comp (0 : ℝ) hdx0 hlin
  have haff : HasDerivAt (fun t : ℝ ↦ f x + t * (f y - f x)) (1 * (f y - f x)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (f y - f x)).const_add (f x)
  have hφ : HasDerivAt φ (dx * (y - x) - (f y - f x)) 0 := by
    have h := hcomp.sub haff
    have hd : dx * (1 * (y - x)) - 1 * (f y - f x) = dx * (y - x) - (f y - f x) := by ring
    rwa [hd] at h
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (0 + t) - φ 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (dx * (y - x) - (f y - f x))) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hφ).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht0 ht1
    have hmem : 0 < t := ht0
    have hlt : t < 1 := ht1
    have hconv := hf.2 hx hy (show (0 : ℝ) ≤ 1 - t by linarith) hmem.le (by ring)
    simp only [smul_eq_mul] at hconv ⊢
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφt : φ t ≤ 0 := by
      have harg : x + t * (y - x) = (1 - t) * x + t * y := by ring
      have hlin_rhs : f x + t * (f y - f x) = (1 - t) * f x + t * f y := by ring
      dsimp only [φ]
      rw [harg, hlin_rhs]
      exact sub_nonpos.mpr hconv
    rw [zero_add, hφ0, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hmem.le) hφt
  have hle : dx * (y - x) - (f y - f x) ≤ 0 := le_of_tendsto htend hev
  linarith

private lemma convexOn_secant_le_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {x y dy : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) (hdy : HasDerivAt f dy y) :
    f y - f x ≤ dy * (y - x) := by
  let ψ : ℝ → ℝ := fun t ↦ f (y - t * (y - x)) - (f y - t * (f y - f x))
  have hlin : HasDerivAt (fun t : ℝ ↦ y - t * (y - x)) (-(1 * (y - x))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_sub y
  have hdy0 : HasDerivAt f dy (y - 0 * (y - x)) := by
    rw [zero_mul, sub_zero]
    exact hdy
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (y - t * (y - x))) (dy * -(1 * (y - x))) 0 :=
    HasDerivAt.comp (0 : ℝ) hdy0 hlin
  have haff : HasDerivAt (fun t : ℝ ↦ f y - t * (f y - f x)) (-(1 * (f y - f x))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (f y - f x)).const_sub (f y)
  have hψ : HasDerivAt ψ (-(dy * (y - x)) + (f y - f x)) 0 := by
    have h := hcomp.sub haff
    have hd : dy * -(1 * (y - x)) - -(1 * (f y - f x)) = -(dy * (y - x)) + (f y - f x) := by ring
    rwa [hd] at h
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (ψ (0 + t) - ψ 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(dy * (y - x)) + (f y - f x))) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hψ).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (ψ (0 + t) - ψ 0) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht0 ht1
    have hmem : 0 < t := ht0
    have hlt : t < 1 := ht1
    have hconv := hf.2 hx hy hmem.le (show (0 : ℝ) ≤ 1 - t by linarith) (by ring)
    simp only [smul_eq_mul] at hconv ⊢
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψt : ψ t ≤ 0 := by
      have harg : y - t * (y - x) = t * x + (1 - t) * y := by ring
      have hlin_rhs : f y - t * (f y - f x) = t * f x + (1 - t) * f y := by ring
      dsimp only [ψ]
      rw [harg, hlin_rhs]
      exact sub_nonpos.mpr hconv
    rw [zero_add, hψ0, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hmem.le) hψt
  have hle : -(dy * (y - x)) + (f y - f x) ≤ 0 := le_of_tendsto htend hev
  linarith

private lemma convexOn_hasDerivAt_le {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {x y dx dy : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y)
    (hdx : HasDerivAt f dx x) (hdy : HasDerivAt f dy y) : dx ≤ dy := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact (hdx.unique hdy).le
  · have h1 := convexOn_hasDerivAt_le_secant hf hx hy hlt hdx
    have h2 := convexOn_secant_le_hasDerivAt hf hx hy hlt hdy
    exact le_of_mul_le_mul_right (h1.trans h2) (sub_pos.mpr hlt)

private lemma concaveOn_neg {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f) :
    ConvexOn ℝ s (fun x ↦ -f x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have h := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul, mul_neg] at h ⊢
    linarith⟩

private lemma concaveOn_hasDerivAt_ge {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {x y dx dy : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y)
    (hdx : HasDerivAt f dx x) (hdy : HasDerivAt f dy y) : dy ≤ dx := by
  have h := convexOn_hasDerivAt_le (concaveOn_neg hf) hx hy hxy hdx.neg hdy.neg
  linarith

private lemma concaveOn_le_tangent {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {x y dx : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) (hdx : HasDerivAt f dx x) :
    f y ≤ f x + dx * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have h := convexOn_hasDerivAt_le_secant (concaveOn_neg hf) hx hy hlt hdx.neg
    rw [neg_mul] at h
    linarith

private lemma monotoneOn_sub_mul_hasDerivAt_ge {g : ℝ → ℝ} {a dg κ : ℝ}
    (hf : MonotoneOn (fun b : ℝ ↦ g b - κ * b) (Ioi 0)) (ha : 0 < a) (hd : HasDerivAt g dg a) :
    κ ≤ dg := by
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (a + t) - g a)) (𝓝[>] (0 : ℝ)) (𝓝 dg) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), κ ≤ t⁻¹ • (g (a + t) - g a) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hle : g a - κ * a ≤ g (a + t) - κ * (a + t) :=
      hf ha (show (0 : ℝ) < a + t by linarith) (by linarith)
    rw [mul_add] at hle
    have hdiff : κ * t ≤ g (a + t) - g a := by linarith
    simp only [smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht0.le)
    have hcancel : t⁻¹ * (κ * t) = κ := by
      calc
        t⁻¹ * (κ * t) = κ * (t⁻¹ * t) := by ring
        _ = κ * 1 := by rw [inv_mul_cancel₀ ht0.ne']
        _ = κ := by ring
    rwa [hcancel] at hmul
  exact ge_of_tendsto htend hev

private lemma band_upper_alg (P₁ u₁ V V₁ r : ℝ) :
    (r ^ 2 * (3 * P₁ * V₁ - u₁ * V₁) + r * (u₁ * V₁) +
      r * (r - 1) * (3 * P₁ * V₁ - u₁ * V₁)) / (3 * V) =
    (2 * P₁ - 2 / 3 * u₁) * (V₁ / V * r ^ 2) + (2 / 3 * u₁ - P₁) * (V₁ / V * r) := by
  rw [div_mul_eq_div_div]
  ring

private lemma energies_nr_nonempty_dilation (sys : Matter N) (Ω : Set E3) (S L : ℝ)
    (hL : 0 < L) (hne : (energies .nonrelativistic sys Ω S).Nonempty) :
    (energies .nonrelativistic sys (L • Ω) S).Nonempty := by
  rcases hne with ⟨e, ϱ, K, U, hϱ, hS, hKU, rfl⟩
  rcases state_curve .nonrelativistic sys Ω ϱ hϱ K U hKU with ⟨Kf, -, hdil, -, -, -, -⟩
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL
  obtain ⟨hstate, hE⟩ := hdil L⁻¹ hLi
  rw [inv_inv] at hstate hE
  refine ⟨Kf L⁻¹ + L⁻¹ * U, strainState (L • 1) ϱ, Kf L⁻¹, L⁻¹ * U, hstate, ?_, hE, rfl⟩
  rw [entropy_strain]
  exact hS

private lemma energies_bddBelow (κ : Kinetic) (sys : Matter N) (Ω : Set E3)
    (hb : IsBoundedBelow κ sys Ω) (S L : ℝ) (hL : 0 < L) :
    BddBelow (energies κ sys (L • Ω) S) := by
  refine (hb L hL).mono ?_
  rintro e ⟨ϱ, K, U, hϱ, -, hKU, rfl⟩
  refine ⟨ϱ, K, U, hϱ, ?_, hKU, rfl⟩
  rw [ENNReal.ofReal_zero]
  exact zero_le

private lemma idealEnergy_set_bddBelow (sys : Matter N) (Ω : Set E3) (S V : ℝ) :
    BddBelow {K | ∃ ϱ U, IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ ∧
      HasEnergies .nonrelativistic sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U} := by
  refine ⟨0, ?_⟩
  rintro K ⟨ϱ, U, hϱ, -, hKU⟩
  have ⟨_, _, _, _, _, _, hnr⟩ :=
    state_curve .nonrelativistic sys (V ^ (1 / 3 : ℝ) • Ω) ϱ hϱ K U hKU
  exact (hnr rfl).1

private lemma monotoneOn_energy_sub_ideal (sys : Matter N) (Ω : Set E3)
    (hb : IsBoundedBelow .nonrelativistic sys Ω) (S V₁ : ℝ) (hV₁ : 0 < V₁)
    (hne : (energies .nonrelativistic sys Ω S).Nonempty) :
    MonotoneOn (fun b : ℝ ↦ energy .nonrelativistic sys Ω S (b ^ (-3 : ℝ)) / b -
      (idealEnergy sys Ω S V₁ / ((V₁ ^ (1 / 3 : ℝ))⁻¹) ^ 2) * b) (Ioi 0) := by
  set a₁ : ℝ := (V₁ ^ (1 / 3 : ℝ))⁻¹
  set κ₁ : ℝ := idealEnergy sys Ω S V₁ / a₁ ^ 2
  have hV₁13 : 0 < V₁ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hV₁ _
  have ha₁ : 0 < a₁ := inv_pos.mpr hV₁13
  have ha₁_inv : a₁⁻¹ = V₁ ^ (1 / 3 : ℝ) := inv_inv _
  intro b' hb' b hb_pos hbb
  have hb'0 : 0 < b' := hb'
  have hb0 : 0 < b := hb_pos
  have hpow_b : (b ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = b⁻¹ := rpow_neg_three_one_third hb0
  have hpow_b' : (b' ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = b'⁻¹ := rpow_neg_three_one_third hb'0
  suffices hmain : b * (energy .nonrelativistic sys Ω S (b' ^ (-3 : ℝ)) / b' + κ₁ * (b - b')) ≤
      energy .nonrelativistic sys Ω S (b ^ (-3 : ℝ)) by
    have hdiv := div_le_div_of_nonneg_right hmain hb0.le
    have hcancel : b * (energy .nonrelativistic sys Ω S (b' ^ (-3 : ℝ)) / b' + κ₁ * (b - b')) / b =
        energy .nonrelativistic sys Ω S (b' ^ (-3 : ℝ)) / b' + κ₁ * (b - b') := by
      rw [div_eq_iff hb0.ne']; ring
    rw [hcancel, mul_sub] at hdiv
    linarith
  conv_rhs => rw [energy, hpow_b]
  refine le_csInf (energies_nr_nonempty_dilation sys Ω S b⁻¹ (inv_pos.mpr hb0) hne) ?_
  rintro e' ⟨ϱ, K', U', hϱ, hS, hKU, rfl⟩
  have ⟨Kf, _, hdil, _, _, _, hnr⟩ :=
    state_curve .nonrelativistic sys (b⁻¹ • Ω) ϱ hϱ K' U' hKU
  have hKf : ∀ c : ℝ, 0 < c → Kf c = c ^ 2 * K' := (hnr rfl).2
  have hc1 : 0 < b' / b := div_pos hb'0 hb0
  obtain ⟨hstate1, hE1⟩ := hdil (b' / b) hc1
  rw [smul_smul, show (b' / b)⁻¹ * b⁻¹ = b'⁻¹ by
    rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hb0.ne', one_mul]] at hstate1 hE1
  rw [hKf (b' / b) hc1] at hE1
  have hmem1 : (b' / b) ^ 2 * K' + (b' / b) * U' ∈
      energies .nonrelativistic sys ((b' ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) • Ω) S := by
    rw [hpow_b']
    refine ⟨strainState ((b' / b)⁻¹ • 1) ϱ, (b' / b) ^ 2 * K', (b' / b) * U', hstate1, ?_, hE1, rfl⟩
    rw [entropy_strain]
    exact hS
  have hle1 : energy .nonrelativistic sys Ω S (b' ^ (-3 : ℝ)) ≤
      (b' / b) ^ 2 * K' + (b' / b) * U' := by
    rw [energy]
    exact csInf_le (by rw [hpow_b']; exact energies_bddBelow .nonrelativistic sys Ω hb S b'⁻¹ (inv_pos.mpr hb'0)) hmem1
  have hc2 : 0 < a₁ / b := div_pos ha₁ hb0
  obtain ⟨hstate2, hE2⟩ := hdil (a₁ / b) hc2
  rw [smul_smul, show (a₁ / b)⁻¹ * b⁻¹ = V₁ ^ (1 / 3 : ℝ) by
    rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hb0.ne', one_mul, ha₁_inv]] at hstate2 hE2
  rw [hKf (a₁ / b) hc2] at hE2
  have hmem2 : (a₁ / b) ^ 2 * K' ∈
      {K | ∃ ϱ U, IsState sys (V₁ ^ (1 / 3 : ℝ) • Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ ∧
        HasEnergies .nonrelativistic sys (V₁ ^ (1 / 3 : ℝ) • Ω) ϱ K U} := by
    refine ⟨strainState ((a₁ / b)⁻¹ • 1) ϱ, (a₁ / b) * U', hstate2, ?_, hE2⟩
    rw [entropy_strain]
    exact hS
  have hle2 : idealEnergy sys Ω S V₁ ≤ (a₁ / b) ^ 2 * K' :=
    csInf_le (idealEnergy_set_bddBelow sys Ω S V₁) hmem2
  have hK' : b ^ 2 * κ₁ ≤ K' := by
    have hmul := mul_le_mul_of_nonneg_left hle2 (div_nonneg (sq_nonneg b) (sq_nonneg a₁))
    have hL : b ^ 2 / a₁ ^ 2 * idealEnergy sys Ω S V₁ = b ^ 2 * κ₁ := by
      dsimp only [κ₁]; ring
    have hR : b ^ 2 / a₁ ^ 2 * ((a₁ / b) ^ 2 * K') = K' := by
      rw [div_pow]
      have h1 : b ^ 2 / a₁ ^ 2 * (a₁ ^ 2 / b ^ 2) = 1 := by
        rw [div_mul_div_comm, mul_comm (b ^ 2),
          div_self (mul_ne_zero (pow_ne_zero 2 ha₁.ne') (pow_ne_zero 2 hb0.ne'))]
      calc
        b ^ 2 / a₁ ^ 2 * (a₁ ^ 2 / b ^ 2 * K') = (b ^ 2 / a₁ ^ 2 * (a₁ ^ 2 / b ^ 2)) * K' := by ring
        _ = K' := by rw [h1, one_mul]
    rw [hL, hR] at hmul
    exact hmul
  have hcomb : b * (energy .nonrelativistic sys Ω S (b' ^ (-3 : ℝ)) / b') ≤ b' / b * K' + U' := by
    have h1 := mul_le_mul_of_nonneg_left hle1 (div_nonneg hb0.le hb'0.le)
    have hL : b / b' * energy .nonrelativistic sys Ω S (b' ^ (-3 : ℝ)) =
        b * (energy .nonrelativistic sys Ω S (b' ^ (-3 : ℝ)) / b') := by ring
    have hR : b / b' * ((b' / b) ^ 2 * K' + (b' / b) * U') = b' / b * K' + U' := by
      have hbc : b / b' * (b' / b) = 1 := by
        rw [div_mul_div_comm, mul_comm b, div_self (mul_ne_zero hb'0.ne' hb0.ne')]
      calc
        b / b' * ((b' / b) ^ 2 * K' + (b' / b) * U')
          = (b / b' * (b' / b)) * (b' / b * K') + (b / b' * (b' / b)) * U' := by ring
        _ = b' / b * K' + U' := by rw [hbc, one_mul, one_mul]
    rw [hL, hR] at h1
    exact h1
  have hstep2 : b * (κ₁ * (b - b')) ≤ K' - b' / b * K' := by
    have hmul := mul_le_mul_of_nonneg_left hK' (div_nonneg (sub_nonneg.mpr hbb) hb0.le)
    have hL : (b - b') / b * (b ^ 2 * κ₁) = b * (κ₁ * (b - b')) := by
      have hsq : b ^ 2 / b = b := by rw [div_eq_iff hb0.ne']; ring
      calc
        (b - b') / b * (b ^ 2 * κ₁) = (b - b') * (b ^ 2 / b) * κ₁ := by ring
        _ = b * (κ₁ * (b - b')) := by rw [hsq]; ring
    have hR : (b - b') / b * K' = K' - b' / b * K' := by
      rw [sub_div, div_self hb0.ne']; ring
    rw [hL, hR] at hmul
    exact hmul
  rw [mul_add]
  linarith

theorem prove_cor_band_upper (E : ℝ → ℝ) (hE : ObeysLaw E) (V V₁ : ℝ) (hV : 0 < V) (hVV : V ≤ V₁) (h₁ : DifferentiableAt ℝ E V₁)
    (h : DifferentiableAt ℝ E V) :
    pressure E V ≤ (2 * pressure E V₁ - 2 / 3 * (E V₁ / V₁)) * (V₁ / V) ^ (5 / 3 : ℝ) +
        (2 / 3 * (E V₁ / V₁) - pressure E V₁) * (V₁ / V) ^ (4 / 3 : ℝ) ∧
      (ConvexOn ℝ (Ioi 0) E → pressure E V₁ ≤ pressure E V) := by
  have hV₁ : 0 < V₁ := lt_of_lt_of_le hV hVV
  constructor
  · let a : ℝ := (V ^ (1 / 3 : ℝ))⁻¹
    let a₁ : ℝ := (V₁ ^ (1 / 3 : ℝ))⁻¹
    have hV13 : 0 < V ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hV _
    have hV₁13 : 0 < V₁ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hV₁ _
    have ha : 0 < a := inv_pos.mpr hV13
    have ha₁ : 0 < a₁ := inv_pos.mpr hV₁13
    have haV : a ^ (-3 : ℝ) = V := inv_rpow_one_third_rpow_neg_three hV
    have ha₁V₁ : a₁ ^ (-3 : ℝ) = V₁ := inv_rpow_one_third_rpow_neg_three hV₁
    have hle13 : V ^ (1 / 3 : ℝ) ≤ V₁ ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hV.le hVV (by norm_num)
    have ha_le : a₁ ≤ a := by
      have h1 : a * V ^ (1 / 3 : ℝ) = 1 := inv_mul_cancel₀ hV13.ne'
      have h2 : a₁ * V₁ ^ (1 / 3 : ℝ) = 1 := inv_mul_cancel₀ hV₁13.ne'
      have h3 : a₁ * V ^ (1 / 3 : ℝ) ≤ a₁ * V₁ ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hle13 ha₁.le
      exact le_of_mul_le_mul_right (by linarith : a₁ * V ^ (1 / 3 : ℝ) ≤ a * V ^ (1 / 3 : ℝ)) hV13
    have hGa : HasDerivAt (fun x : ℝ ↦ E (x ^ (-3 : ℝ)) / x)
        ((3 * pressure E V * V - E V) / a ^ 2) a := by
      have h' := hasDerivAt_div_rpow E ha (by rwa [haV])
      rwa [haV] at h'
    have hGa₁ : HasDerivAt (fun x : ℝ ↦ E (x ^ (-3 : ℝ)) / x)
        ((3 * pressure E V₁ * V₁ - E V₁) / a₁ ^ 2) a₁ := by
      have h' := hasDerivAt_div_rpow E ha₁ (by rwa [ha₁V₁])
      rwa [ha₁V₁] at h'
    have hderiv_le : (3 * pressure E V * V - E V) / a ^ 2 ≤
        (3 * pressure E V₁ * V₁ - E V₁) / a₁ ^ 2 :=
      concaveOn_hasDerivAt_ge hE.1 ha₁ ha ha_le hGa₁ hGa
    have hval_le : E V / a ≤
        E V₁ / a₁ + (3 * pressure E V₁ * V₁ - E V₁) / a₁ ^ 2 * (a - a₁) := by
      have h' := concaveOn_le_tangent hE.1 ha₁ ha ha_le hGa₁
      simpa only [haV, ha₁V₁] using h'
    have h3PV : 3 * pressure E V * V ≤
        (a / a₁) ^ 2 * (3 * pressure E V₁ * V₁ - E V₁) +
          (a / a₁) * E V₁ +
          (a / a₁) * (a / a₁ - 1) * (3 * pressure E V₁ * V₁ - E V₁) := by
      have h1 := mul_le_mul_of_nonneg_left hderiv_le (sq_nonneg a)
      have h2 := mul_le_mul_of_nonneg_left hval_le ha.le
      have hA : a ^ 2 * ((3 * pressure E V * V - E V) / a ^ 2) = 3 * pressure E V * V - E V := by
        rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
      have hB : a * (E V / a) = E V := by
        rw [mul_comm, div_mul_cancel₀ _ ha.ne']
      have hC : a ^ 2 * ((3 * pressure E V₁ * V₁ - E V₁) / a₁ ^ 2) =
          (a / a₁) ^ 2 * (3 * pressure E V₁ * V₁ - E V₁) := by
        rw [div_pow]; ring
      have hD : a * (E V₁ / a₁ + (3 * pressure E V₁ * V₁ - E V₁) / a₁ ^ 2 * (a - a₁)) =
          (a / a₁) * E V₁ + (a / a₁) * (a / a₁ - 1) * (3 * pressure E V₁ * V₁ - E V₁) := by
        have hsub : a / a₁ - 1 = (a - a₁) / a₁ := by
          rw [sub_div, div_self ha₁.ne']
        rw [hsub, div_mul_div_comm, ← sq]
        ring
      rw [hA, hC] at h1
      rw [hB, hD] at h2
      linarith
    have hy : 0 < V₁ / V := div_pos hV₁ hV
    have hr : a / a₁ = (V₁ / V) ^ (1 / 3 : ℝ) := ratio_eq_rpow_one_third hV hV₁
    have h53 : (V₁ / V) * (a / a₁) ^ 2 = (V₁ / V) ^ (5 / 3 : ℝ) := by
      rw [hr]; exact mul_rpow_one_third_sq hy
    have h43 : (V₁ / V) * (a / a₁) = (V₁ / V) ^ (4 / 3 : ℝ) := by
      rw [hr]; exact mul_rpow_one_third hy
    have hRHS : ((a / a₁) ^ 2 * (3 * pressure E V₁ * V₁ - E V₁) +
        (a / a₁) * E V₁ +
        (a / a₁) * (a / a₁ - 1) * (3 * pressure E V₁ * V₁ - E V₁)) / (3 * V) =
        (2 * pressure E V₁ - 2 / 3 * (E V₁ / V₁)) * (V₁ / V) ^ (5 / 3 : ℝ) +
          (2 / 3 * (E V₁ / V₁) - pressure E V₁) * (V₁ / V) ^ (4 / 3 : ℝ) := by
      rw [← h53, ← h43]
      have hE1 : E V₁ = (E V₁ / V₁) * V₁ := (div_mul_cancel₀ _ hV₁.ne').symm
      conv_lhs => rw [hE1]
      exact band_upper_alg (pressure E V₁) (E V₁ / V₁) V V₁ (a / a₁)
    have hdiv := div_le_div_of_nonneg_right h3PV (show (0 : ℝ) ≤ 3 * V by linarith)
    have hLHS : 3 * pressure E V * V / (3 * V) = pressure E V := by
      rw [div_eq_iff (by linarith : 3 * V ≠ 0)]; ring
    rw [hLHS, hRHS] at hdiv
    exact hdiv
  · intro hconv
    have hle : deriv E V ≤ deriv E V₁ :=
      convexOn_hasDerivAt_le hconv hV hV₁ hVV h.hasDerivAt h₁.hasDerivAt
    simp only [pressure]
    linarith

theorem prove_cor_band_lower (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hb : IsBoundedBelow .nonrelativistic sys Ω) (S V V₁ k₁ : ℝ) (hV : 0 < V) (hVV : V ≤ V₁)
    (hne : (energies .nonrelativistic sys Ω S).Nonempty) (hk : k₁ ≤ idealEnergy sys Ω S V₁ / V₁)
    (h : DifferentiableAt ℝ (energy .nonrelativistic sys Ω S) V) :
    2 / 3 * k₁ * (V₁ / V) ^ (5 / 3 : ℝ) + 1 / 3 * (energy .nonrelativistic sys Ω S V₁ / V₁ - k₁) * (V₁ / V) ^ (4 / 3 : ℝ) ≤
      pressure (energy .nonrelativistic sys Ω S) V := by
  let E := energy .nonrelativistic sys Ω S
  have hV₁ : 0 < V₁ := lt_of_lt_of_le hV hVV
  let a : ℝ := (V ^ (1 / 3 : ℝ))⁻¹
  let a₁ : ℝ := (V₁ ^ (1 / 3 : ℝ))⁻¹
  let k : ℝ := idealEnergy sys Ω S V₁ / V₁
  let κ₁ : ℝ := idealEnergy sys Ω S V₁ / a₁ ^ 2
  have hV13 : 0 < V ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hV _
  have hV₁13 : 0 < V₁ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hV₁ _
  have ha : 0 < a := inv_pos.mpr hV13
  have ha₁ : 0 < a₁ := inv_pos.mpr hV₁13
  have haV : a ^ (-3 : ℝ) = V := inv_rpow_one_third_rpow_neg_three hV
  have ha₁V₁ : a₁ ^ (-3 : ℝ) = V₁ := inv_rpow_one_third_rpow_neg_three hV₁
  have hle13 : V ^ (1 / 3 : ℝ) ≤ V₁ ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hV.le hVV (by norm_num)
  have ha_le : a₁ ≤ a := by
    have h1 : a * V ^ (1 / 3 : ℝ) = 1 := inv_mul_cancel₀ hV13.ne'
    have h2 : a₁ * V₁ ^ (1 / 3 : ℝ) = 1 := inv_mul_cancel₀ hV₁13.ne'
    have h3 : a₁ * V ^ (1 / 3 : ℝ) ≤ a₁ * V₁ ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hle13 ha₁.le
    exact le_of_mul_le_mul_right (by linarith : a₁ * V ^ (1 / 3 : ℝ) ≤ a * V ^ (1 / 3 : ℝ)) hV13
  have hmono : MonotoneOn (fun b : ℝ ↦ E (b ^ (-3 : ℝ)) / b - κ₁ * b) (Ioi 0) :=
    monotoneOn_energy_sub_ideal sys Ω hb S V₁ hV₁ hne
  have hval_ge : E V₁ / a₁ + κ₁ * (a - a₁) ≤ E V / a := by
    have hm := hmono ha₁ ha ha_le
    simp only [haV, ha₁V₁] at hm
    rw [mul_sub]
    linarith
  have hGa : HasDerivAt (fun b : ℝ ↦ E (b ^ (-3 : ℝ)) / b)
      ((3 * pressure E V * V - E V) / a ^ 2) a := by
    have h' := hasDerivAt_div_rpow E ha (by rwa [haV])
    rwa [haV] at h'
  have hderiv_ge : κ₁ ≤ (3 * pressure E V * V - E V) / a ^ 2 :=
    monotoneOn_sub_mul_hasDerivAt_ge hmono ha hGa
  have h3PV : 2 * ((a / a₁) ^ 2 * (k * V₁)) + (a / a₁) * ((E V₁ / V₁ - k) * V₁) ≤
      3 * pressure E V * V := by
    have h1 := mul_le_mul_of_nonneg_left hderiv_ge (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hval_ge ha.le
    have hA : a ^ 2 * ((3 * pressure E V * V - E V) / a ^ 2) = 3 * pressure E V * V - E V := by
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    have hB : a * (E V / a) = E V := by
      rw [mul_comm, div_mul_cancel₀ _ ha.ne']
    have hkV : k * V₁ = idealEnergy sys Ω S V₁ := div_mul_cancel₀ _ hV₁.ne'
    have hEV1 : E V₁ / V₁ * V₁ = E V₁ := div_mul_cancel₀ _ hV₁.ne'
    have hC : a ^ 2 * κ₁ = (a / a₁) ^ 2 * (k * V₁) := by
      dsimp only [κ₁]
      rw [hkV, div_pow]
      ring
    have hD : a * (E V₁ / a₁ + κ₁ * (a - a₁)) =
        (a / a₁) ^ 2 * (k * V₁) + (a / a₁) * ((E V₁ / V₁ - k) * V₁) := by
      dsimp only [κ₁]
      rw [hkV, sub_mul, hEV1, hkV, div_pow]
      have hsub : a * (idealEnergy sys Ω S V₁ / a₁ ^ 2 * (a - a₁)) =
          a ^ 2 / a₁ ^ 2 * idealEnergy sys Ω S V₁ - a / a₁ * idealEnergy sys Ω S V₁ := by
        have h1 : a₁ / a₁ ^ 2 = 1 / a₁ := by
          rw [sq, div_mul_eq_div_div, div_self ha₁.ne']
        calc
          a * (idealEnergy sys Ω S V₁ / a₁ ^ 2 * (a - a₁))
            = a ^ 2 / a₁ ^ 2 * idealEnergy sys Ω S V₁ - a * (a₁ / a₁ ^ 2) * idealEnergy sys Ω S V₁ := by ring
          _ = a ^ 2 / a₁ ^ 2 * idealEnergy sys Ω S V₁ - a / a₁ * idealEnergy sys Ω S V₁ := by
            rw [h1]; ring
      rw [mul_add, hsub]
      ring
    rw [hA, hC] at h1
    rw [hB, hD] at h2
    linarith
  have hy : 0 < V₁ / V := div_pos hV₁ hV
  have hr : a / a₁ = (V₁ / V) ^ (1 / 3 : ℝ) := ratio_eq_rpow_one_third hV hV₁
  have h53 : (V₁ / V) * (a / a₁) ^ 2 = (V₁ / V) ^ (5 / 3 : ℝ) := by
    rw [hr]; exact mul_rpow_one_third_sq hy
  have h43 : (V₁ / V) * (a / a₁) = (V₁ / V) ^ (4 / 3 : ℝ) := by
    rw [hr]; exact mul_rpow_one_third hy
  have hP_k : 2 / 3 * k * (V₁ / V) ^ (5 / 3 : ℝ) +
      1 / 3 * (E V₁ / V₁ - k) * (V₁ / V) ^ (4 / 3 : ℝ) ≤ pressure E V := by
    have hdiv := div_le_div_of_nonneg_right h3PV (show (0 : ℝ) ≤ 3 * V by linarith)
    have hRHS : 3 * pressure E V * V / (3 * V) = pressure E V := by
      rw [div_eq_iff (by linarith : 3 * V ≠ 0)]; ring
    have hLHS : (2 * ((a / a₁) ^ 2 * (k * V₁)) + (a / a₁) * ((E V₁ / V₁ - k) * V₁)) / (3 * V) =
        2 / 3 * k * (V₁ / V) ^ (5 / 3 : ℝ) +
          1 / 3 * (E V₁ / V₁ - k) * (V₁ / V) ^ (4 / 3 : ℝ) := by
      rw [← h53, ← h43, div_mul_eq_div_div]
      ring
    rw [hLHS, hRHS] at hdiv
    exact hdiv
  have hy1 : 1 ≤ V₁ / V := (one_le_div hV).mpr hVV
  have hpow_le : (V₁ / V) ^ (4 / 3 : ℝ) ≤ (V₁ / V) ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hpow_nn : 0 ≤ (V₁ / V) ^ (4 / 3 : ℝ) := Real.rpow_nonneg hy.le _
  have hcoeff_nn : 0 ≤ 2 / 3 * (V₁ / V) ^ (5 / 3 : ℝ) - 1 / 3 * (V₁ / V) ^ (4 / 3 : ℝ) := by
    linarith
  have hk_diff : 0 ≤ k - k₁ := sub_nonneg.mpr hk
  have hstep : 2 / 3 * k₁ * (V₁ / V) ^ (5 / 3 : ℝ) +
      1 / 3 * (E V₁ / V₁ - k₁) * (V₁ / V) ^ (4 / 3 : ℝ) ≤
      2 / 3 * k * (V₁ / V) ^ (5 / 3 : ℝ) +
      1 / 3 * (E V₁ / V₁ - k) * (V₁ / V) ^ (4 / 3 : ℝ) := by
    have hdiff : (2 / 3 * k * (V₁ / V) ^ (5 / 3 : ℝ) +
        1 / 3 * (E V₁ / V₁ - k) * (V₁ / V) ^ (4 / 3 : ℝ)) -
        (2 / 3 * k₁ * (V₁ / V) ^ (5 / 3 : ℝ) +
        1 / 3 * (E V₁ / V₁ - k₁) * (V₁ / V) ^ (4 / 3 : ℝ)) =
        (k - k₁) * (2 / 3 * (V₁ / V) ^ (5 / 3 : ℝ) - 1 / 3 * (V₁ / V) ^ (4 / 3 : ℝ)) := by
      ring
    have hprod : 0 ≤ (k - k₁) * (2 / 3 * (V₁ / V) ^ (5 / 3 : ℝ) - 1 / 3 * (V₁ / V) ^ (4 / 3 : ℝ)) :=
      mul_nonneg hk_diff hcoeff_nn
    linarith
  exact le_trans hstep hP_k

end StiffnessLimit
