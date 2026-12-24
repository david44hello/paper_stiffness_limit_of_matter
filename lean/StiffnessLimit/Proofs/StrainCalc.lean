/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainBasic
public import StiffnessLimit.Proofs.Tensor

/-! # Second derivatives with respect to strains -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### Private lemmas -/

private lemma sc_inverse_one : (1 : E3 →L[ℝ] E3).inverse = 1 :=
  ContinuousLinearMap.inverse_id

private lemma sc_one_apply (α β : Fin 3) :
    (1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) β = if β = α then 1 else 0 := by
  change (EuclideanSpace.single α (1 : ℝ) : E3) β = _
  simp

private lemma sc_one_add_zero_smul (Y : E3 →L[ℝ] E3) : (1 : E3 →L[ℝ] E3) + (0 : ℝ) • Y = 1 := by
  have h : (0 : ℝ) • Y = 0 := zero_smul ℝ Y
  rw [h, add_zero]

private lemma sc_tendsto_one (Y : E3 →L[ℝ] E3) :
    Tendsto (fun ε : ℝ ↦ (1 : E3 →L[ℝ] E3) + ε • Y) (𝓝 0) (𝓝 1) := by
  have h : Continuous fun ε : ℝ ↦ (1 : E3 →L[ℝ] E3) + ε • Y := by fun_prop
  have h1 := h.tendsto 0
  rwa [sc_one_add_zero_smul] at h1

/-- `x = ∑ x_c e_c`. -/
private lemma sc_decomp (x : E3) : x = ∑ c, x c • (EuclideanSpace.single c (1 : ℝ) : E3) := by
  ext i
  simp [Pi.single_apply]

private lemma sc_apply_apply (Y : E3 →L[ℝ] E3) (x : E3) (β : Fin 3) :
    Y x β = ∑ c, Y (EuclideanSpace.single c (1 : ℝ)) β * x c := by
  conv_lhs => rw [sc_decomp x]
  simp [map_sum, mul_comm]

/-- The symmetric second difference tends to the second derivative. -/
private lemma sc_second_difference (f f' : ℝ → ℝ) (L : ℝ) (h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt f (f' ε) ε)
    (h2 : HasDerivAt f' L 0) :
    Tendsto (fun ε : ℝ ↦ (f ε + f (-ε) - 2 * f 0) / ε ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have h1' : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt f (f' (-ε)) (-ε) := hneg.eventually h1
  have hcont : ContinuousAt f 0 := h1.self_of_nhds.continuousAt
  have hd : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), HasDerivAt (fun ε : ℝ ↦ f ε + f (-ε) - 2 * f 0) (f' ε - f' (-ε)) ε := by
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h1'.filter_mono nhdsWithin_le_nhds] with ε ha hb
    have hc : HasDerivAt (fun ε : ℝ ↦ f (-ε)) (f' (-ε) * (-1)) ε := hb.comp ε (hasDerivAt_neg ε)
    have := (ha.add hc).sub_const (2 * f 0)
    convert this using 1
    ring
  have hg : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), HasDerivAt (fun ε : ℝ ↦ ε ^ 2) (2 * ε) ε :=
    Eventually.of_forall fun ε ↦ by simpa using hasDerivAt_pow 2 ε
  have hg0 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 2 * ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_ne_zero two_ne_zero hε
  have hf0 : Tendsto (fun ε : ℝ ↦ f ε + f (-ε) - 2 * f 0) (𝓝[≠] 0) (𝓝 0) := by
    have ha : Tendsto (fun ε : ℝ ↦ f (-ε)) (𝓝 0) (𝓝 (f 0)) := hcont.tendsto.comp hneg
    have hb := (hcont.tendsto.add ha).sub_const (2 * f 0)
    have hc : f 0 + f 0 - 2 * f 0 = 0 := by ring
    rw [hc] at hb
    exact hb.mono_left nhdsWithin_le_nhds
  have hg00 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE hd hg hg0 hf0 hg00 ?_
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 h2
  have hneg' : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hneg.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact neg_ne_zero.2 hε
  have hs' := hs.comp hneg'
  have hsum := (hs.add hs').div_const 2
  have hL : (L + L) / 2 = L := by ring
  rw [hL] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  field_simp
  ring

/-! ### The theorems -/

theorem strainForm_one (T : Matrix (Fin 3) (Fin 3) ℝ) : strainForm 1 T = T.trace := by
  unfold strainForm
  rw [sc_inverse_one]
  simp [Matrix.trace]

theorem strainForm_dilation (T : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (ha : 0 < a) : strainForm (a⁻¹ • 1) T = a ^ 2 * T.trace := by
  rw [← strainForm_one T]
  unfold strainForm
  rw [inverse_smul_one a⁻¹ (inv_pos.2 ha), inv_inv, sc_inverse_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have h : ∀ δ : Fin 3, (a • (1 : E3 →L[ℝ] E3)) (EuclideanSpace.single α (1 : ℝ)) δ
      = a * (1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) δ := fun _ ↦ rfl
  rw [h, h]
  ring

/-- The tensor of the second differences of `strainForm`. -/
def kineticTensor (T : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun a b c e ↦ 2 * (if b = e then T a c else 0) + 4 * (if b = c then T a e else 0)

/-- For small `ε`, `(1 + ε Y)⁻¹ = 1 - ε Y + ε² Y² (1 + ε Y)⁻¹`. -/
private lemma sc_inverse_expand (Y : E3 →L[ℝ] E3) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : E3,
    (1 + ε • Y).inverse x = x - ε • Y x + ε ^ 2 • Y (Y ((1 + ε • Y).inverse x)) := by
  have hc := sc_tendsto_one Y
  filter_upwards [hc.eventually det_ne_zero_near_one] with ε hε x
  have h : (1 + ε • Y) ((1 + ε • Y).inverse x) = x := by
    have h1 := (1 + ε • Y).coe_toContinuousLinearEquivOfDetNeZero hε
    have h2 : (1 + ε • Y).inverse
        = (((1 + ε • Y).toContinuousLinearEquivOfDetNeZero hε).symm : E3 →L[ℝ] E3) := by
      conv_lhs => rw [← h1]
      exact ContinuousLinearMap.inverse_equiv _
    rw [h2]
    exact ((1 + ε • Y).toContinuousLinearEquivOfDetNeZero hε).apply_symm_apply x
  set u := (1 + ε • Y).inverse x with hu
  have h3 : u + ε • Y u = x := h
  have h4 : Y u + ε • Y (Y u) = Y x := by rw [← h3, map_add, map_smul]
  rw [← h4, smul_add, smul_smul, ← pow_two]
  rw [← h3]
  abel

/-- `(1 + ε Y)⁻¹ x → x` for `ε → 0`. -/
private lemma sc_inverse_tendsto (Y : E3 →L[ℝ] E3) (x : E3) :
    Tendsto (fun ε : ℝ ↦ (1 + ε • Y).inverse x) (𝓝 0) (𝓝 x) := by
  have hc := sc_tendsto_one Y
  have h1 : ContinuousAt (ContinuousLinearMap.inverse : (E3 →L[ℝ] E3) → (E3 →L[ℝ] E3)) 1 :=
    (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (ContinuousLinearEquiv.refl ℝ E3)).continuousAt
  have h2 := h1.tendsto.comp hc
  rw [sc_inverse_one] at h2
  exact ((ContinuousLinearMap.apply ℝ E3 x).continuous.tendsto 1).comp h2

/-- One term of the symmetric second difference. -/
private lemma sc_term (p q y z t : ℝ) (r s : ℝ → ℝ) (R S : ℝ) (hr : Tendsto r (𝓝 0) (𝓝 R)) (hs : Tendsto s (𝓝 0) (𝓝 S)) :
    Tendsto (fun ε : ℝ ↦ ((p - ε * y + ε ^ 2 * r ε) * (q - ε * z + ε ^ 2 * s ε) * t
      + (p - (-ε) * y + (-ε) ^ 2 * r (-ε)) * (q - (-ε) * z + (-ε) ^ 2 * s (-ε)) * t - 2 * (p * q * t)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 ((2 * (y * z) + 2 * (p * S) + 2 * (R * q)) * t)) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hr' := hr.comp hneg
  have hs' := hs.comp hneg
  have hi : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0) := tendsto_id
  have key : Tendsto (fun ε : ℝ ↦ (2 * (y * z) + p * (s ε + (s ∘ Neg.neg) ε) + (r ε + (r ∘ Neg.neg) ε) * q
      + ε * (y * ((s ∘ Neg.neg) ε - s ε) + ((r ∘ Neg.neg) ε - r ε) * z)
      + ε ^ 2 * (r ε * s ε + (r ∘ Neg.neg) ε * (s ∘ Neg.neg) ε)) * t) (𝓝 0)
      (𝓝 ((2 * (y * z) + p * (S + S) + (R + R) * q + 0 * (y * (S - S) + (R - R) * z) + 0 ^ 2 * (R * S + R * S)) * t)) := by
    refine Tendsto.mul_const t ?_
    refine ((((tendsto_const_nhds.add ((hs.add hs').const_mul p)).add ((hr.add hr').mul_const q)).add
      (hi.mul (((hs'.sub hs).const_mul y).add ((hr'.sub hr).mul_const z)))).add
      ((hi.pow 2).mul ((hr.mul hs).add (hr'.mul hs'))))
  have e : (2 * (y * z) + p * (S + S) + (R + R) * q + 0 * (y * (S - S) + (R - R) * z) + 0 ^ 2 * (R * S + R * S)) * t
      = (2 * (y * z) + 2 * (p * S) + 2 * (R * q)) * t := by ring
  rw [e] at key
  refine (key.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  simp only [Function.comp_apply]
  rw [eq_div_iff (pow_ne_zero 2 hε')]
  ring

/-- The limit of the second difference of `strainForm`, written with the components of `Y`. -/
private lemma sc_limit (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) (Y : E3 →L[ℝ] E3) :
    ∑ α, ∑ β, ∑ γ, (2 * (Y (EuclideanSpace.single α (1 : ℝ)) β * Y (EuclideanSpace.single α (1 : ℝ)) γ)
      + 2 * ((1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) β * Y (Y (EuclideanSpace.single α (1 : ℝ))) γ)
      + 2 * (Y (Y (EuclideanSpace.single α (1 : ℝ))) β * (1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) γ)) * T β γ
      = quad (kineticTensor T) Y := by
  have h10 : T 1 0 = T 0 1 := hT.apply 0 1
  have h20 : T 2 0 = T 0 2 := hT.apply 0 2
  have h21 : T 2 1 = T 1 2 := hT.apply 1 2
  simp only [sc_one_apply, sc_apply_apply Y (Y _), quad, kineticTensor]
  generalize hy : (fun α β : Fin 3 ↦ Y (EuclideanSpace.single α (1 : ℝ)) β) = y
  have hy' : ∀ α β : Fin 3, Y (EuclideanSpace.single α (1 : ℝ)) β = y α β := fun α β ↦ by rw [← hy]
  simp only [hy']
  simp [Fin.sum_univ_three, h10, h20, h21]
  ring

theorem strainForm_second (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) (Y : E3 →L[ℝ] E3) :
    Tendsto (fun ε : ℝ ↦ (strainForm (1 + ε • Y) T + strainForm (1 + (-ε) • Y) T - 2 * T.trace) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (quad (kineticTensor T) Y)) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hr : ∀ α β : Fin 3, Tendsto (fun ε : ℝ ↦ Y (Y ((1 + ε • Y).inverse (EuclideanSpace.single α (1 : ℝ)))) β) (𝓝 0)
      (𝓝 (Y (Y (EuclideanSpace.single α (1 : ℝ))) β)) := fun α β ↦ by
    have hc : Continuous fun x : E3 ↦ Y (Y x) β := by fun_prop
    exact (hc.tendsto _).comp (sc_inverse_tendsto Y _)
  rw [← sc_limit T hT Y]
  have key := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun α _ ↦
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun β _ ↦
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun γ _ ↦
      sc_term ((1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) β) ((1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) γ)
        (Y (EuclideanSpace.single α (1 : ℝ)) β) (Y (EuclideanSpace.single α (1 : ℝ)) γ) (T β γ) _ _ _ _ (hr α β) (hr α γ)
  refine key.congr' ?_
  have hex := sc_inverse_expand Y
  filter_upwards [hex.filter_mono nhdsWithin_le_nhds, (hneg.eventually hex).filter_mono nhdsWithin_le_nhds] with ε h1 h2
  have h1' : ∀ α β : Fin 3, (1 + ε • Y).inverse (EuclideanSpace.single α (1 : ℝ)) β
      = (1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) β - ε * Y (EuclideanSpace.single α (1 : ℝ)) β
        + ε ^ 2 * Y (Y ((1 + ε • Y).inverse (EuclideanSpace.single α (1 : ℝ)))) β := fun α β ↦
    congrArg (fun v : E3 ↦ v β) (h1 (EuclideanSpace.single α (1 : ℝ)))
  have h2' : ∀ α β : Fin 3, (1 + (-ε) • Y).inverse (EuclideanSpace.single α (1 : ℝ)) β
      = (1 : E3 →L[ℝ] E3) (EuclideanSpace.single α (1 : ℝ)) β - (-ε) * Y (EuclideanSpace.single α (1 : ℝ)) β
        + (-ε) ^ 2 * Y (Y ((1 + (-ε) • Y).inverse (EuclideanSpace.single α (1 : ℝ)))) β := fun α β ↦
    congrArg (fun v : E3 ↦ v β) (h2 (EuclideanSpace.single α (1 : ℝ)))
  rw [← strainForm_one T]
  unfold strainForm
  rw [sc_inverse_one]
  simp only [← h1', ← h2', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem kineticTensor_sums (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ a, ∑ b, kineticTensor T a b a b = 10 * T.trace ∧ ∑ a, ∑ b, kineticTensor T a a b b = 6 * T.trace ∧
      ∑ a, ∑ b, kineticTensor T a b b a = 14 * T.trace := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [Fin.sum_univ_three, kineticTensor, Matrix.trace]
    ring

/-- `Y = ∑ Y_{ab} e_a e_bᵀ`. -/
private lemma sc_clm_decomp (Y : E3 →L[ℝ] E3) :
    Y = ∑ a, ∑ b, Y (EuclideanSpace.single b (1 : ℝ)) a •
      dyad (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  ext i
  rw [sc_apply_apply Y x i]
  simp [dyad, Pi.single_apply, EuclideanSpace.inner_single_left]

/-- The second derivatives of a function of the strain that is twice differentiable at `1`. -/
theorem strain_second (E : (E3 →L[ℝ] E3) → ℝ) (hE : StrainTwiceDiff E) :
    ∃ M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ, ∀ Y : E3 →L[ℝ] E3,
      iteratedDeriv 2 (fun ε : ℝ ↦ E (1 + ε • Y)) 0 = quad M Y ∧
      Tendsto (fun ε : ℝ ↦ (E (1 + ε • Y) + E (1 + (-ε) • Y) - 2 * E 1) / ε ^ 2) (𝓝[≠] 0) (𝓝 (quad M Y)) := by
  obtain ⟨hE1, hE2⟩ := hE
  refine ⟨fun a b c e ↦ fderiv ℝ (fderiv ℝ E) 1
    (dyad (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)))
    (dyad (EuclideanSpace.single c (1 : ℝ)) (EuclideanSpace.single e (1 : ℝ))), fun Y ↦ ?_⟩
  set B := fderiv ℝ (fderiv ℝ E) 1 with hB
  have hq : B Y Y = quad (fun a b c e ↦ B (dyad (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)))
      (dyad (EuclideanSpace.single c (1 : ℝ)) (EuclideanSpace.single e (1 : ℝ)))) Y := by
    have s1 : ∀ Z : E3 →L[ℝ] E3, B Y Z = ∑ a, ∑ b, Y (EuclideanSpace.single b (1 : ℝ)) a *
        B (dyad (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))) Z := fun Z ↦ by
      conv_lhs => rw [sc_clm_decomp Y]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have s2 : ∀ C : (E3 →L[ℝ] E3) →L[ℝ] ℝ, C Y = ∑ c, ∑ e, Y (EuclideanSpace.single e (1 : ℝ)) c *
        C (dyad (EuclideanSpace.single c (1 : ℝ)) (EuclideanSpace.single e (1 : ℝ))) := fun C ↦ by
      conv_lhs => rw [sc_clm_decomp Y]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [s1 Y]
    unfold quad
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [s2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [← hq]
  have hA : ∀ ε : ℝ, HasDerivAt (fun ε : ℝ ↦ (1 : E3 →L[ℝ] E3) + ε • Y) Y ε := fun ε ↦ by
    simpa using ((hasDerivAt_id ε).smul_const Y).const_add (1 : E3 →L[ℝ] E3)
  have hA0 := sc_one_add_zero_smul Y
  have hc := sc_tendsto_one Y
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt (fun ε : ℝ ↦ E (1 + ε • Y)) (fderiv ℝ E (1 + ε • Y) Y) ε := by
    filter_upwards [hc.eventually hE1] with ε hε
    exact hε.hasFDerivAt.comp_hasDerivAt ε (hA ε)
  have h2 : HasDerivAt (fun ε : ℝ ↦ fderiv ℝ E (1 + ε • Y) Y) (B Y Y) 0 := by
    have h3 : HasFDerivAt (fderiv ℝ E) B 1 := hE2.hasFDerivAt
    have h4 := HasFDerivAt.comp_hasDerivAt_of_eq (E := (E3 →L[ℝ] E3) →L[ℝ] ℝ) (F := E3 →L[ℝ] E3) (0 : ℝ) h3 (hA 0) hA0.symm
    have h5 := h4.clm_apply (hasDerivAt_const (0 : ℝ) Y)
    simpa using h5
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h5 : deriv (fun ε : ℝ ↦ E (1 + ε • Y)) =ᶠ[𝓝 0] fun ε : ℝ ↦ fderiv ℝ E (1 + ε • Y) Y := by
      filter_upwards [h1] with ε hε
      exact hε.deriv
    rw [h5.deriv_eq]
    exact h2.deriv
  · have h6 := sc_second_difference (fun ε : ℝ ↦ E (1 + ε • Y)) (fun ε : ℝ ↦ fderiv ℝ E (1 + ε • Y) Y) (B Y Y) h1 h2
    simpa only [hA0] using h6

end StiffnessLimit
