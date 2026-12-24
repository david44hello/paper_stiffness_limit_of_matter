/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainBasic
public import StiffnessLimit.Proofs.Stiff

/-! # Short further claims -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### Algebra -/

private lemma fu_alg_bulk (A p V x : ℝ) (hV : V ≠ 0) :
    -V * (-(A * p) * ((p - 1) * (x / V / V))) = A * p * (p - 1) * (x / V) := by
  field_simp

private lemma fu_alg_rad (A V x : ℝ) : A * (-(1 / 3)) * (-(1 / 3) - 1) * (x / V)
    = 2 * (-(A * (-(1 / 3))) * (x / V)) - 2 / 9 * (A * x / V) := by
  ring

private lemma fu_alg_pt (k a y : ℝ) (hk : k ≠ 0) (ha : a ≠ 0) : y / a = k * (y / (k * a)) := by
  field_simp

private lemma fu_alg_n (V D e b : ℝ) (hb : b ≠ 0) :
    (D * (-3 * (V / b)) * b - e * 1) / b ^ 2 = (-3 * (V * D) - e) / b ^ 2 := by
  field_simp

private lemma fu_alg_n2 (V D D2 e b : ℝ) (hb : b ≠ 0) :
    ((-3 * (-3 * (V / b) * D + V * (D2 * (-3 * (V / b)))) - D * (-3 * (V / b))) * b ^ 2
        - (-3 * (V * D) - e) * (2 * b)) / (b ^ 2) ^ 2
      = (9 * V * (V * D2) + 18 * V * D + 2 * e) / b ^ 3 := by
  field_simp
  ring

private lemma fu_sign (V D D2 e b : ℝ) (hV : 0 < V) (hb : 0 < b)
    (h : V * D2 ≤ 2 * (-D) - 2 / 9 * (e / V)) :
    (9 * V * (V * D2) + 18 * V * D + 2 * e) / b ^ 3 ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 9 * V by linarith)
  have h2 : 9 * V * (2 * (-D) - 2 / 9 * (e / V)) = -(18 * V * D) - 2 * e := by
    field_simp
    ring
  rw [h2] at h1
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_pos hb 3).le

/-! ### Power laws -/

private lemma fu_pressure_rpow (A p V : ℝ) (hV : 0 < V) :
    pressure (fun W : ℝ ↦ A * W ^ p) V = -(A * p) * V ^ (p - 1) := by
  have h : HasDerivAt (fun W : ℝ ↦ A * W ^ p) (A * (p * V ^ (p - 1))) V :=
    (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul A
  have e : pressure (fun W : ℝ ↦ A * W ^ p) V = -deriv (fun W : ℝ ↦ A * W ^ p) V := rfl
  rw [e, h.deriv]
  ring

private lemma fu_bulk_rpow (A p V : ℝ) (hV : 0 < V) :
    bulkModulus (fun W : ℝ ↦ A * W ^ p) V = A * p * (p - 1) * (V ^ p / V) := by
  have hp : pressure (fun W : ℝ ↦ A * W ^ p) =ᶠ[𝓝 V] fun W : ℝ ↦ -(A * p) * W ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hV] with W hW
    exact fu_pressure_rpow A p W hW
  have hq : deriv (pressure (fun W : ℝ ↦ A * W ^ p)) V
      = deriv (fun W : ℝ ↦ -(A * p) * W ^ (p - 1)) V := hp.deriv_eq
  have h : HasDerivAt (fun W : ℝ ↦ -(A * p) * W ^ (p - 1))
      (-(A * p) * ((p - 1) * V ^ (p - 1 - 1))) V :=
    (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul (-(A * p))
  have e : bulkModulus (fun W : ℝ ↦ A * W ^ p) V
      = -V * deriv (pressure (fun W : ℝ ↦ A * W ^ p)) V := rfl
  rw [e, hq, h.deriv, Real.rpow_sub_one hV.ne', Real.rpow_sub_one hV.ne']
  exact fu_alg_bulk A p V _ hV.ne'

/-! ### The change of variable `V = a⁻³` -/

private lemma fu_cube (V : ℝ) (hV : 0 < V) : (V ^ (-(1 / 3) : ℝ)) ^ (-3 : ℝ) = V := by
  rw [← Real.rpow_mul hV.le, show (-(1 / 3) : ℝ) * (-3) = 1 by norm_num, Real.rpow_one]

private lemma fu_point (E : ℝ → ℝ) (V a : ℝ) (hV : 0 < V) (ha : 0 < a) :
    E (V * a ^ (-3 : ℝ)) / a = V ^ (-(1 / 3) : ℝ) *
      (E ((V ^ (-(1 / 3) : ℝ) * a) ^ (-3 : ℝ)) / (V ^ (-(1 / 3) : ℝ) * a)) := by
  have hk : 0 < V ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hV _
  rw [Real.mul_rpow hk.le ha.le, fu_cube V hV]
  exact fu_alg_pt _ _ _ hk.ne' ha.ne'

private lemma fu_heq (E : ℝ → ℝ) (V : ℝ) (hV : 0 < V) :
    E V = (fun a : ℝ ↦ V ^ (-(1 / 3) : ℝ) *
      (E ((V ^ (-(1 / 3) : ℝ) * a) ^ (-3 : ℝ)) / (V ^ (-(1 / 3) : ℝ) * a))) 1 := by
  have h := fu_point E V 1 hV one_pos
  rw [Real.one_rpow, mul_one V, div_one] at h
  exact h

private lemma fu_scale (g : ℝ → ℝ) (hg : ConcaveOn ℝ (Ioi 0) g) (k : ℝ) (hk : 0 < k) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ k * g (k * a)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : k * x ∈ Ioi (0 : ℝ) := mul_pos hk hx
  have hy' : k * y ∈ Ioi (0 : ℝ) := mul_pos hk hy
  have h : a * g (k * x) + b * g (k * y) ≤ g (a * (k * x) + b * (k * y)) :=
    hg.2 hx' hy' ha hb hab
  show a * (k * g (k * x)) + b * (k * g (k * y)) ≤ k * g (k * (a * x + b * y))
  have e : k * (a * x + b * y) = a * (k * x) + b * (k * y) := by ring
  rw [e]
  have h' := mul_le_mul_of_nonneg_left h hk.le
  calc a * (k * g (k * x)) + b * (k * g (k * y))
      = k * (a * g (k * x) + b * g (k * y)) := by ring
    _ ≤ k * g (a * (k * x) + b * (k * y)) := h'

private lemma fu_phi (b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun a : ℝ ↦ a ^ (-3 : ℝ)) (-3 * (b ^ (-3 : ℝ) / b)) b := by
  have h : HasDerivAt (fun a : ℝ ↦ a ^ (-3 : ℝ)) (-3 * b ^ ((-3 : ℝ) - 1)) b :=
    Real.hasDerivAt_rpow_const (Or.inl hb.ne')
  rwa [Real.rpow_sub_one hb.ne'] at h

private lemma fu_comp (f : ℝ → ℝ) (f' b : ℝ) (hb : 0 < b) (hf : HasDerivAt f f' (b ^ (-3 : ℝ))) :
    HasDerivAt (fun a : ℝ ↦ f (a ^ (-3 : ℝ))) (f' * (-3 * (b ^ (-3 : ℝ) / b))) b :=
  HasDerivAt.comp (h₂ := f) (h := fun a : ℝ ↦ a ^ (-3 : ℝ)) b hf (fu_phi b hb)

private lemma fu_bulk_eq (E : ℝ → ℝ) (V D2 : ℝ) (h : HasDerivAt (deriv E) D2 V) :
    bulkModulus E V = V * D2 := by
  have h' : HasDerivAt (fun W ↦ -deriv E W) (-D2) V := h.fun_neg
  have e : bulkModulus E V = -V * deriv (fun W ↦ -deriv E W) V := rfl
  rw [e, h'.deriv]
  ring

private lemma fu_G1 (E : ℝ → ℝ) (b : ℝ) (hb : 0 < b) (hE : DifferentiableAt ℝ E (b ^ (-3 : ℝ))) :
    HasDerivAt (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a)
      ((-3 * (b ^ (-3 : ℝ) * deriv E (b ^ (-3 : ℝ))) - E (b ^ (-3 : ℝ))) / b ^ 2) b :=
  ((fu_comp E _ b hb hE.hasDerivAt).fun_div (hasDerivAt_id' b) hb.ne').congr_deriv
    (fu_alg_n _ _ _ _ hb.ne')

private lemma fu_G2 (E : ℝ → ℝ) (b : ℝ) (hb : 0 < b) (hE : DifferentiableAt ℝ E (b ^ (-3 : ℝ)))
    (hD : DifferentiableAt ℝ (deriv E) (b ^ (-3 : ℝ))) :
    HasDerivAt
      (fun a : ℝ ↦ (-3 * (a ^ (-3 : ℝ) * deriv E (a ^ (-3 : ℝ))) - E (a ^ (-3 : ℝ))) / a ^ 2)
      ((9 * b ^ (-3 : ℝ) * (b ^ (-3 : ℝ) * deriv (deriv E) (b ^ (-3 : ℝ)))
        + 18 * b ^ (-3 : ℝ) * deriv E (b ^ (-3 : ℝ)) + 2 * E (b ^ (-3 : ℝ))) / b ^ 3) b := by
  have hq : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * b) b := by
    simpa using hasDerivAt_pow 2 b
  have hn := (((fu_phi b hb).fun_mul
    (fu_comp (deriv E) _ b hb hD.hasDerivAt)).const_mul (-3)).fun_sub
    (fu_comp E _ b hb hE.hasDerivAt)
  exact (hn.fun_div hq (pow_pos hb 2).ne').congr_deriv (fu_alg_n2 _ _ _ _ _ hb.ne')

private lemma fu_image_one (Ω : Set E3) : (1 : E3 →L[ℝ] E3) '' Ω = Ω := by
  ext x
  first
    | (simp; done)
    | (constructor
       · rintro ⟨y, hy, rfl⟩
         exact hy
       · intro hx
         exact ⟨x, hx, rfl⟩)

/-! ### The theorems -/

theorem prove_radiation_and_crystal_reach_limit (A V : ℝ) (hV : 0 < V) :
    bulkModulus (fun W ↦ A * W ^ (-(1 / 3) : ℝ)) V =
      2 * pressure (fun W ↦ A * W ^ (-(1 / 3) : ℝ)) V - 2 / 9 * (A * V ^ (-(1 / 3) : ℝ) / V) := by
  rw [fu_bulk_rpow A _ V hV, fu_pressure_rpow A _ V hV, Real.rpow_sub_one hV.ne']
  exact fu_alg_rad A V _

theorem prove_law_iff_stiffness_limit (E : ℝ → ℝ) (h2 : ∀ V, 0 < V → TwiceDiffAt E V) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a) ↔
      ∀ V, 0 < V → bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) := by
  constructor
  · intro hc V hV
    have hk : 0 < V ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hV _
    have hH : ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ V ^ (-(1 / 3) : ℝ) *
        (E ((V ^ (-(1 / 3) : ℝ) * a) ^ (-3 : ℝ)) / (V ^ (-(1 / 3) : ℝ) * a))) :=
      fu_scale (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a) hc _ hk
    have hle : ∀ᶠ a in 𝓝 (1 : ℝ), E (V * a ^ (-3 : ℝ)) / a ≤
        (fun a : ℝ ↦ V ^ (-(1 / 3) : ℝ) *
          (E ((V ^ (-(1 / 3) : ℝ) * a) ^ (-3 : ℝ)) / (V ^ (-(1 / 3) : ℝ) * a))) a := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
      have ha' : 0 < a := ha
      exact (fu_point E V a hV ha').le
    exact stiff_of_touch E _ V hV (h2 V hV) hH hle (fu_heq E V hV)
  · intro h
    have hE : ∀ V, 0 < V → DifferentiableAt ℝ E V := by
      intro V hV
      have h1 : ∀ᶠ W in 𝓝 V, DifferentiableAt ℝ E W := (h2 V hV).1
      exact h1.self_of_nhds
    have hD : ∀ V, 0 < V → DifferentiableAt ℝ (deriv E) V := fun V hV ↦ (h2 V hV).2
    have hp : ∀ b : ℝ, 0 < b → 0 < b ^ (-3 : ℝ) := fun b hb ↦ Real.rpow_pos_of_pos hb _
    refine concaveOn_of_hasDerivWithinAt2_nonpos
      (f' := fun a : ℝ ↦
        (-3 * (a ^ (-3 : ℝ) * deriv E (a ^ (-3 : ℝ))) - E (a ^ (-3 : ℝ))) / a ^ 2)
      (f'' := fun b : ℝ ↦
        (9 * b ^ (-3 : ℝ) * (b ^ (-3 : ℝ) * deriv (deriv E) (b ^ (-3 : ℝ)))
          + 18 * b ^ (-3 : ℝ) * deriv E (b ^ (-3 : ℝ)) + 2 * E (b ^ (-3 : ℝ))) / b ^ 3)
      (convex_Ioi 0) ?_ ?_ ?_ ?_
    · intro b hb
      have hb' : 0 < b := hb
      exact (fu_G1 E b hb' (hE _ (hp b hb'))).continuousAt.continuousWithinAt
    · intro b hb
      rw [interior_Ioi] at hb
      have hb' : 0 < b := hb
      exact (fu_G1 E b hb' (hE _ (hp b hb'))).hasDerivWithinAt
    · intro b hb
      rw [interior_Ioi] at hb
      have hb' : 0 < b := hb
      exact (fu_G2 E b hb' (hE _ (hp b hb')) (hD _ (hp b hb'))).hasDerivWithinAt
    · intro b hb
      rw [interior_Ioi] at hb
      have hb' : 0 < b := hb
      have h3 := h _ (hp b hb')
      have e : pressure E (b ^ (-3 : ℝ)) = -deriv E (b ^ (-3 : ℝ)) := rfl
      rw [fu_bulk_eq E _ _ (hD _ (hp b hb')).hasDerivAt, e] at h3
      exact fu_sign _ _ _ _ _ (hp b hb') hb' h3

theorem prove_all_states_strain_class (sys : Matter N) (Ω : Set E3) (S : ℝ) :
    IsStrainClass sys Ω S (fun F ↦ {ϱ | IsState sys (F '' Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ}) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun F ϱ h ↦ ?_
    have h' : IsState sys (F '' Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ := h
    exact h'.1
  · refine Filter.Eventually.of_forall fun F ϱ h ↦ ?_
    have h' : IsState sys (F '' Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ := h
    exact h'.2
  · filter_upwards [det_ne_zero_near_one] with F hF ϱ h
    have h' : IsState sys ((1 : E3 →L[ℝ] E3) '' Ω) ϱ ∧ ENNReal.ofReal S ≤ entropy sys ϱ := h
    rw [fu_image_one] at h'
    show IsState sys (F '' Ω) (strainState F ϱ) ∧
      ENNReal.ofReal S ≤ entropy sys (strainState F ϱ)
    refine ⟨isState_strain sys Ω ϱ F hF h'.1, ?_⟩
    rw [entropy_strain]
    exact h'.2

theorem prove_gas_with_radiation_exponent (β : ℝ) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    (32 - 24 * β - 3 * β ^ 2) / (24 - 21 * β) ≤ 4 / 3 + β / 3 ∧
      ((32 - 24 * β - 3 * β ^ 2) / (24 - 21 * β) = 4 / 3 + β / 3 ↔ β = 0 ∨ β = 1) := by
  have hd : 0 < 24 - 21 * β := by linarith
  have key : (4 / 3 + β / 3) * (24 - 21 * β) - (32 - 24 * β - 3 * β ^ 2) = 4 * (β * (1 - β)) := by
    ring
  have hn : 0 ≤ β * (1 - β) := mul_nonneg h₀ (sub_nonneg.2 h₁)
  refine ⟨(div_le_iff₀ hd).2 (by linarith), ?_⟩
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    have hz : β * (1 - β) = 0 := by linarith
    rcases mul_eq_zero.1 hz with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · norm_num
    · norm_num

end StiffnessLimit
