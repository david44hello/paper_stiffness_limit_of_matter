/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainCoulomb
public import StiffnessLimit.Proofs.Tensor

/-! # Second differences of the Coulomb energy under strains -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}
private lemma cs_root (z r : ℝ) (hr : 0 < r) (h : r ^ 2 * (1 + z) = 1) (hz : |z| ≤ 1 / 2) :
    |r - (1 - z / 2 + 3 * z ^ 2 / 8)| ≤ 10 * |z| ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have hP : 3 / 4 ≤ 1 - z / 2 + 3 * z ^ 2 / 8 := by nlinarith [sq_nonneg z]
  have hw : |5 / 8 - 15 / 64 * z + 9 / 64 * z ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
  have hq : 3 / 8 ≤ (r + (1 - z / 2 + 3 * z ^ 2 / 8)) * (1 + z) := by nlinarith [mul_pos hr (show 0 < 1 + z by linarith)]
  have he : (r - (1 - z / 2 + 3 * z ^ 2 / 8)) * ((r + (1 - z / 2 + 3 * z ^ 2 / 8)) * (1 + z)) =
      -(z ^ 3 * (5 / 8 - 15 / 64 * z + 9 / 64 * z ^ 2)) := by
    linear_combination h
  have ha := congrArg abs he
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hq), abs_neg, abs_mul, abs_pow] at ha
  have h3 : 0 ≤ |z| ^ 3 := pow_nonneg (abs_nonneg z) 3
  have h4 : |r - (1 - z / 2 + 3 * z ^ 2 / 8)| * (3 / 8) ≤
      |r - (1 - z / 2 + 3 * z ^ 2 / 8)| * ((r + (1 - z / 2 + 3 * z ^ 2 / 8)) * (1 + z)) :=
    mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have h5 : |z| ^ 3 * |5 / 8 - 15 / 64 * z + 9 / 64 * z ^ 2| ≤ |z| ^ 3 * 1 := mul_le_mul_of_nonneg_left hw h3
  linarith
private lemma cs_unit (a b ε L r₁ r₂ : ℝ) (hL : 0 ≤ L) (ha : |a| ≤ L) (hb0 : 0 ≤ b) (hb : b ≤ L ^ 2) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : r₁ ^ 2 * (1 + (2 * ε * a + ε ^ 2 * b)) = 1) (h₂ : r₂ ^ 2 * (1 + (-(2 * ε * a) + ε ^ 2 * b)) = 1) (ht : |ε| * L ≤ 1 / 8) :
    |r₁ + r₂ - 2 - ε ^ 2 * (3 * a ^ 2 - b)| ≤ 541 * (|ε| * L) ^ 3 := by
  have ht0 : 0 ≤ |ε| * L := mul_nonneg (abs_nonneg ε) hL
  have hA : |2 * ε * a| ≤ 2 * (|ε| * L) := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg ε)]
  have hB0 : 0 ≤ ε ^ 2 * b := mul_nonneg (sq_nonneg ε) hb0
  have hB : ε ^ 2 * b ≤ (|ε| * L) ^ 2 := by
    rw [mul_pow, sq_abs]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg ε)
  have hid : ε ^ 2 * (3 * a ^ 2 - b) = 3 / 4 * (2 * ε * a) ^ 2 - ε ^ 2 * b := by ring
  rw [hid]
  generalize |ε| * L = t at *
  generalize 2 * ε * a = A at *
  generalize ε ^ 2 * b = B at *
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hz1 : |A + B| ≤ 3 * t := by rw [abs_le]; constructor <;> linarith
  have hz2 : |-A + B| ≤ 3 * t := by rw [abs_le]; constructor <;> linarith
  have k1 := cs_root (A + B) r₁ hr₁ h₁ (by linarith)
  have k2 := cs_root (-A + B) r₂ hr₂ h₂ (by linarith)
  have c1 : |A + B| ^ 3 ≤ (3 * t) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz1 3
  have c2 : |-A + B| ^ 3 ≤ (3 * t) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz2 3
  have hB2 : B ^ 2 ≤ t ^ 3 := by
    have h1 : B ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have h2 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    nlinarith
  have hB3 := sq_nonneg B
  have e3 : (3 * t) ^ 3 = 27 * t ^ 3 := by ring
  rw [e3] at c1 c2
  obtain ⟨k11, k12⟩ := abs_le.1 k1
  obtain ⟨k21, k22⟩ := abs_le.1 k2
  rw [abs_le]
  constructor <;> nlinarith
private lemma cs_real (n p q r₁ r₂ L ε : ℝ) (hn : 0 < n) (hL : 0 ≤ L) (hε : ε ≠ 0) (hp : |p| ≤ L * n ^ 2) (hq0 : 0 ≤ q)
    (hq : q ≤ L ^ 2 * n ^ 2) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : r₁ ^ 2 = n ^ 2 + 2 * ε * p + ε ^ 2 * q)
    (h₂ : r₂ ^ 2 = n ^ 2 - 2 * ε * p + ε ^ 2 * q) (ht : |ε| * L ≤ 1 / 8) :
    |(ε ^ 2)⁻¹ * (n / r₁ + n / r₂ - 2) - (3 * (p / n ^ 2) ^ 2 - q / n ^ 2)| ≤ 541 * L ^ 3 * |ε| := by
  have hn2 : 0 < n ^ 2 := pow_pos hn 2
  have hε2 : 0 < ε ^ 2 := by positivity
  have k := cs_unit (p / n ^ 2) (q / n ^ 2) ε L (n / r₁) (n / r₂) hL
    (by rw [abs_div, abs_of_pos hn2]; exact (div_le_iff₀ hn2).2 hp) (div_nonneg hq0 hn2.le) ((div_le_iff₀ hn2).2 hq)
    (div_pos hn hr₁) (div_pos hn hr₂)
    (by
      have : 1 + (2 * ε * (p / n ^ 2) + ε ^ 2 * (q / n ^ 2)) = r₁ ^ 2 / n ^ 2 := by rw [h₁]; field_simp; try ring
      rw [this]; field_simp)
    (by
      have : 1 + (-(2 * ε * (p / n ^ 2)) + ε ^ 2 * (q / n ^ 2)) = r₂ ^ 2 / n ^ 2 := by rw [h₂]; field_simp; try ring
      rw [this]; field_simp) ht
  generalize 3 * (p / n ^ 2) ^ 2 - q / n ^ 2 = Q at *
  generalize n / r₁ + n / r₂ - 2 = X at *
  have e : (ε ^ 2)⁻¹ * X - Q = (ε ^ 2)⁻¹ * (X - ε ^ 2 * Q) := by field_simp
  have e2 : (ε ^ 2)⁻¹ * (541 * (|ε| * L) ^ 3) = 541 * L ^ 3 * |ε| := by
    have : (|ε| * L) ^ 3 = ε ^ 2 * (|ε| * L ^ 3) := by rw [← sq_abs ε]; ring
    rw [this]; field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hε2), ← e2]
  exact mul_le_mul_of_nonneg_left k (inv_pos.2 hε2).le
private def mf (y : Fin 3 → ℝ) (n : ℝ) (a b c e : Fin 3) : ℝ :=
  3 * (y a / n) * (y b / n) * (y c / n) * (y e / n) - (if a = c then 1 else 0) * (y b / n) * (y e / n)
private lemma mf_quad (y v : Fin 3 → ℝ) (n : ℝ) (W : Fin 3 → Fin 3 → ℝ) (hv : ∀ a, v a = ∑ b, W a b * y b) :
    ∑ a, ∑ b, ∑ c, ∑ e, mf y n a b c e * W a b * W c e = 3 * ((∑ a, y a * v a) / n ^ 2) ^ 2 - (∑ a, v a ^ 2) / n ^ 2 := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ e, mf y n a b c e * W a b * W c e =
      3 * (y a * v a) / n ^ 2 * ((∑ c, y c * v c) / n ^ 2) - v a ^ 2 / n ^ 2 := by
    intro a
    have h3 : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    simp only [hv, mf, div_eq_mul_inv, Fin.sum_univ_three]
    rcases h3 with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, sub_zero] <;> ring
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a]
  simp only [Fin.sum_univ_three, div_eq_mul_inv]
  ring
private lemma mf_unit (y : Fin 3 → ℝ) (n : ℝ) (hn : 0 < n) (h : n ^ 2 = ∑ i, y i ^ 2) :
    (y 0 / n) ^ 2 + (y 1 / n) ^ 2 + (y 2 / n) ^ 2 = 1 := by
  rw [Fin.sum_univ_three] at h
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← h]
  exact div_self (pow_pos hn 2).ne'
private lemma mf_tr (y : Fin 3 → ℝ) (n : ℝ) (hn : 0 < n) (h : n ^ 2 = ∑ i, y i ^ 2) :
    ∑ a, ∑ b, mf y n a b a b = 0 ∧ ∑ a, ∑ b, mf y n a a b b = 2 ∧ ∑ a, ∑ b, mf y n a b b a = 2 := by
  have hs := mf_unit y n hn h
  simp only [mf, Fin.sum_univ_three]
  generalize y 0 / n = e0 at *
  generalize y 1 / n = e1 at *
  generalize y 2 / n = e2 at *
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (3 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2)) * hs
  · linear_combination (3 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) + 2) * hs
  · linear_combination (3 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) + 2) * hs
private lemma cs_ratio (a n r : ℝ) (hn : n = 0 → r = 0) : a / r = a / n * (n / r) := by
  by_cases h : n = 0
  · simp [h, hn h]
  · rw [div_mul_div_comm, mul_comm n r, mul_div_mul_right _ _ h]

/-- Measurable functions, bounded away from the origin. -/
private def Adm (h : E3 → ℝ) : Prop := Measurable h ∧ ∃ C : ℝ, ∀ y, y ≠ 0 → |h y| ≤ C
private lemma adm_lin {h₁ h₂ : E3 → ℝ} (H₁ : Adm h₁) (H₂ : Adm h₂) (a b : ℝ) : Adm (fun y ↦ a * h₁ y + b * h₂ y) := by
  obtain ⟨m₁, C₁, b₁⟩ := H₁
  obtain ⟨m₂, C₂, b₂⟩ := H₂
  refine ⟨(m₁.const_mul a).add (m₂.const_mul b), |a| * C₁ + |b| * C₂, fun y hy ↦ ?_⟩
  show |a * h₁ y + b * h₂ y| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (b₁ y hy) (abs_nonneg a)) (mul_le_mul_of_nonneg_left (b₂ y hy) (abs_nonneg b))
private lemma adm_mul {h₁ h₂ : E3 → ℝ} (H₁ : Adm h₁) (H₂ : Adm h₂) : Adm (fun y ↦ h₁ y * h₂ y) := by
  obtain ⟨m₁, C₁, b₁⟩ := H₁
  obtain ⟨m₂, C₂, b₂⟩ := H₂
  refine ⟨m₁.mul m₂, C₁ * C₂, fun y hy ↦ ?_⟩
  show |h₁ y * h₂ y| ≤ _
  rw [abs_mul]
  exact mul_le_mul (b₁ y hy) (b₂ y hy) (abs_nonneg _) ((abs_nonneg _).trans (b₁ y hy))
private lemma adm_const (c : ℝ) : Adm (fun _ ↦ c) := ⟨measurable_const, |c|, fun _ _ ↦ le_refl _⟩
private lemma adm_sum (G : Fin 3 → E3 → ℝ) (hG : ∀ a, Adm (G a)) : Adm (fun y ↦ ∑ a, G a y) := by
  have e : (fun y ↦ ∑ a, G a y) = fun y ↦ 1 * (1 * G 0 y + 1 * G 1 y) + 1 * G 2 y := by
    funext y; rw [Fin.sum_univ_three]; ring
  rw [e]
  exact adm_lin (adm_lin (hG 0) (hG 1) 1 1) (hG 2) 1 1
private structure Fnl (T : (E3 → ℝ) → ℝ) (K : ℝ) : Prop where
  lin : ∀ h₁ h₂ : E3 → ℝ, Adm h₁ → Adm h₂ → ∀ a b : ℝ, T (fun y ↦ a * h₁ y + b * h₂ y) = a * T h₁ + b * T h₂
  bd : ∀ (h : E3 → ℝ) (C : ℝ), (∀ y, y ≠ 0 → |h y| ≤ C) → |T h| ≤ C * K

variable {T : (E3 → ℝ) → ℝ} {K : ℝ}
private lemma fnl_congr (H : Fnl T K) (h₁ h₂ : E3 → ℝ) (A₁ : Adm h₁) (A₂ : Adm h₂)
    (e : ∀ y, y ≠ 0 → h₁ y = h₂ y) : T h₁ = T h₂ := by
  have k := H.bd (fun y ↦ 1 * h₁ y + (-1) * h₂ y) 0 (fun y hy ↦ by
    show |1 * h₁ y + (-1) * h₂ y| ≤ 0
    rw [e y hy]; simp)
  rw [H.lin h₁ h₂ A₁ A₂ 1 (-1), zero_mul] at k
  have := abs_nonpos_iff.1 k
  linarith
private lemma fnl_sum (H : Fnl T K) (G : Fin 3 → E3 → ℝ) (hG : ∀ a, Adm (G a)) :
    T (fun y ↦ ∑ a, G a y) = ∑ a, T (G a) := by
  have e : (fun y ↦ ∑ a, G a y) = fun y ↦ 1 * (1 * G 0 y + 1 * G 1 y) + 1 * G 2 y := by
    funext y; rw [Fin.sum_univ_three]; ring
  have l1 := H.lin (G 0) (G 1) (hG 0) (hG 1) 1 1
  have l2 := H.lin (fun y ↦ 1 * G 0 y + 1 * G 1 y) (G 2) (adm_lin (hG 0) (hG 1) 1 1) (hG 2) 1 1
  rw [e, l2, l1, Fin.sum_univ_three]
  ring
private lemma fnl_mul (H : Fnl T K) (h : E3 → ℝ) (A : Adm h) (c : ℝ) :
    T (fun y ↦ h y * c) = T h * c := by
  have e : (fun y ↦ h y * c) = fun y ↦ c * h y + 0 * h y := by funext y; ring
  rw [e, H.lin h h A A c 0]
  ring
private lemma adm_mulc {h : E3 → ℝ} (A : Adm h) (c : ℝ) : Adm (fun y ↦ h y * c) := adm_mul A (adm_const c)
private lemma fnl_sum2 (H : Fnl T K) (G : Fin 3 → Fin 3 → E3 → ℝ) (hG : ∀ a b, Adm (G a b)) :
    T (fun y ↦ ∑ a, ∑ b, G a b y) = ∑ a, ∑ b, T (G a b) :=
  (fnl_sum H (fun a y ↦ ∑ b, G a b y) (fun a ↦ adm_sum _ (hG a))).trans
    (Finset.sum_congr rfl fun a _ ↦ fnl_sum H (G a) (hG a))
private lemma fnl_sum4 (H : Fnl T K) (G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
    (hG : ∀ a b c e, Adm (G a b c e)) :
    T (fun y ↦ ∑ a, ∑ b, ∑ c, ∑ e, G a b c e y) = ∑ a, ∑ b, ∑ c, ∑ e, T (G a b c e) :=
  (fnl_sum2 H (fun a b y ↦ ∑ c, ∑ e, G a b c e y) (fun a b ↦ adm_sum _ fun c ↦ adm_sum _ (hG a b c))).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ fnl_sum2 H (G a b) (hG a b))
private lemma fnl_trace (H : Fnl T K) (G : Fin 3 → Fin 3 → E3 → ℝ) (hG : ∀ a b, Adm (G a b)) (c : ℝ)
    (h : ∀ y, y ≠ 0 → ∑ a, ∑ b, G a b y = c) : ∑ a, ∑ b, T (G a b) = c * T (fun _ ↦ 1) := by
  rw [← fnl_sum2 H G hG, mul_comm, ← fnl_mul H (fun _ ↦ 1) (adm_const 1) c]
  refine fnl_congr H _ _ (adm_sum _ fun a ↦ adm_sum _ (hG a)) (adm_mulc (adm_const 1) c) fun y hy ↦ ?_
  show ∑ a, ∑ b, G a b y = 1 * c
  rw [h y hy, one_mul]
private lemma fnl_combo (H : Fnl T K) (f g q : E3 → ℝ) (Af : Adm f) (Ag : Adm g) (Aq : Adm q) (ε B : ℝ)
    (h : ∀ y, y ≠ 0 → |(ε ^ 2)⁻¹ * (f y + g y - 2) - q y| ≤ B) :
    |(T f + T g - 2 * T (fun _ ↦ 1)) / ε ^ 2 - T q| ≤ B * K := by
  have l1 := H.lin f g Af Ag 1 1
  have A1 := adm_lin Af Ag 1 1
  have l2 := H.lin (fun y ↦ 1 * f y + 1 * g y) (fun _ ↦ 1) A1 (adm_const 1) 1 (-2)
  have A2 := adm_lin A1 (adm_const 1) 1 (-2)
  have l3 := H.lin (fun y ↦ 1 * (1 * f y + 1 * g y) + (-2) * 1) q A2 Aq (ε ^ 2)⁻¹ (-1)
  have l4 := H.bd (fun y ↦ (ε ^ 2)⁻¹ * (1 * (1 * f y + 1 * g y) + (-2) * 1) + (-1) * q y) B (fun y hy ↦ by
    have e : (ε ^ 2)⁻¹ * (1 * (1 * f y + 1 * g y) + (-2) * 1) + (-1) * q y = (ε ^ 2)⁻¹ * (f y + g y - 2) - q y := by ring
    show |(ε ^ 2)⁻¹ * (1 * (1 * f y + 1 * g y) + (-2) * 1) + (-1) * q y| ≤ B
    rw [e]; exact h y hy)
  have e : (T f + T g - 2 * T (fun _ ↦ 1)) / ε ^ 2 - T q =
      T (fun y ↦ (ε ^ 2)⁻¹ * (1 * (1 * f y + 1 * g y) + (-2) * 1) + (-1) * q y) := by
    rw [l3, l2, l1, div_eq_inv_mul]; ring
  rw [e]; exact l4
private lemma cs_pt (a : ℝ) (ha : 0 ≤ a) (y : E3) (h : E3 → ℝ) (C : ℝ) (hC : ∀ y, y ≠ 0 → |h y| ≤ C) :
    ‖a / ‖y‖ * h y‖ ≤ a / ‖y‖ * C := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg ha (norm_nonneg y))]
    exact mul_le_mul_of_nonneg_left (hC y hy) (div_nonneg ha (norm_nonneg y))
variable (ϱ : MixedState N d) (i j : Fin N)
private abbrev dn (k : ℕ) (s : Fin N → Fin d) (x : Config N) : ℝ := ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖
private lemma cs_int (k : ℕ) (s : Fin N → Fin d) (hf : Integrable (dn ϱ i j k s)) (h : E3 → ℝ) (hh : Adm h) :
    Integrable (fun x ↦ dn ϱ i j k s x * h (x i - x j)) := by
  obtain ⟨hm, C, hC⟩ := hh
  have hxy : Measurable (fun x : Config N ↦ x i - x j) := (measurable_pi_apply i).sub (measurable_pi_apply j)
  have h2 : AEStronglyMeasurable (fun x : Config N ↦ h (x i - x j)) volume := (hm.comp hxy).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun x ↦ dn ϱ i j k s x * h (x i - x j)) volume := hf.aestronglyMeasurable.mul h2
  exact (hf.mul_const C).mono' h3
    (Eventually.of_forall fun x ↦ cs_pt (‖ϱ.wave k s x‖ ^ 2) (sq_nonneg _) (x i - x j) h C hC)
private def cs_term (h : E3 → ℝ) (k : ℕ) : ℝ :=
  ϱ.weight k * ∑ s, ∫ x, dn ϱ i j k s x * h (x i - x j)
private def cs_avg (h : E3 → ℝ) : ℝ := ∑' k, cs_term ϱ i j h k
private lemma cs_term_le (hw : ∀ k, 0 ≤ ϱ.weight k) (hI : ∀ k s, Integrable (dn ϱ i j k s))
    (h : E3 → ℝ) (C : ℝ) (hC : ∀ y, y ≠ 0 → |h y| ≤ C) (k : ℕ) :
    ‖cs_term ϱ i j h k‖ ≤ (ϱ.weight k * ∑ s, ∫ x, dn ϱ i j k s x) * C := by
  have h1 : ∀ s, ‖∫ x, dn ϱ i j k s x * h (x i - x j)‖ ≤ (∫ x, dn ϱ i j k s x) * C := by
    intro s
    have h2 : ‖∫ x, dn ϱ i j k s x * h (x i - x j)‖ ≤ ∫ x, dn ϱ i j k s x * C :=
      norm_integral_le_of_norm_le ((hI k s).mul_const C)
        (Eventually.of_forall fun x ↦ cs_pt (‖ϱ.wave k s x‖ ^ 2) (sq_nonneg _) (x i - x j) h C hC)
    exact h2.trans_eq (integral_mul_const C _)
  unfold cs_term
  rw [norm_mul, Real.norm_of_nonneg (hw k), mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ h1 s)) (hw k)
private lemma cs_summable (hw : ∀ k, 0 ≤ ϱ.weight k) (A : ℝ) (hP : IsPairMean ϱ i j A)
    (h : E3 → ℝ) (hh : Adm h) : Summable (cs_term ϱ i j h) := by
  obtain ⟨_, C, hC⟩ := hh
  exact Summable.of_norm_bounded (hP.2.mul_right C).summable (cs_term_le ϱ i j hw hP.1 h C hC)
private lemma cs_avg_le (hw : ∀ k, 0 ≤ ϱ.weight k) (A : ℝ) (hP : IsPairMean ϱ i j A)
    (h : E3 → ℝ) (C : ℝ) (hC : ∀ y, y ≠ 0 → |h y| ≤ C) : |cs_avg ϱ i j h| ≤ A * C := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (hP.2.mul_right C) (cs_term_le ϱ i j hw hP.1 h C hC)
private lemma cs_avg_lin (hw : ∀ k, 0 ≤ ϱ.weight k) (A : ℝ) (hP : IsPairMean ϱ i j A)
    (h₁ h₂ : E3 → ℝ) (hh₁ : Adm h₁) (hh₂ : Adm h₂) (a b : ℝ) :
    cs_avg ϱ i j (fun y ↦ a * h₁ y + b * h₂ y) = a * cs_avg ϱ i j h₁ + b * cs_avg ϱ i j h₂ := by
  have h3 : ∀ k, cs_term ϱ i j (fun y ↦ a * h₁ y + b * h₂ y) k = a * cs_term ϱ i j h₁ k + b * cs_term ϱ i j h₂ k := by
    intro k
    have h4 : ∀ s, (∫ x, dn ϱ i j k s x * (a * h₁ (x i - x j) + b * h₂ (x i - x j))) =
        a * (∫ x, dn ϱ i j k s x * h₁ (x i - x j)) + b * (∫ x, dn ϱ i j k s x * h₂ (x i - x j)) := by
      intro s
      have i1 := (cs_int ϱ i j k s (hP.1 k s) h₁ hh₁).const_mul a
      have i2 := (cs_int ϱ i j k s (hP.1 k s) h₂ hh₂).const_mul b
      have e : (fun x ↦ dn ϱ i j k s x * (a * h₁ (x i - x j) + b * h₂ (x i - x j))) =
          fun x : Config N ↦ a * (dn ϱ i j k s x * h₁ (x i - x j)) + b * (dn ϱ i j k s x * h₂ (x i - x j)) := by
        funext x; ring
      rw [e]
      refine (integral_add i1 i2).trans ?_
      exact congrArg₂ (· + ·) (integral_const_mul a _) (integral_const_mul b _)
    have h5 : (∑ s, ∫ x, dn ϱ i j k s x * (a * h₁ (x i - x j) + b * h₂ (x i - x j))) =
        a * (∑ s, ∫ x, dn ϱ i j k s x * h₁ (x i - x j)) + b * (∑ s, ∫ x, dn ϱ i j k s x * h₂ (x i - x j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ h4 s
    show ϱ.weight k * (∑ s, ∫ x, dn ϱ i j k s x * (a * h₁ (x i - x j) + b * h₂ (x i - x j))) =
      a * (ϱ.weight k * _) + b * (ϱ.weight k * _)
    rw [h5]; ring
  have s1 : HasSum (cs_term ϱ i j h₁) (cs_avg ϱ i j h₁) := (cs_summable ϱ i j hw A hP h₁ hh₁).hasSum
  have s2 : HasSum (cs_term ϱ i j h₂) (cs_avg ϱ i j h₂) := (cs_summable ϱ i j hw A hP h₂ hh₂).hasSum
  have s3 := (s1.mul_left a).add (s2.mul_left b)
  exact (tsum_congr h3).trans s3.tsum_eq
private lemma cs_avg_one (A : ℝ) (hP : IsPairMean ϱ i j A) : cs_avg ϱ i j (fun _ ↦ 1) = A := by
  refine (tsum_congr fun k ↦ ?_).trans hP.2.tsum_eq
  show ϱ.weight k * (∑ s, ∫ x, dn ϱ i j k s x * 1) = ϱ.weight k * (∑ s, ∫ x, dn ϱ i j k s x)
  simp only [mul_one]
private def rho (F : E3 →L[ℝ] E3) (y : E3) : ℝ := ‖y‖ / ‖F y‖
private lemma adm_rho (F : E3 →L[ℝ] E3) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ y, ‖y‖ ≤ c * ‖F y‖) : Adm (rho F) := by
  have m1 : Measurable (fun y : E3 ↦ ‖y‖) := continuous_norm.measurable
  have m2 : Measurable (fun y : E3 ↦ ‖F y‖) := F.continuous.norm.measurable
  have m3 : Measurable (fun y : E3 ↦ ‖y‖ / ‖F y‖) := m1.div m2
  refine ⟨m3, c, fun y _ ↦ ?_⟩
  show |‖y‖ / ‖F y‖| ≤ c
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact div_le_of_le_mul₀ (norm_nonneg _) hc0 (hc y)
private lemma adm_rho_det (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) : Adm (rho F) := by
  refine adm_rho F ‖((F.toContinuousLinearEquivOfDetNeZero hF).symm : E3 →L[ℝ] E3)‖ (norm_nonneg _) fun y ↦ ?_
  have h := ((F.toContinuousLinearEquivOfDetNeZero hF).symm : E3 →L[ℝ] E3).le_opNorm (F y)
  have h2 : ((F.toContinuousLinearEquivOfDetNeZero hF).symm : E3 →L[ℝ] E3) (F y) = y :=
    (F.toContinuousLinearEquivOfDetNeZero hF).symm_apply_apply y
  rwa [h2] at h
private lemma cs_strain (hw : ∀ k, 0 ≤ ϱ.weight k) (A : ℝ) (hP : IsPairMean ϱ i j A)
    (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) : IsPairMean (strainState F ϱ) i j (cs_avg ϱ i j (rho F)) := by
  refine ⟨fun k s ↦ (pair_integrable_strain F hF (ϱ.wave k) s i j (hP.1 k s)).1, ?_⟩
  have hs : HasSum (cs_term ϱ i j (rho F)) (cs_avg ϱ i j (rho F)) :=
    (cs_summable ϱ i j hw A hP (rho F) (adm_rho_det F hF)).hasSum
  have e : (fun k ↦ (strainState F ϱ).weight k * ∑ s, ∫ x : Config N, ‖(strainState F ϱ).wave k s x‖ ^ 2 / ‖x i - x j‖) =
      cs_term ϱ i j (rho F) := by
    funext k
    have e1 : ∀ s, (∫ x : Config N, ‖strainWave F (ϱ.wave k) s x‖ ^ 2 / ‖x i - x j‖) =
        ∫ x, dn ϱ i j k s x * rho F (x i - x j) := by
      intro s
      rw [pair_integral_strain F hF (ϱ.wave k) s i j]
      have e2 : (fun x : Config N ↦ ‖ϱ.wave k s x‖ ^ 2 / ‖F (x i - x j)‖) =
          fun x ↦ dn ϱ i j k s x * rho F (x i - x j) := by
        funext x
        refine cs_ratio (‖ϱ.wave k s x‖ ^ 2) ‖x i - x j‖ ‖F (x i - x j)‖ fun h0 ↦ ?_
        rw [norm_eq_zero.1 h0, map_zero, norm_zero]
      rw [e2]
    show ϱ.weight k * (∑ s, ∫ x : Config N, ‖strainWave F (ϱ.wave k) s x‖ ^ 2 / ‖x i - x j‖) =
      ϱ.weight k * (∑ s, ∫ x, dn ϱ i j k s x * rho F (x i - x j))
    rw [Finset.sum_congr rfl fun s _ ↦ e1 s]
  rw [← e] at hs
  exact hs
private lemma cs_functional (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (U : ℝ)
    (h : IsCoulombEnergy sys ϱ U) : ∃ (T : (E3 → ℝ) → ℝ) (K : ℝ), Fnl T K ∧ T (fun _ ↦ 1) = U ∧
      ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → IsCoulombEnergy sys (strainState F ϱ) (T (rho F)) := by
  obtain ⟨A, hA, hU⟩ := h
  have hw := hϱ.weight_nonneg
  refine ⟨fun h ↦ ∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * cs_avg ϱ i j h,
    ∑ i, ∑ j ∈ Finset.Ioi i, |sys.coupling i j| * A i j, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h₁ h₂ hh₁ hh₂ a b
    show ∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * cs_avg ϱ i j (fun y ↦ a * h₁ y + b * h₂ y) =
      a * (∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * cs_avg ϱ i j h₁) +
        b * (∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * cs_avg ϱ i j h₂)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [cs_avg_lin ϱ i j hw (A i j) (hA i j (Finset.mem_Ioi.1 hj)) h₁ h₂ hh₁ hh₂ a b]
    ring
  · intro h C hC
    show |∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * cs_avg ϱ i j h| ≤ C * ∑ i, ∑ j ∈ Finset.Ioi i, |sys.coupling i j| * A i j
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have k := mul_le_mul_of_nonneg_left (cs_avg_le ϱ i j hw (A i j) (hA i j (Finset.mem_Ioi.1 hj)) h C hC)
      (abs_nonneg (sys.coupling i j))
    rw [abs_mul]
    linarith
  · show ∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * cs_avg ϱ i j (fun _ ↦ 1) = U
    rw [hU]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [cs_avg_one ϱ i j (A i j) (hA i j (Finset.mem_Ioi.1 hj))]
  · intro F hF
    exact ⟨fun i j ↦ cs_avg ϱ i j (rho F), fun i j hij ↦ cs_strain ϱ i j hw (A i j) (hA i j hij) F hF, rfl⟩
private abbrev sg (b : Fin 3) : E3 := EuclideanSpace.single b (1 : ℝ)
private lemma nsq (y : E3) : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := EuclideanSpace.real_norm_sq_eq y
private def mE (a b c e : Fin 3) (y : E3) : ℝ := mf (fun i ↦ y i) ‖y‖ a b c e
private lemma adm_coord (a : Fin 3) : Adm (fun y : E3 ↦ y a / ‖y‖) := by
  have m0 : Measurable (fun y : E3 ↦ y a) := by
    first
      | exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
      | fun_prop
  have m1 : Measurable (fun y : E3 ↦ ‖y‖) := continuous_norm.measurable
  have m2 : Measurable (fun y : E3 ↦ y a / ‖y‖) := m0.div m1
  refine ⟨m2, 1, fun y _ ↦ ?_⟩
  show |y a / ‖y‖| ≤ 1
  have h : ‖(y a : ℝ)‖ ≤ ‖y‖ := PiLp.norm_apply_le y a
  rw [Real.norm_eq_abs] at h
  rw [abs_div, abs_of_nonneg (norm_nonneg y)]
  exact div_le_one_of_le₀ h (norm_nonneg y)
private lemma adm_mf (a b c e : Fin 3) : Adm (mE a b c e) := by
  have h := adm_lin (adm_mul (adm_mul (adm_coord a) (adm_coord b)) (adm_mul (adm_coord c) (adm_coord e)))
    (adm_mul (adm_coord b) (adm_coord e)) 3 (-(if a = c then 1 else 0))
  have e1 : mE a b c e =
      fun y : E3 ↦ 3 * (y a / ‖y‖ * (y b / ‖y‖) * (y c / ‖y‖ * (y e / ‖y‖))) +
        (-(if a = c then 1 else 0)) * (y b / ‖y‖ * (y e / ‖y‖)) := by
    funext y
    show 3 * (y a / ‖y‖) * (y b / ‖y‖) * (y c / ‖y‖) * (y e / ‖y‖) - (if a = c then 1 else 0) * (y b / ‖y‖) * (y e / ‖y‖) = _
    ring
  rw [e1]
  exact h
private def qf (Y : E3 →L[ℝ] E3) (y : E3) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ e, mE a b c e y * Y (sg b) a * Y (sg e) c
private lemma adm_qf (Y : E3 →L[ℝ] E3) : Adm (qf Y) := by
  have h : Adm (fun y : E3 ↦ ∑ a, ∑ b, ∑ c, ∑ e, mE a b c e y * Y (sg b) a * Y (sg e) c) :=
    adm_sum _ fun a ↦ adm_sum _ fun b ↦ adm_sum _ fun c ↦ adm_sum _ fun e ↦ adm_mulc (adm_mulc (adm_mf a b c e) _) _
  exact h
private lemma cs_coord (Y : E3 →L[ℝ] E3) (y : E3) (a : Fin 3) :
    (Y y) a = ∑ b, Y (sg b) a * y b := by
  have h2 : y = y 0 • sg 0 + y 1 • sg 1 + y 2 • sg 2 := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
    rw [Fin.sum_univ_three] at h
    first
      | (simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h; exact h.symm)
      | simpa using h.symm
      | (ext i; fin_cases i <;> simp)
  have h3 : (Y y) a = (Y (y 0 • sg 0 + y 1 • sg 1 + y 2 • sg 2)) a := congrArg (fun z : E3 ↦ (Y z) a) h2
  rw [h3, map_add, map_add, map_smul, map_smul, map_smul, Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
private lemma cs_apply (Y : E3 →L[ℝ] E3) (ε : ℝ) (y : E3) : (1 + ε • Y) y = y + ε • Y y := by
  first
    | rfl
    | (simp; done)
private lemma cs_near (Y : E3 →L[ℝ] E3) (ε : ℝ) (h : |ε| * ‖Y‖ ≤ 1 / 8) (y : E3) : ‖y‖ ≤ 2 * ‖(1 + ε • Y) y‖ := by
  rw [cs_apply]
  have h1 : ‖ε • Y y‖ ≤ 1 / 8 * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ε| * ‖Y y‖ ≤ |ε| * (‖Y‖ * ‖y‖) := mul_le_mul_of_nonneg_left (Y.le_opNorm y) (abs_nonneg ε)
      _ = |ε| * ‖Y‖ * ‖y‖ := by ring
      _ ≤ 1 / 8 * ‖y‖ := mul_le_mul_of_nonneg_right h (norm_nonneg y)
  have h2 : ‖y‖ ≤ ‖y + ε • Y y‖ + ‖ε • Y y‖ := by
    have h3 := norm_sub_le (y + ε • Y y) (ε • Y y)
    rwa [add_sub_cancel_right] at h3
  linarith [norm_nonneg y, norm_nonneg (y + ε • Y y)]
private lemma cs_normsq (Y : E3 →L[ℝ] E3) (ε : ℝ) (y : E3) :
    ‖(1 + ε • Y) y‖ ^ 2 = ‖y‖ ^ 2 + 2 * ε * (∑ i, y i * (Y y) i) + ε ^ 2 * ‖Y y‖ ^ 2 := by
  rw [cs_apply, nsq (y + ε • Y y), nsq y, nsq (Y y)]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
private lemma cs_point (Y : E3 →L[ℝ] E3) (ε : ℝ) (hε : ε ≠ 0) (ht : |ε| * ‖Y‖ ≤ 1 / 8) (y : E3) (hy : y ≠ 0) :
    |(ε ^ 2)⁻¹ * (rho (1 + ε • Y) y + rho (1 + (-ε) • Y) y - 2) - qf Y y| ≤ 541 * ‖Y‖ ^ 3 * |ε| := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have ht' : |(-ε)| * ‖Y‖ ≤ 1 / 8 := by rw [abs_neg]; exact ht
  have n1 := cs_near Y ε ht y
  have n2 := cs_near Y (-ε) ht' y
  have e1 := cs_normsq Y ε y
  have e2 := cs_normsq Y (-ε) y
  have hY : ‖Y y‖ ≤ ‖Y‖ * ‖y‖ := Y.le_opNorm y
  have hq : ‖Y y‖ ^ 2 ≤ ‖Y‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hY 2
  have hp : |∑ i, y i * (Y y) i| ≤ ‖Y‖ * ‖y‖ ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ y i) (fun i ↦ (Y y) i)
    have c1 : (∑ i, y i ^ 2) = ‖y‖ ^ 2 := (nsq y).symm
    have c2 : (∑ i, (Y y) i ^ 2) = ‖Y y‖ ^ 2 := (nsq (Y y)).symm
    have c3 : (∑ i, y i * (Y y) i) ^ 2 ≤ ‖y‖ ^ 2 * ‖Y y‖ ^ 2 := by rw [← c1, ← c2]; exact c
    refine c3.trans ((mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans_eq ?_)
    ring
  have k : qf Y y = 3 * ((∑ i, y i * (Y y) i) / ‖y‖ ^ 2) ^ 2 - ‖Y y‖ ^ 2 / ‖y‖ ^ 2 := by
    rw [nsq (Y y)]
    exact mf_quad (fun i ↦ y i) (fun i ↦ (Y y) i) ‖y‖ (fun a b ↦ Y (sg b) a) (cs_coord Y y)
  rw [k]
  exact cs_real ‖y‖ (∑ i, y i * (Y y) i) (‖Y y‖ ^ 2) ‖(1 + ε • Y) y‖ ‖(1 + (-ε) • Y) y‖ ‖Y‖ ε hn (norm_nonneg Y) hε hp
    (sq_nonneg _) hq (by linarith) (by linarith) e1 (by rw [e2]; ring) ht
private lemma fnl_lim (H : Fnl T K) (Y : E3 →L[ℝ] E3) :
    Tendsto (fun ε : ℝ ↦ (T (rho (1 + ε • Y)) + T (rho (1 + (-ε) • Y)) - 2 * T (fun _ ↦ 1)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (T (qf Y))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have c1 : Tendsto (fun ε : ℝ ↦ 541 * ‖Y‖ ^ 3 * |ε| * K) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun ε : ℝ ↦ 541 * ‖Y‖ ^ 3 * |ε| * K) := (continuous_const.mul continuous_abs).mul continuous_const
    exact (c.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c2 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| * ‖Y‖ < 1 / 8 := by
    have c : Continuous (fun ε : ℝ ↦ |ε| * ‖Y‖) := continuous_abs.mul continuous_const
    have c3 : Tendsto (fun ε : ℝ ↦ |ε| * ‖Y‖) (𝓝[≠] 0) (𝓝 0) := (c.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact c3.eventually (gt_mem_nhds (by norm_num))
  refine squeeze_zero_norm' ?_ c1
  filter_upwards [c2, self_mem_nhdsWithin] with ε h1 h2
  have h3 : ε ≠ 0 := h2
  have h4 : |(-ε)| * ‖Y‖ ≤ 1 / 8 := by rw [abs_neg]; exact h1.le
  rw [Real.norm_eq_abs]
  exact fnl_combo H (rho (1 + ε • Y)) (rho (1 + (-ε) • Y)) (qf Y) (adm_rho _ 2 (by norm_num) (cs_near Y ε h1.le))
    (adm_rho _ 2 (by norm_num) (cs_near Y (-ε) h4)) (adm_qf Y) ε (541 * ‖Y‖ ^ 3 * |ε|) (cs_point Y ε h3 h1.le)
private lemma fnl_quad (H : Fnl T K) (Y : E3 →L[ℝ] E3) :
    quad (fun a b c e ↦ T (mE a b c e)) Y = T (qf Y) := by
  have s := fnl_sum4 H (fun a b c e (y : E3) ↦ mE a b c e y * Y (sg b) a * Y (sg e) c)
    (fun a b c e ↦ adm_mulc (adm_mulc (adm_mf a b c e) _) _)
  refine Eq.trans ?_ s.symm
  unfold quad
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  have m1 := fnl_mul H _ (adm_mf a b c e) (Y (sg b) a)
  have m2 := fnl_mul H _ (adm_mulc (adm_mf a b c e) (Y (sg b) a)) (Y (sg e) c)
  exact (m2.trans (congrArg (· * Y (sg e) c) m1)).symm

/-- The Coulomb energy of the strained states, and its second differences. -/
theorem coulomb_strain (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (U : ℝ) (h : IsCoulombEnergy sys ϱ U) :
    ∃ (Uf : (E3 →L[ℝ] E3) → ℝ) (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ), Uf 1 = U ∧
      (∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → IsCoulombEnergy sys (strainState F ϱ) (Uf F)) ∧
      (∀ Y : E3 →L[ℝ] E3, Tendsto (fun ε : ℝ ↦ (Uf (1 + ε • Y) + Uf (1 + (-ε) • Y) - 2 * U) / ε ^ 2) (𝓝[≠] 0) (𝓝 (quad M Y))) ∧
      ∑ a, ∑ b, M a b a b = 0 ∧ ∑ a, ∑ b, M a a b b = 2 * U ∧ ∑ a, ∑ b, M a b b a = 2 * U := by
  obtain ⟨T, K, H, h1, hF⟩ := cs_functional sys D ϱ hϱ U h
  refine ⟨fun F ↦ T (rho F), fun a b c e ↦ T (mE a b c e), ?_, hF, fun Y ↦ ?_, ?_, ?_, ?_⟩
  · show T (rho 1) = U
    rw [← h1]
    refine fnl_congr H _ _ (adm_rho 1 1 zero_le_one fun y ↦ ?_) (adm_const 1) fun y hy ↦ ?_
    · show ‖y‖ ≤ 1 * ‖y‖
      rw [one_mul]
    · show ‖y‖ / ‖y‖ = 1
      exact div_self (norm_ne_zero_iff.2 hy)
  · have k := fnl_lim H Y
    rw [h1] at k
    rw [fnl_quad H Y]
    exact k
  · have k := fnl_trace H (fun a b ↦ mE a b a b) (fun a b ↦ adm_mf a b a b) 0 fun y hy ↦
      (mf_tr (fun i ↦ y i) ‖y‖ (norm_pos_iff.2 hy) (nsq y)).1
    rw [zero_mul] at k
    exact k
  · have k := fnl_trace H (fun a b ↦ mE a a b b) (fun a b ↦ adm_mf a a b b) 2 fun y hy ↦
      (mf_tr (fun i ↦ y i) ‖y‖ (norm_pos_iff.2 hy) (nsq y)).2.1
    rw [h1] at k
    exact k
  · have k := fnl_trace H (fun a b ↦ mE a b b a) (fun a b ↦ adm_mf a b b a) 2 fun y hy ↦
      (mf_tr (fun i ↦ y i) ‖y‖ (norm_pos_iff.2 hy) (nsq y)).2.2
    rw [h1] at k
    exact k

end StiffnessLimit
