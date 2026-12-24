/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # Quadratic forms of strains and their averages over directions -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-- The quadratic form `∑ M_{abcd} Y_{ab} Y_{cd}` of a strain `Y`. -/
def quad (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Y : E3 →L[ℝ] E3) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ e, M a b c e * Y (EuclideanSpace.single b (1 : ℝ)) a * Y (EuclideanSpace.single e (1 : ℝ)) c

/-! ### Exponents of the trigonometric monomials -/

private theorem all3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ a, p a
  | 0 => h0
  | 1 => h1
  | 2 => h2

private def eC : Fin 3 → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0

private def eS : Fin 3 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0

private def eZ : Fin 3 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1

private def eR : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 0

private def sg : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1

private def qq : Fin 3 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => 0

private def dl (a b : Fin 3) : ℝ := if a = b then 1 else 0

private def kk (a c : Fin 3) : Fin 4 → ℝ
  | 0 => sg a * sg c
  | 1 => sg a * qq c
  | 2 => qq a * sg c
  | 3 => qq a * qq c

private def kP (a c : Fin 3) : Fin 4 → ℕ
  | 0 => eZ a + eZ c
  | 1 => eZ a
  | 2 => eZ c
  | 3 => 0

private def kQ (a c : Fin 3) : Fin 4 → ℕ
  | 0 => eR a + eR c
  | 1 => eR a
  | 2 => eR c
  | 3 => 0

private def kC (a c : Fin 3) : Fin 4 → ℕ
  | 0 => eC a + eC c
  | 1 => eC a + eS c
  | 2 => eS a + eC c
  | 3 => eS a + eS c

private def kS (a c : Fin 3) : Fin 4 → ℕ
  | 0 => eS a + eS c
  | 1 => eS a + eC c
  | 2 => eC a + eS c
  | 3 => eC a + eC c

private def kX : Fin 4 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 0

private def kY : Fin 4 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

private abbrev I4 := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-! ### One-dimensional integrals -/

private def Wi (p q : ℕ) : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ p * Real.sin φ ^ q

private def Vi (k l : ℕ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k * Real.cos θ ^ l * Real.sin θ

/-- The derivative of `FF`, with `s = sin x`, `c = cos x`. -/
private def GG (a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 s c : ℝ) : ℝ :=
  a + b1 * (c ^ 2 - s ^ 2) + b2 * (c ^ 4 - 3 * s ^ 2 * c ^ 2) + c1 * c + 3 * c3 * s ^ 2 * c + 5 * c5 * s ^ 4 * c
    - s * (k1 + 2 * k2 * c + 3 * k3 * c ^ 2 + 4 * k4 * c ^ 3 + 5 * k5 * c ^ 4)

private def FF (a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 x : ℝ) : ℝ :=
  a * x + b1 * (Real.sin x * Real.cos x) + b2 * (Real.sin x * Real.cos x ^ 3) + c1 * Real.sin x
    + c3 * Real.sin x ^ 3 + c5 * Real.sin x ^ 5 + k1 * Real.cos x + k2 * Real.cos x ^ 2 + k3 * Real.cos x ^ 3
    + k4 * Real.cos x ^ 4 + k5 * Real.cos x ^ 5

private theorem FF_deriv (a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 x : ℝ) :
    HasDerivAt (FF a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5)
      (GG a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 (Real.sin x) (Real.cos x)) x := by
  have hs := Real.hasDerivAt_sin x
  have hc := Real.hasDerivAt_cos x
  have h := (((((((((((hasDerivAt_id' x).const_mul a).add ((hs.mul hc).const_mul b1)).add
    ((hs.mul (hc.pow 3)).const_mul b2)).add (hs.const_mul c1)).add ((hs.pow 3).const_mul c3)).add
    ((hs.pow 5).const_mul c5)).add (hc.const_mul k1)).add ((hc.pow 2).const_mul k2)).add
    ((hc.pow 3).const_mul k3)).add ((hc.pow 4).const_mul k4)).add ((hc.pow 5).const_mul k5)
  refine HasDerivAt.congr_deriv (f := FF a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5) h ?_
  simp only [GG, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem W_of (p q : ℕ) (a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 : ℝ)
    (h : ∀ s c : ℝ, s ^ 2 + c ^ 2 = 1 → c ^ p * s ^ q = GG a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 s c) :
    Wi p q = 2 * Real.pi * a := by
  have hc : Continuous fun x : ℝ ↦ Real.cos x ^ p * Real.sin x ^ q := by fun_prop
  have h1 : Wi p q = FF a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 (2 * Real.pi) - FF a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (FF_deriv a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 x).congr_deriv
        (h _ _ (Real.sin_sq_add_cos_sq x)).symm) (hc.intervalIntegrable _ _)
  rw [h1]
  simp only [FF, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  ring

private theorem V_of (k l : ℕ) (a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 : ℝ)
    (h : ∀ s c : ℝ, s ^ 2 + c ^ 2 = 1 → s ^ k * c ^ l * s = GG a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 s c) :
    Vi k l = Real.pi * a - 2 * k1 - 2 * k3 - 2 * k5 := by
  have hc : Continuous fun x : ℝ ↦ Real.sin x ^ k * Real.cos x ^ l * Real.sin x := by fun_prop
  have h1 : Vi k l = FF a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 Real.pi - FF a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (FF_deriv a b1 b2 c1 c3 c5 k1 k2 k3 k4 k5 x).congr_deriv
        (h _ _ (Real.sin_sq_add_cos_sq x)).symm) (hc.intervalIntegrable _ _)
  rw [h1]
  simp only [FF, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
  ring

private theorem W00 : Wi 0 0 = 2 * Real.pi * 1 :=
  (W_of 0 0 1 0 0 0 0 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem W10 : Wi 1 0 = 0 :=
  (W_of 1 0 0 0 0 1 0 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem W01 : Wi 0 1 = 0 :=
  (W_of 0 1 0 0 0 0 0 0 (-1) 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem W20 : Wi 2 0 = 2 * Real.pi * (1/2) :=
  (W_of 2 0 (1/2) (1/2) 0 0 0 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (1/2) * h).trans (by ring)
private theorem W02 : Wi 0 2 = 2 * Real.pi * (1/2) :=
  (W_of 0 2 (1/2) (-1/2) 0 0 0 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (1/2) * h).trans (by ring)
private theorem W11 : Wi 1 1 = 0 :=
  (W_of 1 1 0 0 0 0 0 0 0 (-1/2) 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem W30 : Wi 3 0 = 0 :=
  (W_of 3 0 0 0 0 1 (-1/3) 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (c) * h).trans (by ring)
private theorem W21 : Wi 2 1 = 0 :=
  (W_of 2 1 0 0 0 0 0 0 0 0 (-1/3) 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem W12 : Wi 1 2 = 0 :=
  (W_of 1 2 0 0 0 0 (1/3) 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem W03 : Wi 0 3 = 0 :=
  (W_of 0 3 0 0 0 0 0 0 (-1) 0 (1/3) 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (s) * h).trans (by ring)
private theorem W40 : Wi 4 0 = 2 * Real.pi * (3/8) :=
  (W_of 4 0 (3/8) (3/8) (1/4) 0 0 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (3*c^2/4 + 3/8) * h).trans (by ring)
private theorem W31 : Wi 3 1 = 0 :=
  (W_of 3 1 0 0 0 0 0 0 0 0 0 (-1/4) 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem W22 : Wi 2 2 = 2 * Real.pi * (1/8) :=
  (W_of 2 2 (1/8) (1/8) (-1/4) 0 0 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (c^2/4 + 1/8) * h).trans (by ring)
private theorem W13 : Wi 1 3 = 0 :=
  (W_of 1 3 0 0 0 0 0 0 0 (-1/2) 0 (1/4) 0 fun s c h ↦ by
    simp only [GG]; linear_combination (c*s) * h).trans (by ring)
private theorem W04 : Wi 0 4 = 2 * Real.pi * (3/8) :=
  (W_of 0 4 (3/8) (-5/8) (1/4) 0 0 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (-c^2/4 + s^2 + 3/8) * h).trans (by ring)
private theorem V40 : Vi 4 0 = 16/15 :=
  (V_of 4 0 0 0 0 0 0 0 (-1) 0 (2/3) 0 (-1/5) fun s c h ↦ by
    simp only [GG]; linear_combination (-c^2*s + s^3 + s) * h).trans (by ring)
private theorem V31 : Vi 3 1 = 0 :=
  (V_of 3 1 0 0 0 0 0 (1/5) 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem V22 : Vi 2 2 = 4/15 :=
  (V_of 2 2 0 0 0 0 0 0 0 0 (-1/3) 0 (1/5) fun s c h ↦ by
    simp only [GG]; linear_combination (c^2*s) * h).trans (by ring)
private theorem V13 : Vi 1 3 = 0 :=
  (V_of 1 3 0 0 0 0 (1/3) (-1/5) 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (c*s^2) * h).trans (by ring)
private theorem V04 : Vi 0 4 = 2/5 :=
  (V_of 0 4 0 0 0 0 0 0 0 0 0 0 (-1/5) fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem V20 : Vi 2 0 = 4/3 :=
  (V_of 2 0 0 0 0 0 0 0 (-1) 0 (1/3) 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (s) * h).trans (by ring)
private theorem V11 : Vi 1 1 = 0 :=
  (V_of 1 1 0 0 0 0 (1/3) 0 0 0 0 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)
private theorem V02 : Vi 0 2 = 2/3 :=
  (V_of 0 2 0 0 0 0 0 0 0 0 (-1/3) 0 0 fun s c h ↦ by
    simp only [GG]; linear_combination (0) * h).trans (by ring)

/-! ### The averages of the monomials, 81 cases each -/

private theorem key1 : ∀ a b c e : Fin 3,
    Vi (eR a + eR b + eR c + eR e) (eZ a + eZ b + eZ c + eZ e) *
      Wi (eC a + eC b + eC c + eC e) (eS a + eS b + eS c + eS e)
      = 4 * Real.pi / 15 * (dl a b * dl c e + dl a c * dl b e + dl a e * dl b c) := by
  refine all3 ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;>
    simp only [eR, eZ, eC, eS, dl, Nat.reduceAdd, Fin.isValue, Fin.reduceEq, ↓reduceIte, W00, W10, W01, W20, W02, W11,
      W30, W21, W12, W03, W40, W31, W22, W13, W04, V40, V31, V22, V13, V04, V20, V11, V02] <;> ring

private theorem key2 : ∀ a b c e : Fin 3,
    sg a * sg c * (Vi (eZ a + eZ c + (eR b + eR e)) (eR a + eR c + (eZ b + eZ e)) *
        Wi (eC a + eC c + (eC b + eC e)) (eS a + eS c + (eS b + eS e))) +
      qq a * qq c * (Vi (0 + (eR b + eR e)) (0 + (eZ b + eZ e)) *
        Wi (eS a + eS c + (eC b + eC e)) (eC a + eC c + (eS b + eS e)))
      = 4 * Real.pi / 15 * (4 * (dl a c * dl b e) - dl a b * dl c e - dl a e * dl b c) := by
  refine all3 ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;>
    simp only [eR, eZ, eC, eS, sg, qq, dl, Nat.reduceAdd, Fin.isValue, Fin.reduceEq, ↓reduceIte, W00, W10, W01, W20,
      W02, W11, W30, W21, W12, W03, W40, W31, W22, W13, W04, V40, V31, V22, V13, V04, V20, V11, V02] <;> ring

private theorem delta1 (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, M a b c e * (dl a b * dl c e + dl a c * dl b e + dl a e * dl b c)
      = ∑ a, ∑ b, (M a a b b + M a b a b + M a b b a) := by
  simp only [Fin.sum_univ_three, dl, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

private theorem delta2 (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, M a b c e * (4 * (dl a c * dl b e) - dl a b * dl c e - dl a e * dl b c)
      = ∑ a, ∑ b, (4 * M a b a b - M a a b b - M a b b a) := by
  simp only [Fin.sum_univ_three, dl, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-! ### Double and triple integrals of sums of monomials -/

private theorem int2 {ι : Type} [Fintype ι] (c : ι → ℝ) (k l p q : ι → ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      ∑ j, c j * ((Real.sin θ ^ k j * Real.cos θ ^ l j * Real.sin θ) * (Real.cos φ ^ p j * Real.sin φ ^ q j))
      = ∑ j, c j * (Vi (k j) (l j) * Wi (p j) (q j)) := by
  have h : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..Real.pi,
      ∑ j, c j * ((Real.sin θ ^ k j * Real.cos θ ^ l j * Real.sin θ) * (Real.cos φ ^ p j * Real.sin φ ^ q j))
      = ∑ j, (c j * Vi (k j) (l j)) * (Real.cos φ ^ p j * Real.sin φ ^ q j) := by
    intro φ
    have hc : ∀ j, Continuous fun θ : ℝ ↦
        c j * ((Real.sin θ ^ k j * Real.cos θ ^ l j * Real.sin θ) * (Real.cos φ ^ p j * Real.sin φ ^ q j)) := by
      intro j; fun_prop
    refine (intervalIntegral.integral_finsetSum fun j _ ↦ (hc j).intervalIntegrable _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    simp only [Vi]
    ring
  have hc : ∀ j, Continuous fun φ : ℝ ↦ (c j * Vi (k j) (l j)) * (Real.cos φ ^ p j * Real.sin φ ^ q j) := by
    intro j; fun_prop
  simp only [h]
  refine (intervalIntegral.integral_finsetSum fun j _ ↦ (hc j).intervalIntegrable _ _).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  simp only [Wi]
  ring

private theorem int3 {ι : Type} [Fintype ι] (c : ι → ℝ) (k l p q r s : ι → ℕ) :
    ∫ χ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      ∑ j, (c j * (Real.cos χ ^ r j * Real.sin χ ^ s j)) *
        ((Real.sin θ ^ k j * Real.cos θ ^ l j * Real.sin θ) * (Real.cos φ ^ p j * Real.sin φ ^ q j))
      = ∑ j, c j * (Vi (k j) (l j) * Wi (p j) (q j) * Wi (r j) (s j)) := by
  have h : ∀ χ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      ∑ j, (c j * (Real.cos χ ^ r j * Real.sin χ ^ s j)) *
        ((Real.sin θ ^ k j * Real.cos θ ^ l j * Real.sin θ) * (Real.cos φ ^ p j * Real.sin φ ^ q j))
      = ∑ j, (c j * (Vi (k j) (l j) * Wi (p j) (q j))) * (Real.cos χ ^ r j * Real.sin χ ^ s j) := by
    intro χ
    refine (int2 (fun j ↦ c j * (Real.cos χ ^ r j * Real.sin χ ^ s j)) k l p q).trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hc : ∀ j, Continuous fun χ : ℝ ↦
      (c j * (Vi (k j) (l j) * Wi (p j) (q j))) * (Real.cos χ ^ r j * Real.sin χ ^ s j) := by
    intro j; fun_prop
  simp only [h]
  refine (intervalIntegral.integral_finsetSum fun j _ ↦ (hc j).intervalIntegrable _ _).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  simp only [Wi]
  ring

/-! ### The integrands as sums of monomials -/

private theorem dyad_apply (m n : E3) (a b : Fin 3) :
    dyad m n (EuclideanSpace.single b (1 : ℝ)) a = n b * m a := by
  simp [dyad, EuclideanSpace.inner_single_right]

private theorem dir_apply (θ φ : ℝ) : ∀ a, dir θ φ a =
    (Real.sin θ ^ eR a * Real.cos θ ^ eZ a) * (Real.cos φ ^ eC a * Real.sin φ ^ eS a) := by
  have h0 : dir θ φ 0 = Real.sin θ * Real.cos φ := by first | rfl | simp [dir, perp]
  have h1 : dir θ φ 1 = Real.sin θ * Real.sin φ := by first | rfl | simp [dir, perp]
  have h2 : dir θ φ 2 = Real.cos θ := by first | rfl | simp [dir, perp]
  refine all3 ?_ ?_ ?_
  · rw [h0]; simp only [eR, eZ, eC, eS]; ring
  · rw [h1]; simp only [eR, eZ, eC, eS]; ring
  · rw [h2]; simp only [eR, eZ, eC, eS]; ring

private theorem perp_apply (θ φ χ : ℝ) : ∀ a, perp θ φ χ a =
    Real.cos χ * (sg a * (Real.sin θ ^ eZ a * Real.cos θ ^ eR a) * (Real.cos φ ^ eC a * Real.sin φ ^ eS a)) +
      Real.sin χ * (qq a * (Real.cos φ ^ eS a * Real.sin φ ^ eC a)) := by
  have h0 : perp θ φ χ 0 = Real.cos χ * (Real.cos θ * Real.cos φ) - Real.sin χ * Real.sin φ := by
    first | rfl | simp [dir, perp]
  have h1 : perp θ φ χ 1 = Real.cos χ * (Real.cos θ * Real.sin φ) + Real.sin χ * Real.cos φ := by
    first | rfl | simp [dir, perp]
  have h2 : perp θ φ χ 2 = -(Real.cos χ * Real.sin θ) := by first | rfl | simp [dir, perp]
  refine all3 ?_ ?_ ?_
  · rw [h0]; simp only [eR, eZ, eC, eS, sg, qq]; ring
  · rw [h1]; simp only [eR, eZ, eC, eS, sg, qq]; ring
  · rw [h2]; simp only [eR, eZ, eC, eS, sg, qq]; ring

private theorem quad_dyad (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (m n : E3) :
    quad M (dyad m n) = ∑ i : I4, M i.1 i.2.1 i.2.2.1 i.2.2.2 * ((n i.2.1 * m i.1) * (n i.2.2.2 * m i.2.2.1)) := by
  simp only [quad, dyad_apply, Fintype.sum_prod_type, mul_assoc]

private theorem quad_sub (M M' : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Y : E3 →L[ℝ] E3) :
    quad (fun a b c e ↦ M' a b c e - M a b c e) Y = quad M' Y - quad M Y := by
  simp only [quad, sub_mul, Finset.sum_sub_distrib]

private theorem dir_integrand (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (φ θ : ℝ) :
    quad M (dyad (dir θ φ) (dir θ φ)) * Real.sin θ = ∑ i : I4, M i.1 i.2.1 i.2.2.1 i.2.2.2 *
      ((Real.sin θ ^ (eR i.1 + eR i.2.1 + eR i.2.2.1 + eR i.2.2.2) *
        Real.cos θ ^ (eZ i.1 + eZ i.2.1 + eZ i.2.2.1 + eZ i.2.2.2) * Real.sin θ) *
        (Real.cos φ ^ (eC i.1 + eC i.2.1 + eC i.2.2.1 + eC i.2.2.2) *
          Real.sin φ ^ (eS i.1 + eS i.2.1 + eS i.2.2.1 + eS i.2.2.2))) := by
  rw [quad_dyad, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dir_apply]
  ring

private theorem pair_integrand (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (χ φ θ : ℝ) :
    quad M (dyad (perp θ φ χ) (dir θ φ)) * Real.sin θ = ∑ j : I4 × Fin 4,
      (M j.1.1 j.1.2.1 j.1.2.2.1 j.1.2.2.2 * kk j.1.1 j.1.2.2.1 j.2 * (Real.cos χ ^ kX j.2 * Real.sin χ ^ kY j.2)) *
      ((Real.sin θ ^ (kP j.1.1 j.1.2.2.1 j.2 + (eR j.1.2.1 + eR j.1.2.2.2)) *
        Real.cos θ ^ (kQ j.1.1 j.1.2.2.1 j.2 + (eZ j.1.2.1 + eZ j.1.2.2.2)) * Real.sin θ) *
        (Real.cos φ ^ (kC j.1.1 j.1.2.2.1 j.2 + (eC j.1.2.1 + eC j.1.2.2.2)) *
          Real.sin φ ^ (kS j.1.1 j.1.2.2.1 j.2 + (eS j.1.2.1 + eS j.1.2.2.2)))) := by
  rw [quad_dyad, Finset.sum_mul]
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_four, dir_apply, perp_apply, kk, kP, kQ, kC, kS, kX, kY]
  ring

theorem dirAverage_quad (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    dirAverage (fun n ↦ quad M (dyad n n)) = (1 / 15) * ∑ a, ∑ b, (M a a b b + M a b a b + M a b b a) := by
  have hπ : (4 * Real.pi)⁻¹ * (4 * Real.pi) = 1 := inv_mul_cancel₀ (mul_ne_zero four_ne_zero Real.pi_ne_zero)
  simp only [dirAverage, dir_integrand]
  refine (congrArg (fun z : ℝ ↦ (4 * Real.pi)⁻¹ * z) (int2 (fun i : I4 ↦ M i.1 i.2.1 i.2.2.1 i.2.2.2)
    (fun i ↦ eR i.1 + eR i.2.1 + eR i.2.2.1 + eR i.2.2.2) (fun i ↦ eZ i.1 + eZ i.2.1 + eZ i.2.2.1 + eZ i.2.2.2)
    (fun i ↦ eC i.1 + eC i.2.1 + eC i.2.2.1 + eC i.2.2.2)
    (fun i ↦ eS i.1 + eS i.2.1 + eS i.2.2.1 + eS i.2.2.2))).trans ?_
  rw [← delta1 M]
  simp only [Fintype.sum_prod_type, key1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  linear_combination (M a b c e * (dl a b * dl c e + dl a c * dl b e + dl a e * dl b c) / 15) * hπ

theorem pairAverage_quad (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    pairAverage (fun m n ↦ quad M (dyad m n)) = (1 / 30) * ∑ a, ∑ b, (4 * M a b a b - M a a b b - M a b b a) := by
  have hπ : (8 * Real.pi ^ 2)⁻¹ * (8 * Real.pi ^ 2) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (OfNat.ofNat_ne_zero 8) (pow_ne_zero 2 Real.pi_ne_zero))
  simp only [pairAverage, pair_integrand]
  refine (congrArg (fun z : ℝ ↦ (8 * Real.pi ^ 2)⁻¹ * z) (int3
    (fun j : I4 × Fin 4 ↦ M j.1.1 j.1.2.1 j.1.2.2.1 j.1.2.2.2 * kk j.1.1 j.1.2.2.1 j.2)
    (fun j ↦ kP j.1.1 j.1.2.2.1 j.2 + (eR j.1.2.1 + eR j.1.2.2.2))
    (fun j ↦ kQ j.1.1 j.1.2.2.1 j.2 + (eZ j.1.2.1 + eZ j.1.2.2.2))
    (fun j ↦ kC j.1.1 j.1.2.2.1 j.2 + (eC j.1.2.1 + eC j.1.2.2.2))
    (fun j ↦ kS j.1.1 j.1.2.2.1 j.2 + (eS j.1.2.1 + eS j.1.2.2.2))
    (fun j ↦ kX j.2) (fun j ↦ kY j.2))).trans ?_
  rw [← delta2 M]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, kk, kP, kQ, kC, kS, kX, kY, W20, W11, W02, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  linear_combination ((8 * Real.pi ^ 2)⁻¹ * M a b c e * Real.pi) * key2 a b c e +
    (M a b c e * (4 * (dl a c * dl b e) - dl a b * dl c e - dl a e * dl b c) / 30) * hπ

theorem dirAverage_mono (M M' : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (h : ∀ Y, quad M Y ≤ quad M' Y) :
    dirAverage (fun n ↦ quad M (dyad n n)) ≤ dirAverage (fun n ↦ quad M' (dyad n n)) := by
  have h0 : 0 ≤ dirAverage (fun n ↦ quad (fun a b c e ↦ M' a b c e - M a b c e) (dyad n n)) := by
    unfold dirAverage
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ ↦ ?_
    refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ ?_
    refine mul_nonneg ?_ (Real.sin_nonneg_of_mem_Icc hθ)
    exact (sub_nonneg.2 (h _)).trans_eq (quad_sub M M' _).symm
  have h1 : dirAverage (fun n ↦ quad (fun a b c e ↦ M' a b c e - M a b c e) (dyad n n))
      = dirAverage (fun n ↦ quad M' (dyad n n)) - dirAverage (fun n ↦ quad M (dyad n n)) := by
    rw [dirAverage_quad, dirAverage_quad, dirAverage_quad, ← mul_sub]
    simp only [← Finset.sum_sub_distrib]
    refine congrArg (fun z : ℝ ↦ 1 / 15 * z) (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    ring
  rw [h1] at h0
  exact sub_nonneg.1 h0

theorem pairAverage_mono (M M' : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (h : ∀ Y, quad M Y ≤ quad M' Y) :
    pairAverage (fun m n ↦ quad M (dyad m n)) ≤ pairAverage (fun m n ↦ quad M' (dyad m n)) := by
  have h0 : 0 ≤ pairAverage (fun m n ↦ quad (fun a b c e ↦ M' a b c e - M a b c e) (dyad m n)) := by
    unfold pairAverage
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun χ _ ↦ ?_
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ ↦ ?_
    refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ ?_
    refine mul_nonneg ?_ (Real.sin_nonneg_of_mem_Icc hθ)
    exact (sub_nonneg.2 (h _)).trans_eq (quad_sub M M' _).symm
  have h1 : pairAverage (fun m n ↦ quad (fun a b c e ↦ M' a b c e - M a b c e) (dyad m n))
      = pairAverage (fun m n ↦ quad M' (dyad m n)) - pairAverage (fun m n ↦ quad M (dyad m n)) := by
    rw [pairAverage_quad, pairAverage_quad, pairAverage_quad, ← mul_sub]
    simp only [← Finset.sum_sub_distrib]
    refine congrArg (fun z : ℝ ↦ 1 / 30 * z) (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    ring
  rw [h1] at h0
  exact sub_nonneg.1 h0

end StiffnessLimit
