/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainGradient
public import StiffnessLimit.Proofs.StrainNorm

/-! # The minimum principle for the resolvent of a strained operator -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### Real arithmetic -/

private theorem bound_aux (c r s : ℝ) (hr : 0 < r) (a m p l L : ℝ) (hL : l ≤ L)
    (hp : |p| ≤ a * m) (e : c ^ 2 * L + r * a ^ 2 = (s - r) * p) :
    4 * r * c ^ 2 * l ≤ (s - r) ^ 2 * m ^ 2 := by
  have h1 : (s - r) * p ≤ |s - r| * (a * m) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
  have h2 : 4 * r * ((s - r) * p) ≤ 4 * r * (|s - r| * (a * m)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 4 * r * c ^ 2 * l ≤ 4 * r * c ^ 2 * L := mul_le_mul_of_nonneg_left hL (by positivity)
  have h4 : 0 ≤ (2 * r * a - |s - r| * m) ^ 2 := sq_nonneg _
  have h5 : |s - r| ^ 2 = (s - r) ^ 2 := sq_abs _
  have h6 : 4 * r * c ^ 2 * L + 4 * r ^ 2 * a ^ 2 = 4 * r * ((s - r) * p) := by rw [← e]; ring
  have h7 : (2 * r * a - |s - r| * m) ^ 2 =
      4 * r ^ 2 * a ^ 2 - 4 * r * (|s - r| * (a * m)) + (s - r) ^ 2 * m ^ 2 := by
    rw [← h5]; ring
  linarith

private theorem div_aux (r c s m x : ℝ) (hr : 0 < r) (hc : 0 < c)
    (h : 4 * r * c ^ 2 * x ≤ (s - r) ^ 2 * m ^ 2) :
    x ≤ (s - r) ^ 2 * m ^ 2 / (4 * r * c ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem final_aux (b r a G U e S1 p G' U' sf : ℝ) (hr : 0 < r)
    (A : b ^ 2 * S1 + r * p = a) (B : b ^ 2 * G' + r * U' = e)
    (C : b ^ 2 * G + r * U = a) (S : 2 * S1 ≤ sf + G') (Q : 2 * p ≤ U + U') :
    a - e ≤ b ^ 2 * (sf - G) := by
  have S' := mul_le_mul_of_nonneg_left S (sq_nonneg b)
  have Q' := mul_le_mul_of_nonneg_left Q hr.le
  linarith

private theorem sums_aux {f g h : Fin 3 → ℝ} (H : ∀ α, 2 * f α ≤ g α + h α) :
    2 * ∑ α, f α ≤ ∑ α, g α + ∑ α, h α := by
  simp only [Fin.sum_univ_three]
  linarith [H 0, H 1, H 2]

private theorem re_aux (c r : ℝ) (f : Fin 3 → ℂ) (a b : ℂ)
    (h : (c : ℂ) ^ 2 * ∑ α, f α + (r : ℂ) * a = b) :
    c ^ 2 * ∑ α, (f α).re + r * a.re = b.re := by
  have h' := congrArg Complex.re h
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h'
  rw [← h', Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Complex.add_re]

/-! ### The abstract statement on continuity in a Hilbert space -/

private theorem norm_sub_sq_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    ‖x - y‖ ^ 2 = (inner ℂ x x).re - (inner ℂ x y).re - (inner ℂ y x).re + (inner ℂ y y).re := by
  have h : (inner ℂ (x - y) (x - y)).re = ‖x - y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x - y)
  rw [← h]
  simp only [inner_sub_left, inner_sub_right, Complex.sub_re]
  ring

private theorem diff_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : ℝ)
    (U : ℝ → H) (G : ℝ → Fin 3 → H) (Ψ : H)
    (E : ∀ r s : ℝ, 0 < r → 0 < s →
      c ^ 2 * ∑ α, (inner ℂ (G r α) (G s α)).re + s * (inner ℂ (U r) (U s)).re = (inner ℂ (U r) Ψ).re)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    c ^ 2 * ∑ α, ‖G r α - G s α‖ ^ 2 + r * ‖U r - U s‖ ^ 2 =
      (s - r) * (inner ℂ (U r - U s) (U s)).re := by
  have e1 := E r r hr hr
  have e2 := E s r hs hr
  have e3 := E r s hr hs
  have e4 := E s s hs hs
  simp only [Fin.sum_univ_three] at e1 e2 e3 e4
  simp only [Fin.sum_univ_three, norm_sub_sq_aux, inner_sub_left, Complex.sub_re]
  linarith

private theorem cont_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : ℝ) (hc : 0 < c)
    (U : ℝ → H) (G : ℝ → Fin 3 → H) (Ψ : H)
    (E : ∀ r s : ℝ, 0 < r → 0 < s →
      c ^ 2 * ∑ α, (inner ℂ (G r α) (G s α)).re + s * (inner ℂ (U r) (U s)).re = (inner ℂ (U r) Ψ).re)
    (β γ : Fin 3) : ContinuousOn (fun r ↦ (inner ℂ (G r β) (G r γ)).re) (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have key : ∀ β, Tendsto (fun r ↦ G r β) (𝓝[Ioi 0] s) (𝓝 (G s β)) := by
    intro β
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have c1 : Continuous fun r : ℝ ↦ (s - r) ^ 2 * ‖U s‖ ^ 2 := by fun_prop
    have c2 : Continuous fun r : ℝ ↦ 4 * r * c ^ 2 := by fun_prop
    have hne : 4 * s * c ^ 2 ≠ 0 := by positivity
    have h1 : Tendsto (fun r : ℝ ↦ (s - r) ^ 2 * ‖U s‖ ^ 2 / (4 * r * c ^ 2)) (𝓝 s)
        (𝓝 ((s - s) ^ 2 * ‖U s‖ ^ 2 / (4 * s * c ^ 2))) :=
      Filter.Tendsto.div (c1.tendsto s) (c2.tendsto s) hne
    have h0 : (s - s) ^ 2 * ‖U s‖ ^ 2 / (4 * s * c ^ 2) = 0 := by simp
    have h2 := h1.sqrt
    rw [h0, Real.sqrt_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (h2.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    refine Real.le_sqrt_of_sq_le (div_aux r c s _ _ hr' hc ?_)
    refine bound_aux c r s hr' ‖U r - U s‖ ‖U s‖ (inner ℂ (U r - U s) (U s)).re _
      (∑ α, ‖G r α - G s α‖ ^ 2) ?_ ?_ (diff_aux c U G Ψ E r s hr' hs')
    · exact Finset.single_le_sum (f := fun α ↦ ‖G r α - G s α‖ ^ 2) (fun α _ ↦ sq_nonneg _)
        (Finset.mem_univ β)
    · exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h3 : Tendsto (fun r ↦ inner ℂ (G r β) (G r γ)) (𝓝[Ioi 0] s) (𝓝 (inner ℂ (G s β) (G s γ))) :=
    Filter.Tendsto.inner (𝕜 := ℂ) (key β) (key γ)
  exact (Complex.continuous_re.tendsto _).comp h3

/-! ### Wave functions as elements of a Hilbert space -/

private theorem ip_sum {φ ψ : Wave N d} (hφ : IsL2 φ) (hψ : IsL2 ψ) :
    ip φ ψ = ∑ s, inner ℂ ((hφ s).toLp (φ s)) ((hψ s).toLp (ψ s)) := by
  unfold ip
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hφ s).coeFn_toLp, (hψ s).coeFn_toLp] with x h1 h2
  simp only [h1, h2, RCLike.inner_apply']

private abbrev HS (N d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N → Fin d ↦ Lp ℂ 2 (volume : Measure (Config N)))

open Classical in
private def emb (φ : Wave N d) : HS N d :=
  WithLp.toLp 2 (fun s ↦ if h : MemLp (φ s) 2 volume then h.toLp (φ s) else 0)

private theorem emb_apply (φ : Wave N d) (h : IsL2 φ) (s : Fin N → Fin d) :
    emb φ s = (h s).toLp (φ s) := by
  unfold emb
  exact dif_pos (h s)

private theorem ip_emb {φ ψ : Wave N d} (hφ : IsL2 φ) (hψ : IsL2 ψ) :
    ip φ ψ = inner ℂ (emb φ) (emb ψ) := by
  rw [ip_sum hφ hψ, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [emb_apply φ hφ s, emb_apply ψ hψ s]

private theorem ip_re_comm {φ ψ : Wave N d} (hφ : IsL2 φ) (hψ : IsL2 ψ) :
    (ip φ ψ).re = (ip ψ φ).re := by
  rw [ip_emb hφ hψ, ip_emb hψ hφ]
  exact inner_re_symm (𝕜 := ℂ) _ _

private theorem ip_self (ψ : Wave N d) : ip ψ ψ = ((normSq ψ : ℝ) : ℂ) := by
  unfold ip normSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  show conj (ψ s x) * ψ s x = ((‖ψ s x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem ip_self_re (ψ : Wave N d) : (ip ψ ψ).re = normSq ψ := by
  rw [ip_self, Complex.ofReal_re]

private theorem tendsto_ip (φ : ℕ → Wave N d) (v ω' : Wave N d) (hφ : ∀ n, IsL2 (φ n)) (hv : IsL2 v)
    (hω : IsL2 ω') (h : ∀ s, Tendsto (fun n ↦ eLpNorm (φ n s - v s) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ip (φ n) ω') atTop (𝓝 (ip v ω')) := by
  rw [ip_sum hv hω]
  refine Tendsto.congr (fun n ↦ (ip_sum (hφ n) hω).symm) ?_
  refine tendsto_finsetSum _ fun s _ ↦ ?_
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ φ n s) (fun n ↦ hφ n s) (v s) (hv s)).2 (h s)
  exact Filter.Tendsto.inner (𝕜 := ℂ) h2 tendsto_const_nhds

private theorem isL2_test {D : Set E3} {φ : Wave N d} (h : IsTest D φ) : IsL2 φ := by
  intro s
  exact (h s).1.continuous.memLp_of_hasCompactSupport (h s).2.1

private theorem isL2_partialD {D : Set E3} {φ : Wave N d} (h : IsTest D φ) (i : Fin N) (α : Fin 3) :
    IsL2 (partialD i α φ) := by
  intro s
  have h1 : Continuous (fderiv ℝ (φ s)) :=
    (h s).1.continuous_fderiv (by first | simp | norm_num | decide)
  have h2 : Continuous fun x ↦ fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single α 1)) :=
    h1.clm_apply continuous_const
  have h3 : HasCompactSupport fun x ↦ fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single α 1)) :=
    HasCompactSupport.fderiv_apply (𝕜 := ℝ) (h s).2.1 _
  exact h2.memLp_of_hasCompactSupport h3

/-! ### The theorems -/

/-- The weak equation of a resolvent holds against all functions of the form domain. -/
theorem resolvent_weak (sys : Matter N) (D : Set E3) (i : Fin N) (r : ℝ) (ψ u : Wave N sys.d) (hψ : IsL2 ψ) (g : Fin 3 → Wave N sys.d)
    (hg : IsGradient D i u g) (heq : ∀ φ, IsTest D φ →
      (sys.hbar : ℂ) ^ 2 * ∑ α, ip (partialD i α φ) (g α) + (r : ℂ) * ip φ u = ip φ ψ)
    (v : Wave N sys.d) (h : Fin 3 → Wave N sys.d) (hv : IsGradient D i v h) :
    (sys.hbar : ℂ) ^ 2 * ∑ α, ip (h α) (g α) + (r : ℂ) * ip v u = ip v ψ := by
  obtain ⟨hu2, hg2, -⟩ := hg
  obtain ⟨hv2, hh2, φ, hφ, h1, h2⟩ := hv
  have hφ2 : ∀ n, IsL2 (φ n) := fun n ↦ isL2_test (hφ n)
  have a1 : Tendsto (fun n ↦ ∑ α, ip (partialD i α (φ n)) (g α)) atTop (𝓝 (∑ α, ip (h α) (g α))) :=
    tendsto_finsetSum _ fun α _ ↦ tendsto_ip (fun n ↦ partialD i α (φ n)) (h α) (g α)
      (fun n ↦ isL2_partialD (hφ n) i α) (hh2 α) (hg2 α) (h2 α)
  have a2 : Tendsto (fun n ↦ ip (φ n) u) atTop (𝓝 (ip v u)) := tendsto_ip φ v u hφ2 hv2 hu2 h1
  have a3 : Tendsto (fun n ↦ ip (φ n) ψ) atTop (𝓝 (ip v ψ)) := tendsto_ip φ v ψ hφ2 hv2 hψ h1
  have a4 := (a1.const_mul ((sys.hbar : ℂ) ^ 2)).add (a2.const_mul (r : ℂ))
  exact tendsto_nhds_unique (a4.congr fun n ↦ heq (φ n) (hφ n)) a3

private theorem weak_re (sys : Matter N) (D : Set E3) (i : Fin N) (r : ℝ) (ψ u : Wave N sys.d) (hψ : IsL2 ψ)
    (g : Fin 3 → Wave N sys.d) (hg : IsGradient D i u g) (heq : ∀ φ, IsTest D φ →
      (sys.hbar : ℂ) ^ 2 * ∑ α, ip (partialD i α φ) (g α) + (r : ℂ) * ip φ u = ip φ ψ)
    (v : Wave N sys.d) (h : Fin 3 → Wave N sys.d) (hv : IsGradient D i v h) :
    sys.hbar ^ 2 * ∑ α, (ip (h α) (g α)).re + r * (ip v u).re = (ip v ψ).re :=
  re_aux sys.hbar r (fun α ↦ ip (h α) (g α)) (ip v u) (ip v ψ)
    (resolvent_weak sys D i r ψ u hψ g hg heq v h hv)

private theorem two_ip_le {φ ψ : Wave N d} (hφ : IsL2 φ) (hψ : IsL2 ψ) :
    2 * (ip φ ψ).re ≤ normSq φ + normSq ψ := by
  have h1 := abs_ip_re_le φ ψ hφ hψ
  have h2 := le_abs_self (ip φ ψ).re
  linarith

/-- With `J(r) = ⟨ψ, (p² + r)⁻¹ ψ⟩` before and `J_F(r)` after the strain, `J(r) - J_F(r) ≤ ħ² (∑ |F⁻ᵀ g|² - ∑ |g|²)`, where `g` is the gradient of
`(p² + r)⁻¹ ψ`. -/
theorem resolvent_strain (sys : Matter N) (D : Set E3) (i : Fin N) (r : ℝ) (hr : 0 < r) (ψ u : Wave N sys.d) (hψ : IsL2 ψ)
    (g : Fin 3 → Wave N sys.d) (hg : IsGradient D i u g) (heq : ∀ φ, IsTest D φ →
      (sys.hbar : ℂ) ^ 2 * ∑ α, ip (partialD i α φ) (g α) + (r : ℂ) * ip φ u = ip φ ψ)
    (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (u' : Wave N sys.d) (hu' : IsResolvent sys (F '' D) i r (strainWave F ψ) u') :
    (ip ψ u).re - (ip (strainWave F ψ) u').re ≤ sys.hbar ^ 2 * (strainForm F (fun β γ ↦ (ip (g β) (g γ)).re) - ∑ α, normSq (g α)) := by
  obtain ⟨g', hg', he'⟩ := hu'
  have hG : IsGradient (F '' D) i (strainWave F u) (strainGrad F g) := isGradient_strain D F hF i u g hg
  have hψ' : IsL2 (strainWave F ψ) := isL2_strain F hF ψ hψ
  have hu2 : IsL2 u := hg.1
  have hg2 : ∀ α, IsL2 (g α) := hg.2.1
  have hu2' : IsL2 u' := hg'.1
  have hg2' : ∀ α, IsL2 (g' α) := hg'.2.1
  have hv2 : IsL2 (strainWave F u) := hG.1
  have hh2 : ∀ α, IsL2 (strainGrad F g α) := hG.2.1
  have A := weak_re sys (F '' D) i r (strainWave F ψ) u' hψ' g' hg' he' (strainWave F u) (strainGrad F g) hG
  have B := weak_re sys (F '' D) i r (strainWave F ψ) u' hψ' g' hg' he' u' g' hg'
  have C := weak_re sys D i r ψ u hψ g hg heq u g hg
  rw [ip_strain F hF u ψ] at A
  simp only [ip_self_re] at B C
  have S := sums_aux (fun α ↦ two_ip_le (hh2 α) (hg2' α))
  have Q := two_ip_le hv2 hu2'
  rw [normSq_strainGrad F hF g hg2] at S
  rw [normSq_strain F hF u] at Q
  rw [ip_re_comm hψ hu2, ip_re_comm hψ' hu2']
  exact final_aux _ r _ _ _ _ _ _ _ _ _ hr A B C S Q

/-- Continuity of the gradient of the resolvent in `r`. -/
theorem resolvent_continuous (sys : Matter N) (D : Set E3) (i : Fin N) (ψ : Wave N sys.d) (hψ : IsL2 ψ)
    (u : ℝ → Wave N sys.d) (g : ℝ → Fin 3 → Wave N sys.d) (hg : ∀ r, 0 < r → IsGradient D i (u r) (g r))
    (heq : ∀ r, 0 < r → ∀ φ, IsTest D φ →
      (sys.hbar : ℂ) ^ 2 * ∑ α, ip (partialD i α φ) (g r α) + (r : ℂ) * ip φ (u r) = ip φ ψ) (β γ : Fin 3) :
    ContinuousOn (fun r ↦ (ip (g r β) (g r γ)).re) (Ioi 0) := by
  have hu2 : ∀ r, 0 < r → IsL2 (u r) := fun r hr ↦ (hg r hr).1
  have hg2 : ∀ r, 0 < r → ∀ α, IsL2 (g r α) := fun r hr ↦ (hg r hr).2.1
  have E : ∀ r s : ℝ, 0 < r → 0 < s →
      sys.hbar ^ 2 * ∑ α, (inner ℂ (emb (g r α)) (emb (g s α))).re +
        s * (inner ℂ (emb (u r)) (emb (u s))).re = (inner ℂ (emb (u r)) (emb ψ)).re := by
    intro r s hr hs
    have h := weak_re sys D i s ψ (u s) hψ (g s) (hg s hs) (heq s hs) (u r) (g r) (hg r hr)
    have e : ∀ α, ip (g r α) (g s α) = inner ℂ (emb (g r α)) (emb (g s α)) :=
      fun α ↦ ip_emb (hg2 r hr α) (hg2 s hs α)
    simp only [e] at h
    rw [ip_emb (hu2 r hr) (hu2 s hs), ip_emb (hu2 r hr) hψ] at h
    exact h
  have K := cont_aux sys.hbar sys.hbar_pos (fun r ↦ emb (u r)) (fun r α ↦ emb (g r α)) (emb ψ) E β γ
  refine K.congr fun r hr ↦ ?_
  have hr' : 0 < r := hr
  show (ip (g r β) (g r γ)).re = (inner ℂ (emb (g r β)) (emb (g r γ))).re
  rw [ip_emb (hg2 r hr' β) (hg2 r hr' γ)]

end StiffnessLimit
