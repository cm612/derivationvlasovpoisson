module

public import RieszChaos.ProofsB.M2MajorantIntegral
public import RieszChaos.ProofsB.GaussianMajorant
public import RieszChaos.ProofsB.ReplacementEngine
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
open scoped Matrix.Norms.L2Operator

namespace RieszChaos.ProofsB.Mixture

open RieszChaos PathLossMixture

noncomputable section

section DerivativeBounds

/-- First-derivative bound for the smooth majorant `gaussCutoff`. -/
lemma gaussCutoff_deriv_one_bound :
    ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ x : ℝ, |iteratedDeriv 1 gaussCutoff x| ≤ K1 := by
  obtain ⟨Ks, hKs0, hKs⟩ := smoothTransition_iteratedDeriv_bound 1
  refine ⟨12 * Ks, by positivity, fun x => ?_⟩
  rw [gaussCutoff_iteratedDeriv_eq 1 x]
  simp only [pow_one]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  exact mul_le_mul_of_nonneg_left (hKs _) (by positivity)

lemma gaussCutoff_lipschitz :
    ∃ K1 : ℝ, 0 ≤ K1 ∧
      ∀ u v : ℝ, |gaussCutoff u - gaussCutoff v| ≤ K1 * |u - v| := by
  obtain ⟨K1, hK10, hK1⟩ := gaussCutoff_deriv_one_bound
  refine ⟨K1, hK10, fun u v => ?_⟩
  have hdiff : ContDiff ℝ 3 gaussCutoff := gaussCutoff_contDiff
  have hderiv : ∀ x : ℝ, ‖deriv gaussCutoff x‖ ≤ K1 := by
    intro x
    rw [Real.norm_eq_abs, ← iteratedDeriv_one]
    exact hK1 x
  have hseg : ∀ a b : ℝ, a ≤ b →
      |gaussCutoff b - gaussCutoff a| ≤ K1 * |b - a| := by
    intro a b hab
    have hle := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := gaussCutoff) (f' := fun x : ℝ => deriv gaussCutoff x)
      (C := K1) (a := a) (b := b)
      (fun x _ =>
        (ContDiff.differentiable hdiff (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun x _ => hderiv x)
      b (right_mem_Icc.mpr hab)
    rw [Real.norm_eq_abs] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle
  rcases le_total u v with huv | hvu
  · have := hseg u v huv
    rw [show |u - v| = |v - u| from abs_sub_comm u v]
    rw [abs_sub_comm (gaussCutoff u) (gaussCutoff v)]
    exact this
  · exact hseg v u hvu

end DerivativeBounds

section QuadraticDifference

/-- Comparison of quadratic forms under a change of vector. -/
lemma abs_matQuad_sub_le_mat {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (x y : Euc l) :
    |matQuad B x - matQuad B y| ≤
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  let L : Euc l →L[ℝ] Euc l := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B
  have hdiff : matQuad B x - matQuad B y =
      ⟪x - y, L x⟫_ℝ + ⟪y, L (x - y)⟫_ℝ := by
    unfold matQuad
    change ⟪x, L x⟫ - ⟪y, L y⟫ = _
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have h1 : |⟪x - y, L x⟫_ℝ| ≤ ‖x - y‖ * (‖L‖ * ‖x‖) := by
    have := abs_real_inner_le_norm (x - y) (L x)
    have hL := L.le_opNorm x
    exact this.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  have h2 : |⟪y, L (x - y)⟫_ℝ| ≤ ‖y‖ * (‖L‖ * ‖x - y‖) := by
    have := abs_real_inner_le_norm y (L (x - y))
    have hL := L.le_opNorm (x - y)
    exact this.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  have hnonneg : 0 ≤ ‖L‖ * ‖x - y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc |matQuad B x - matQuad B y|
      = |⟪x - y, L x⟫_ℝ + ⟪y, L (x - y)⟫_ℝ| := by rw [hdiff]
    _ ≤ |⟪x - y, L x⟫_ℝ| + |⟪y, L (x - y)⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖x - y‖ * (‖L‖ * ‖x‖) + ‖y‖ * (‖L‖ * ‖x - y‖) := add_le_add h1 h2
    _ = ‖L‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by ring
    _ = ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ *
          ‖x - y‖ * (‖x‖ + ‖y‖) := rfl

lemma abs_matQuad_sub_le {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (x y : Euc l) :
    |matQuad B x - matQuad B y| ≤
      ‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  open scoped Matrix.Norms.L2Operator in
  simpa [Matrix.l2_opNorm_toEuclideanCLM] using abs_matQuad_sub_le_mat B x y

/-- Lipschitz bound for `x ↦ gaussCutoff (quadU B c δ x)`. -/
lemma gaussCutoff_quadU_lipschitz {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    {c δ K1 : ℝ} (hδ : 0 < δ)
    (hK1 : ∀ x : ℝ, |iteratedDeriv 1 gaussCutoff x| ≤ K1) :
    ∀ x y : Euc l,
      |gaussCutoff (quadU B c δ x) - gaussCutoff (quadU B c δ y)| ≤
        (K1 / δ) * ‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  intro x y
  have hK1nonneg : 0 ≤ |iteratedDeriv 1 gaussCutoff (0 : ℝ)| := abs_nonneg _
  have hKabs : 0 ≤ K1 := le_trans hK1nonneg (hK1 0)
  have hdiff : |gaussCutoff (quadU B c δ x) - gaussCutoff (quadU B c δ y)| ≤
      K1 * |quadU B c δ x - quadU B c δ y| := by
    -- mean value with derivative bound directly
    have hdiff' : ContDiff ℝ 3 gaussCutoff := gaussCutoff_contDiff
    have hderiv : ∀ t : ℝ, ‖deriv gaussCutoff t‖ ≤ K1 := by
      intro t
      rw [Real.norm_eq_abs, ← iteratedDeriv_one]
      exact hK1 t
    let u := quadU B c δ x
    let v := quadU B c δ y
    change |gaussCutoff u - gaussCutoff v| ≤ K1 * |u - v|
    rcases le_total u v with huv | hvu
    · have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := gaussCutoff) (f' := fun t : ℝ => deriv gaussCutoff t)
        (C := K1) (a := u) (b := v)
        (fun t _ =>
          (ContDiff.differentiable hdiff' (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun t _ => hderiv t)
        v (right_mem_Icc.mpr huv)
      rw [Real.norm_eq_abs] at h
      rw [abs_sub_comm (gaussCutoff u) (gaussCutoff v)]
      rw [show |u - v| = v - u by rw [abs_of_nonpos (sub_nonpos.mpr huv)]; ring]
      exact h
    · have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := gaussCutoff) (f' := fun t : ℝ => deriv gaussCutoff t)
        (C := K1) (a := v) (b := u)
        (fun t _ =>
          (ContDiff.differentiable hdiff' (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun t _ => hderiv t)
        u (right_mem_Icc.mpr hvu)
      rw [Real.norm_eq_abs] at h
      rw [show |u - v| = u - v from abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact h
  have hqdiff : quadU B c δ x - quadU B c δ y = (matQuad B x - matQuad B y) / δ := by
    unfold quadU
    ring
  rw [hqdiff, abs_div, abs_of_pos hδ] at hdiff
  have hmat := abs_matQuad_sub_le B x y
  have hBnn : 0 ≤ ‖B‖ := norm_nonneg _
  have hxy0 : 0 ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by positivity
  calc |gaussCutoff (quadU B c δ x) - gaussCutoff (quadU B c δ y)|
      ≤ K1 * (|matQuad B x - matQuad B y| / δ) := by simpa [mul_div_assoc] using hdiff
    _ ≤ K1 * ((‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖)) / δ) := by
        gcongr
    _ = (K1 / δ) * ‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by ring

end QuadraticDifference

section MomentBounds

/-- Integrability of a norm from integrability of its square. -/
lemma integrable_norm_of_sq {α : Type*} [MeasurableSpace α] {l : ℕ}
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → Euc l}
    (hg_meas : AEStronglyMeasurable g μ)
    (h2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    Integrable (fun x => ‖g x‖) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h2) hg_meas.norm ?_
  filter_upwards with x
  set a := ‖g x‖ with ha_def
  have ha : 0 ≤ a := norm_nonneg (g x)
  have h1 : a ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  rw [Real.norm_eq_abs, abs_of_nonneg ha]
  simpa [a] using h1

/-- Cauchy–Schwarz for the Bochner norm integral on a probability measure. -/
lemma integral_norm_le_sqrt_integral_norm_sq {α : Type*} [MeasurableSpace α]
    {l : ℕ} {μ : Measure α} [IsProbabilityMeasure μ] {g : α → Euc l}
    (hg_meas : AEStronglyMeasurable g μ)
    (h2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    ∫ x, ‖g x‖ ∂μ ≤ Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  classical
  have h1 : Integrable (fun x => ‖g x‖) μ := integrable_norm_of_sq hg_meas h2
  have h2r : Integrable (fun x => ‖g x‖ ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_natCast] using h2
  have h1r : Integrable (fun x => ‖g x‖ ^ (1 : ℝ)) μ := by
    simpa [Real.rpow_one] using h1
  have hL := lyapunov_integral (m := μ) (g := fun x => ‖g x‖)
    (fun x => norm_nonneg (g x)) hg_meas.norm (p := 1) (q := 2)
    (by norm_num) (by norm_num) h1r h2r
  have hlin : (∫ x, ‖g x‖ ^ (1 : ℝ) ∂μ) = ∫ x, ‖g x‖ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact Real.rpow_one _
  have hsq : (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact Real.rpow_natCast _ 2
  rw [hlin, hsq] at hL
  have hL' : (∫ x, ‖g x‖ ∂μ) ≤ (∫ x, ‖g x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    simpa using hL
  have hsqrt : (∫ x, ‖g x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
  rwa [hsqrt] at hL'

/-- The vector integral has norm at most the square root of the second moment. -/
lemma norm_integral_le_sqrt_second_moment {l : ℕ} {μ : Measure (Euc l)}
    [IsProbabilityMeasure μ] (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    ‖∫ z : Euc l, z ∂μ‖ ≤ Real.sqrt (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) := by
  have hnorm := norm_integral_le_integral_norm (μ := μ) (f := fun z : Euc l => z)
  have hcs := integral_norm_le_sqrt_integral_norm_sq (μ := μ)
    (g := fun z : Euc l => z) aestronglyMeasurable_id h2
  exact hnorm.trans hcs

/-- Integral of the norm of a sum under a product measure, controlled by the sum
of coordinate second moments and the norm of the sum of coordinate means. -/
lemma integral_norm_sum_pi_le {l N : ℕ} (hN : 1 ≤ N)
    (lam : Fin N → Measure (Euc l)) [∀ i, IsProbabilityMeasure (lam i)]
    (hint2 : ∀ i, Integrable (fun z : Euc l => ‖z‖ ^ 2) (lam i))
    {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hM2 : ∀ i, (∫ z : Euc l, ‖z‖ ^ 2 ∂(lam i)) ≤ M2)
    (hmean : ‖∑ i : Fin N, (∫ z : Euc l, z ∂(lam i))‖ ≤ Real.sqrt M2) :
    (∫ ω : Fin N → Euc l, ‖∑ i : Fin N, ω i‖ ∂(Measure.pi lam)) ≤
      3 * Real.sqrt (N : ℝ) * Real.sqrt M2 := by
  classical
  let P : Measure (Fin N → Euc l) := Measure.pi lam
  let m : Fin N → Euc l := fun i => ∫ z : Euc l, z ∂(lam i)
  let Y : Fin N → (Fin N → Euc l) → Euc l := fun i ω => ω i - m i
  haveI : IsProbabilityMeasure P := by
    dsimp [P]; infer_instance
  -- independence of centered coordinates
  have hXind : iIndepFun (fun (i : Fin N) (ω : Fin N → Euc l) => ω i) P :=
    indepFun_pi_coord lam
  have hYind : iIndepFun Y P := by
    have h := hXind.comp (fun (i : Fin N) (x : Euc l) => x - m i)
      (fun i => (continuous_id.sub continuous_const).measurable)
    simpa [Y, Function.comp_def] using h
  have hYmeas : ∀ i : Fin N, Measurable (Y i) := fun i =>
    (measurable_pi_apply i).sub measurable_const
  have hYcenter : ∀ i : Fin N, (∫ ω : Fin N → Euc l, Y i ω ∂P) = 0 := by
    intro i
    have hcomp : (∫ ω : Fin N → Euc l, Y i ω ∂P) =
        ∫ z : Euc l, (z - m i) ∂(lam i) := by
      dsimp [Y]
      exact integral_comp_eval (μ := lam) (i := i)
        (f := fun z : Euc l => z - m i)
        ((continuous_id.sub continuous_const).measurable.aestronglyMeasurable)
    rw [hcomp]
    have hzint : Integrable (fun z : Euc l => z) (lam i) :=
      integrable_of_norm2 (by simpa using hint2 i) aestronglyMeasurable_id
    have hsub := integral_sub hzint (integrable_const (m i))
    rw [hsub, integral_const]
    simp [m]
  have hY2int : ∀ i : Fin N, Integrable (fun ω : Fin N → Euc l => ‖Y i ω‖ ^ 2) P := by
    intro i
    have hbase_int : Integrable (fun ω : Fin N → Euc l => ‖ω i‖ ^ 2) P := by
      have h := integrable_comp_eval (μ := lam) (i := i)
        (f := fun z : Euc l => ‖z‖ ^ 2) (hint2 i)
      simpa [P] using h
    have hmi : Integrable (fun _ : Fin N → Euc l => ‖m i‖ ^ 2) P := integrable_const _
    refine Integrable.mono' (hbase_int.const_mul 2 |>.add (hmi.const_mul 2))
      (((continuous_norm.pow 2).measurable.comp (hYmeas i)).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖ω i - m i‖ ^ 2 ≤ 2 * ‖ω i‖ ^ 2 + 2 * ‖m i‖ ^ 2
    have hn : ‖ω i - m i‖ ≤ ‖ω i‖ + ‖m i‖ := norm_sub_le _ _
    have hnn := norm_nonneg (ω i - m i)
    have hpow : ‖ω i - m i‖ ^ 2 ≤ (‖ω i‖ + ‖m i‖) ^ 2 :=
      pow_le_pow_left₀ hnn hn 2
    nlinarith [sq_nonneg (‖ω i‖ - ‖m i‖)]
  -- second moment bound of the centered sum
  have hvar_eq := second_moment_sum (l := l) Y hYind hYmeas hYcenter hY2int Finset.univ
  have hY2bound : ∀ i : Fin N,
      (∫ ω : Fin N → Euc l, ‖Y i ω‖ ^ 2 ∂P) ≤ 4 * M2 := by
    intro i
    have hσ : (∫ ω : Fin N → Euc l, ‖Y i ω‖ ^ 2 ∂P) =
        ∫ z : Euc l, ‖z - m i‖ ^ 2 ∂(lam i) := by
      dsimp [Y]
      exact integral_comp_eval (μ := lam) (i := i)
        (f := fun z : Euc l => ‖z - m i‖ ^ 2)
        (by fun_prop : Continuous (fun z : Euc l => ‖z - m i‖ ^ 2)).measurable.aestronglyMeasurable
    rw [hσ]
    have hmi_norm : ‖m i‖ ≤ Real.sqrt M2 := by
      have h := norm_integral_le_sqrt_second_moment (μ := lam i) (hint2 i)
      exact h.trans (Real.sqrt_le_sqrt (hM2 i))
    have hpoint : ∀ z : Euc l, ‖z - m i‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖m i‖ ^ 2 := by
      intro z
      have h := norm_sub_le z (m i)
      have hsq : ‖z - m i‖ ^ 2 ≤ (‖z‖ + ‖m i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith [sq_nonneg (‖z‖ - ‖m i‖), norm_nonneg z, norm_nonneg (m i)]
    have hmi2 : ‖m i‖ ^ 2 ≤ M2 := by
      have := hmi_norm
      have hnn : 0 ≤ ‖m i‖ := norm_nonneg _
      have hsqrt0 : 0 ≤ Real.sqrt M2 := Real.sqrt_nonneg _
      nlinarith [sq_nonneg (‖m i‖ - Real.sqrt M2), Real.sq_sqrt hM20]
    have hint_const : Integrable (fun _ : Euc l => 2 * ‖m i‖ ^ 2) (lam i) :=
      integrable_const _
    have hp_int : Integrable (fun z : Euc l => ‖z - m i‖ ^ 2) (lam i) := by
      have hcont : Continuous (fun z : Euc l => ‖z - m i‖ ^ 2) := by fun_prop
      refine Integrable.mono' (hint2 i |>.const_mul 2 |>.add hint_const)
        hcont.measurable.aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint z
    have hp := integral_mono hp_int
      ((hint2 i).const_mul 2 |>.add hint_const) hpoint
    calc ∫ z : Euc l, ‖z - m i‖ ^ 2 ∂(lam i)
        ≤ ∫ z : Euc l, (2 * ‖z‖ ^ 2 + 2 * ‖m i‖ ^ 2) ∂(lam i) := hp
      _ = 2 * (∫ z : Euc l, ‖z‖ ^ 2 ∂(lam i)) + 2 * ‖m i‖ ^ 2 := by
          rw [integral_add ((hint2 i).const_mul 2) hint_const,
            integral_const_mul, integral_const]
          simp
      _ ≤ 2 * M2 + 2 * M2 := by
          exact add_le_add (mul_le_mul_of_nonneg_left (hM2 i) (by norm_num)) (by linarith)
      _ = 4 * M2 := by ring
  have hsumY2 : (∫ ω : Fin N → Euc l, ‖∑ i : Fin N, Y i ω‖ ^ 2 ∂P) ≤
      4 * (N : ℝ) * M2 := by
    rw [hvar_eq]
    calc ∑ i : Fin N, (∫ ω : Fin N → Euc l, ‖Y i ω‖ ^ 2 ∂P)
        ≤ ∑ _i : Fin N, (4 * M2) := Finset.sum_le_sum fun i _ => hY2bound i
      _ = (N : ℝ) * (4 * M2) := by simp
      _ = 4 * (N : ℝ) * M2 := by ring
  have hYsum2int : Integrable (fun ω : Fin N → Euc l => ‖∑ i : Fin N, Y i ω‖ ^ 2) P := by
    simpa using integrable_norm2_sum Y hYmeas hY2int Finset.univ
  have hsumY_le : (∫ ω : Fin N → Euc l, ‖∑ i : Fin N, Y i ω‖ ∂P) ≤
      2 * Real.sqrt (N : ℝ) * Real.sqrt M2 := by
    have hcs := integral_norm_le_sqrt_integral_norm_sq (μ := P)
      (g := fun ω : Fin N → Euc l => ∑ i : Fin N, Y i ω)
      (Finset.measurable_sum _ (fun i _ => hYmeas i)).aestronglyMeasurable hYsum2int
    refine hcs.trans ?_
    have hsqrt_le : Real.sqrt (∫ ω, ‖∑ i, Y i ω‖ ^ 2 ∂P) ≤
        Real.sqrt (4 * (N : ℝ) * M2) := Real.sqrt_le_sqrt hsumY2
    have hrhs : Real.sqrt (4 * (N : ℝ) * M2) =
        2 * Real.sqrt (N : ℝ) * Real.sqrt M2 := by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      rw [show (4 : ℝ) * (N : ℝ) * M2 = (2 * Real.sqrt (N : ℝ) * Real.sqrt M2) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hN0, Real.sq_sqrt hM20]
        norm_num]
      exact Real.sqrt_sq (by positivity)
    rwa [hrhs] at hsqrt_le
  -- decompose the uncentered sum
  have hsum_eq : ∀ ω : Fin N → Euc l,
      (∑ i : Fin N, ω i) = (∑ i : Fin N, Y i ω) + (∑ i : Fin N, m i) := by
    intro ω
    simp [Y, Finset.sum_sub_distrib]
  have hintegral_eq : (∫ ω : Fin N → Euc l, ‖∑ i : Fin N, ω i‖ ∂P) ≤
      (∫ ω : Fin N → Euc l, ‖∑ i : Fin N, Y i ω‖ ∂P) +
        ‖∑ i : Fin N, m i‖ := by
    have h_shift : (∫ ω : Fin N → Euc l, ‖∑ i : Fin N, ω i‖ ∂P) =
        ∫ ω : Fin N → Euc l,
          ‖(∑ i : Fin N, Y i ω) + (∑ i : Fin N, m i)‖ ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [hsum_eq ω]
    rw [h_shift]
    have htri : ∀ ω : Fin N → Euc l,
        ‖(∑ i : Fin N, Y i ω) + (∑ i : Fin N, m i)‖ ≤
          ‖∑ i : Fin N, Y i ω‖ + ‖∑ i : Fin N, m i‖ :=
      fun ω => norm_add_le _ _
    have hint_const : Integrable
        (fun _ : Fin N → Euc l => ‖∑ i : Fin N, m i‖) P := integrable_const _
    -- integrability of the Y-sum norm follows from squared integrability
    have hYnorm_int : Integrable (fun ω : Fin N → Euc l => ‖∑ i : Fin N, Y i ω‖) P :=
      integrable_norm_of_sq (Finset.measurable_sum _ (fun i _ => hYmeas i)).aestronglyMeasurable
        hYsum2int
    calc ∫ ω, ‖(∑ i, Y i ω) + (∑ i, m i)‖ ∂P
        ≤ ∫ ω, (‖∑ i, Y i ω‖ + ‖∑ i, m i‖) ∂P := by
          refine integral_mono ?_ (hYnorm_int.add hint_const) htri
          refine Integrable.mono' (hYnorm_int.add hint_const)
            ((((Finset.measurable_sum Finset.univ (fun i _ => hYmeas i)).add
              measurable_const).norm)).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact htri ω
      _ = (∫ ω, ‖∑ i, Y i ω‖ ∂P) + ‖∑ i, m i‖ := by
          rw [integral_add hYnorm_int hint_const, integral_const]; simp
  calc (∫ ω : Fin N → Euc l, ‖∑ i : Fin N, ω i‖ ∂P)
      ≤ (∫ ω, ‖∑ i, Y i ω‖ ∂P) + ‖∑ i, m i‖ := hintegral_eq
    _ ≤ 2 * Real.sqrt (N : ℝ) * Real.sqrt M2 + Real.sqrt M2 := by
        exact add_le_add hsumY_le hmean
    _ ≤ 3 * Real.sqrt (N : ℝ) * Real.sqrt M2 := by
        have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr hN1'
        have hsqrtM : 0 ≤ Real.sqrt M2 := Real.sqrt_nonneg _
        nlinarith

end MomentBounds

end

end RieszChaos.ProofsB.Mixture
