module

public import ChaosF.Final.Proofs.SgaDefs
public import ChaosF.Final.Proofs.FluxDefs
public import ChaosF.Final.Proofs.FluxF6B
public import ChaosF.Final.Proofs.FluxF7L1
public import ChaosF.Final.Proofs.FluxKer
public import ChaosF.Final.Proofs.WeaC2
public import ChaosF.Final.Proofs.WeaC3
public import ChaosF.Final.Proofs.WeaInt1
public import ChaosF.Final.Proofs.WeaCBase
public import ChaosF.Final.Proofs.SgaRM
public import ChaosF.Final.Proofs.FluxEq
public import ChaosF.Final.Proofs.WeaRem

/-! # Job S-A, A4 step 4 helpers (prefix `sgi_`, file SgaIG): integrability of the mean-field terms.

* `sgi_f_le`, `sgi_f_meas`: density bound and measurability of `f_t`.
* `sgi_wprod`: `z ↦ |K(y - z.1)| e(z.1) e(z.2)` is integrable (`e(x) = exp(-c|x|)`).
* `sgi_fKr_int`, `sgi_fKv_int`: `z ↦ f_t(z) |K(z.1 - y)|` and `z ↦ f_t(z) K(z.1 - y)` are integrable.
* `sgi_fK_bd`: `sup_y ∫ f_t(z) |K(z.1 - y)| dz < ∞` (kernel splitting, `flx_kernel_split`).
* `sgi_flux_int`: `z ↦ f_t(z) |fluxField(z.1)|` is integrable (Tonelli against the finite first marginal). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

lemma sgi_f_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖f t z‖ ≤ C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖))) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  have he : Real.exp (-c * (‖z.1‖ + ‖z.2‖)) = Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  exact h

lemma sgi_f_meas {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Measurable (f t) :=
  (wc3_cont_f hf ht).measurable

lemma sgi_wprod {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (y : Pos) :
    Integrable (fun z : Phase => (‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ * Real.exp (-(c * ‖z.1‖)))
      * Real.exp (-(c * ‖z.2‖))) (volume : Measure Phase) := by
  have hc : 0 < c := hf.c_pos
  have hwM : ∀ v : Pos, Real.exp (-(c * ‖v‖)) ≤ 1 := fun v => Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hc.le (norm_nonneg v); linarith)
  have hw0 : ∀ v : Pos, 0 ≤ Real.exp (-(c * ‖v‖)) := fun v => (Real.exp_pos _).le
  have hwi : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hKint : Integrable (fun x : Pos => ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * Real.exp (-(c * ‖x‖))) :=
    flx_kint y (fun v : Pos => Real.exp (-(c * ‖v‖))) hw0 hwi 1 (ae_of_all _ hwM)
  rw [Measure.volume_eq_prod]
  exact hKint.mul_prod hwi

lemma sgi_pt_bd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) (z : Phase) :
    f t z * ‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖ ≤
      C * ((‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ * Real.exp (-(c * ‖z.1‖))) * Real.exp (-(c * ‖z.2‖))) := by
  have hsym : ‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖ = ‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ := by
    rw [flx_kernel_norm, flx_kernel_norm, norm_sub_rev]
  have h := sgi_f_le hf ht z
  rw [Real.norm_of_nonneg (hf.positive t ht z).le] at h
  rw [hsym]
  calc f t z * ‖CoulombCutoff.coulombKernel 1 (y - z.1)‖
      ≤ (C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖)))) * ‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = C * ((‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ * Real.exp (-(c * ‖z.1‖))) * Real.exp (-(c * ‖z.2‖))) := by
        ring

lemma sgi_fKr_int {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun z : Phase => f t z * ‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖) (volume : Measure Phase) := by
  refine ((sgi_wprod hf y).const_mul C).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((sgi_f_meas hf ht).mul
      ((wc2_K_meas.comp (measurable_fst.sub measurable_const)).norm)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (hf.positive t ht z).le (norm_nonneg _))]
    exact sgi_pt_bd hf ht y z

lemma sgi_fKv_int {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun z : Phase => f t z • CoulombCutoff.coulombKernel 1 (z.1 - y)) (volume : Measure Phase) := by
  refine (sgi_fKr_int hf ht y).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((sgi_f_meas hf ht).smul (wc2_K_meas.comp (measurable_fst.sub measurable_const))).aestronglyMeasurable
  · exact le_of_eq (by rw [norm_smul, Real.norm_of_nonneg (hf.positive t ht z).le])

/-- Uniform bound of `∫ f_t(z) |K(z.1 - y)| dz` in `y` (kernel splitting with `r = 1`). -/
lemma sgi_fK_bd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    ∃ B : ℝ, ∀ y : Pos, ∫ z : Phase, f t z * ‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖ ≤ B := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 < C := hf.C_pos
  have hw0 : ∀ v : Pos, 0 ≤ Real.exp (-(c * ‖v‖)) := fun v => (Real.exp_pos _).le
  have hwM : ∀ v : Pos, Real.exp (-(c * ‖v‖)) ≤ 1 := fun v => Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hc.le (norm_nonneg v); linarith)
  have hwi : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨C * ((1 * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ v : Pos, Real.exp (-(c * ‖v‖)))
    * ∫ v : Pos, Real.exp (-(c * ‖v‖))), fun y => ?_⟩
  have hk : ∫ x : Pos, ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * Real.exp (-(c * ‖x‖))
      ≤ 1 * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ v : Pos, Real.exp (-(c * ‖v‖)) :=
    flx_kernel_split 1 1 one_pos (fun v : Pos => Real.exp (-(c * ‖v‖))) hw0 hwM hwi y
  calc ∫ z : Phase, f t z * ‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖
      ≤ ∫ z : Phase, C * ((‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ * Real.exp (-(c * ‖z.1‖)))
          * Real.exp (-(c * ‖z.2‖))) :=
        integral_mono (sgi_fKr_int hf ht y) ((sgi_wprod hf y).const_mul C) (fun z => sgi_pt_bd hf ht y z)
    _ = C * ((∫ x : Pos, ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * Real.exp (-(c * ‖x‖)))
          * ∫ v : Pos, Real.exp (-(c * ‖v‖))) := by
        rw [integral_const_mul, Measure.volume_eq_prod]
        congr 1
        exact integral_prod_mul (fun x : Pos => ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * Real.exp (-(c * ‖x‖)))
          (fun v : Pos => Real.exp (-(c * ‖v‖)))
    _ ≤ C * ((1 * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ v : Pos, Real.exp (-(c * ‖v‖)))
          * ∫ v : Pos, Real.exp (-(c * ‖v‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hI0) hC.le

/-- Integrability of `z ↦ f_u(z) |fluxField(z.1)|` on phase space, for a finite first marginal. -/
lemma sgi_flux_int (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : u ∈ paddedWindow T pad)
    [IsFiniteMeasure (firstMarginal (N := N) ζ β f u (by omega))] :
    Integrable (fun z : Phase => f u z * ‖fluxField (N := N) ζ β f u (by omega) z.1‖) (volume : Measure Phase) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  obtain ⟨B, hB⟩ := sgi_fK_bd hf hu
  have hfm : Measurable (f u) := sgi_f_meas hf hu
  have hfe : Measurable (fun x : Pos => fluxField (N := N) ζ β f u hN0 x) :=
    fe_flux_meas ζ β hζ hf hN1 hN0 u
  have hHm : Measurable (fun p : Phase × Phase => f u p.2 * ‖CoulombCutoff.coulombKernel 1 (p.2.1 - p.1.1)‖) :=
    (hfm.comp measurable_snd).mul
      ((wc2_K_meas.comp ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))).norm)
  have hHint : Integrable (fun p : Phase × Phase => f u p.2 * ‖CoulombCutoff.coulombKernel 1 (p.2.1 - p.1.1)‖)
      ((firstMarginal (N := N) ζ β f u (by omega)).prod (volume : Measure Phase)) := by
    rw [integrable_prod_iff hHm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z' => sgi_fKr_int hf hu z'.1, ?_⟩
    refine Integrable.mono' (integrable_const B) ?_ (ae_of_all _ fun z' => ?_)
    · exact (hHm.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    · dsimp only
      have e : ∫ y : Phase, ‖f u y * ‖CoulombCutoff.coulombKernel 1 (y.1 - z'.1)‖‖
          = ∫ y : Phase, f u y * ‖CoulombCutoff.coulombKernel 1 (y.1 - z'.1)‖ :=
        integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg
          (mul_nonneg (hf.positive u hu y).le (norm_nonneg _)))
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _), e]
      exact hB z'.1
  have hI := hHint.integral_prod_right
  refine hI.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (hfm.mul (hfe.comp measurable_fst).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (hf.positive u hu z).le (norm_nonneg _))]
    have h1 : ‖fluxField (N := N) ζ β f u (by omega) z.1‖
        ≤ ∫ z' : Phase, ‖CoulombCutoff.coulombKernel 1 (z.1 - z'.1)‖
          ∂(firstMarginal (N := N) ζ β f u (by omega)) :=
      norm_integral_le_integral_norm (fun z' : Phase => CoulombCutoff.coulombKernel 1 (z.1 - z'.1))
    have h2 : ∫ z' : Phase, f u z * ‖CoulombCutoff.coulombKernel 1 (z.1 - z'.1)‖
          ∂(firstMarginal (N := N) ζ β f u (by omega))
        = f u z * ∫ z' : Phase, ‖CoulombCutoff.coulombKernel 1 (z.1 - z'.1)‖
          ∂(firstMarginal (N := N) ζ β f u (by omega)) :=
      integral_const_mul _ _
    calc f u z * ‖fluxField (N := N) ζ β f u (by omega) z.1‖
        ≤ f u z * ∫ z' : Phase, ‖CoulombCutoff.coulombKernel 1 (z.1 - z'.1)‖
          ∂(firstMarginal (N := N) ζ β f u (by omega)) :=
          mul_le_mul_of_nonneg_left h1 (hf.positive u hu z).le
      _ = ∫ z' : Phase, f u z * ‖CoulombCutoff.coulombKernel 1 (z.1 - z'.1)‖
          ∂(firstMarginal (N := N) ζ β f u (by omega)) := h2.symm

end ChaosF.Proofs
