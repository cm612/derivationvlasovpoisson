module

public import ChaosF.Final.Proofs.FluxF6B
public import ChaosF.Final.Proofs.FluxKer

/-! # Part F, flux correction (F7): the field difference `B_t = int |E_N - E_t| dg_N(t)`.

Pointwise: `E_N(x) = int rho_N(y) K(x-y) dy`, `E_t(x) = int rho_t(y) K(x-y) dy` (`K = coulombKernel 1`), so
`|E_N(x) - E_t(x)| <= int |K(x-y)| |rho_N - rho_t|(y) dy`. Tonelli, the kernel splitting bound and the
total variation bound (Pinsker) give `B_t <= C (1+p) sqrt(p/N)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

/-- Integrability of `y ↦ |K(x-y)| w(y)` for `0 <= w <= M` a.e., `w` integrable. -/
lemma flx_kint (x : Pos) (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w) (M : ℝ)
    (hwM : ∀ᵐ y ∂(volume : Measure Pos), w y ≤ M) :
    Integrable (fun y => ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y) := by
  have hK : Measurable (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 (x - y)‖) := by
    simp_rw [flx_kernel_norm]
    exact ((measurable_const.sub measurable_id).norm.pow_const 2).inv
  have hsym : (fun y => flx_G 1 (x - y)) = fun y => flx_G 1 (y - x) :=
    funext fun y => by unfold flx_G; rw [norm_sub_rev x y]
  have hint_i : Integrable (fun y => flx_G 1 (x - y)) := by
    rw [hsym]; exact Integrable.comp_sub_right (flx_G_integrable 1) x
  have hsum : Integrable (fun y => M * flx_G 1 (x - y) + (1 : ℝ)⁻¹ ^ 2 * w y) :=
    (hint_i.const_mul M).add (hwi.const_mul _)
  refine Integrable.mono' hsum (hK.aestronglyMeasurable.mul hwi.aestronglyMeasurable) ?_
  filter_upwards [hwM] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw0 y))]
  exact flx_pointwise 1 M (w y) one_pos (x - y) (hw0 y) hy

lemma flx_Km (x : Pos) : Measurable (fun y : Pos => CoulombCutoff.coulombKernel 1 (x - y)) := by
  have h1 : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
  have h2 : Measurable (fun y : Pos => ‖x - y‖) := h1.norm
  have h3 : Measurable (fun y : Pos => 1 * (‖x - y‖ ^ 3)⁻¹) := ((h2.pow_const 3).inv).const_mul 1
  unfold CoulombCutoff.coulombKernel
  exact h3.smul h1

/-- Integrability of `y ↦ c(y) K(x-y)` (vector valued) for `0 <= c <= M` a.e., `c` integrable. -/
lemma flx_smul_int (x : Pos) (c : Pos → ℝ) (hc0 : ∀ y, 0 ≤ c y) (hci : Integrable c) (M : ℝ)
    (hcM : ∀ᵐ y ∂(volume : Measure Pos), c y ≤ M) :
    Integrable (fun y => c y • CoulombCutoff.coulombKernel 1 (x - y)) := by
  refine Integrable.mono' (flx_kint x c hc0 hci M hcM)
    (hci.aestronglyMeasurable.smul (flx_Km x).aestronglyMeasurable) ?_
  refine ae_of_all _ fun y => ?_
  rw [norm_smul, Real.norm_of_nonneg (hc0 y)]
  exact le_of_eq (mul_comm _ _)

/-- The first spatial marginal is absolutely continuous, from the finite entropy `klDiv(F_N(t), f_t dz)`. -/
lemma flx_P_ac (ζ : ℝ → ℝ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hK : klDiv (firstMarginal (N := N) ζ β f t (by omega))
      (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≠ ⊤) :
    (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst ≪ volume := by
  obtain ⟨hac, -⟩ := klDiv_ne_top_iff.1 hK
  have h1 := hac.map measurable_fst
  have hFm : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp (flx_cont hf (flx_htp hf ht)).measurable
  rw [flx_fst_withDensity _ hFm] at h1
  exact h1.trans (withDensity_absolutelyContinuous _ _)

/-- The field `E_N(t,x) = int K(x-y) rho_N(t,y) dy` through the spatial density. -/
lemma flx_fluxField_eq (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (hN : 2 ≤ N) {f : ℝ → Phase → ℝ} (t : ℝ) (x : Pos)
    [IsFiniteMeasure (firstMarginal (N := N) ζ β f t (by omega))]
    (hPac : (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst ≪ volume) :
    fluxField (N := N) ζ β f t (by omega) x =
      ∫ y, (flx_rhoN ζ β f N hN t y).toReal • CoulombCutoff.coulombKernel 1 (x - y) := by
  have hN0 : 0 < N := by omega
  have h1 : ∫ z', CoulombCutoff.coulombKernel 1 (x - z'.1) ∂(firstMarginal (N := N) ζ β f t hN0)
      = ∫ y, CoulombCutoff.coulombKernel 1 (x - y) ∂((firstMarginal (N := N) ζ β f t hN0).map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable (flx_Km x).aestronglyMeasurable).symm
  unfold fluxField
  rw [h1]
  exact (integral_rnDeriv_smul hPac).symm

/-- Pointwise bound: `|E_N(x) - E_t(x)| <= int |K(x-y)| |rho_N(y) - rho_t(y)| dy`. -/
lemma flx_diff_le (ζ : ℝ → ℝ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (x : Pos) {Mρ Cr : ℝ}
    [IsFiniteMeasure (firstMarginal (N := N) ζ β f t (by omega))]
    (hPac : (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst ≪ volume)
    (hρb : ∀ᵐ y ∂(volume : Measure Pos), (flx_rhoN ζ β f N hN t y).toReal ≤ Mρ)
    (hρi : Integrable (fun y => (flx_rhoN ζ β f N hN t y).toReal))
    (hrt : ∀ y, (∫ v, f t (y, v)) ≤ Cr) (hrt0 : ∀ y, 0 ≤ ∫ v, f t (y, v))
    (hrti : Integrable (fun y => ∫ v, f t (y, v))) :
    ‖fluxField (N := N) ζ β f t (by omega) x - E f t x‖ ≤
      ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ *
        |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)| := by
  rw [flx_fluxField_eq ζ β hN t x hPac]
  have hE : E f t x = ∫ y, (∫ v, f t (y, v)) • CoulombCutoff.coulombKernel 1 (x - y) := rfl
  rw [hE, ← integral_sub
    (flx_smul_int x (fun y => (flx_rhoN ζ β f N hN t y).toReal) (fun y => ENNReal.toReal_nonneg) hρi Mρ hρb)
    (flx_smul_int x (fun y => ∫ v, f t (y, v)) hrt0 hrti Cr (ae_of_all _ hrt))]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_)))
  simp only
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Each slice `v ↦ f_t(x,v)` is integrable (decay bound). -/
lemma flx_slice_int {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Pos) : Integrable (fun v => f t (x, v)) := by
  have htp := flx_htp hf ht
  have hI : Integrable (fun v : Pos => C₀ * Real.exp (-c₀ * ‖v‖)) volume :=
    (ChaosF.BarrierProofs.pb_exp_integrable hf.c_pos).const_mul C₀
  refine Integrable.mono' hI ?_ ?_
  · exact ((flx_cont hf htp).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun v => ?_
    have h := hf.density_derivatives t htp (x, v) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t htp _).le] at h
    rw [Real.norm_of_nonneg (hf.positive t htp _).le]
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hf.C_pos.le
    apply Real.exp_le_exp.2
    have := norm_nonneg x
    simp only
    nlinarith [hf.c_pos]

/-- The datum's spatial density is integrable and strictly positive. -/
lemma flx_rt_pos {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Pos) : 0 < ∫ v, f t (x, v) := by
  have htp := flx_htp hf ht
  have hi := flx_slice_int hf ht x
  rw [integral_pos_iff_support_of_nonneg (fun v => (hf.positive t htp _).le) hi]
  have hs : Function.support (fun v => f t (x, v)) = univ := by
    ext v; simp [(hf.positive t htp _).ne']
  rw [hs]
  simp

lemma flx_rt_int {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Integrable (fun x => ∫ v, f t (x, v)) := by
  have htp := flx_htp hf ht
  have hint : Integrable (f t) (volume : Measure Phase) := (hf.probability t htp).1
  have hint2 : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hint
  exact Integrable.integral_prod_left hint2

/-- `klDiv` of the spatial marginal against `rho_t dx` is at most the klDiv of the one-particle law (data processing). -/
lemma flx_KL_fst {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (μ : Measure Phase) [IsFiniteMeasure μ] {c : ℝ≥0∞}
    (hK : klDiv μ (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≤ c) :
    klDiv (μ.map Prod.fst) (volume.withDensity (flx_rhot f t)) ≤ c := by
  have htp := flx_htp hf ht
  have hcont := flx_cont hf htp
  have hint : Integrable (f t) (volume : Measure Phase) := (hf.probability t htp).1
  have hFm : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hint2 : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hint
  have hae : (fun x : Pos => ∫⁻ v, ENNReal.ofReal (f t (x, v))) =ᵐ[volume]
      (fun x : Pos => ENNReal.ofReal (∫ v, f t (x, v))) := by
    filter_upwards [Integrable.prod_right_ae hint2] with x hx
    exact (ofReal_integral_eq_lintegral_ofReal hx
      (ae_of_all _ (fun v => (hf.positive t htp (x, v)).le))).symm
  haveI : IsFiniteMeasure (volume.withDensity (fun z => ENNReal.ofReal (f t z))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have hA := InformationTheory.klDiv_map_le μ (volume.withDensity (fun z => ENNReal.ofReal (f t z)))
    measurable_fst
  rw [flx_fst_withDensity _ hFm, withDensity_congr_ae hae] at hA
  exact hA.trans hK

lemma flx_abs_aux (a b : ℝ) (hb : 0 < b) : b * |1 - a / b| = |a - b| := by
  rw [show b * |1 - a / b| = |b * (1 - a / b)| by rw [abs_mul, abs_of_pos hb],
    show b * (1 - a / b) = -(a - b) by field_simp; ring, abs_neg]

/-- `L^1` bound of the spatial density difference: `int |rho_N - rho_t| dx <= sqrt(2 D)` when `klDiv(P, rho_t dx) <= D`. -/
lemma flx_L1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) {D : ℝ} (hD : 0 ≤ D)
    (hrt1 : ∫ x, ∫ v, f t (x, v) = 1)
    (hKL : klDiv ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst)
      (volume.withDensity (flx_rhot f t)) ≤ ENNReal.ofReal D)
    (hPac : (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst ≪ volume) :
    ∫ x, |(flx_rhoN ζ β f N hN t x).toReal - ∫ v, f t (x, v)| ≤ Real.sqrt (2 * D) := by
  haveI : IsProbabilityMeasure (firstMarginal (N := N) ζ β f t (by omega)) := by
    haveI := flx_prob ζ hζ β hf (by omega : 1 ≤ N) ht
    unfold firstMarginal; infer_instance
  haveI hPp : IsProbabilityMeasure ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hrt_pos := flx_rt_pos hf ht
  have hrt_ne0 : ∀ x, flx_rhot f t x ≠ 0 := fun x => by
    unfold flx_rhot; exact (ENNReal.ofReal_pos.2 (hrt_pos x)).ne'
  have hrt_ne_top : ∀ x, flx_rhot f t x ≠ ⊤ := fun x => by
    unfold flx_rhot; exact ENNReal.ofReal_ne_top
  have hrt_eq : ∀ x, (flx_rhot f t x).toReal = ∫ v, f t (x, v) := fun x => by
    unfold flx_rhot; exact ENNReal.toReal_ofReal (hrt_pos x).le
  have hQprob : IsProbabilityMeasure (volume.withDensity (flx_rhot f t)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold flx_rhot
    rw [← ofReal_integral_eq_lintegral_ofReal (flx_rt_int hf ht) (ae_of_all _ fun x => (hrt_pos x).le),
      hrt1, ENNReal.ofReal_one]
  have hne : klDiv ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst)
      (volume.withDensity (flx_rhot f t)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hKLr := ENNReal.toReal_le_of_le_ofReal hD hKL
  have hgm : Measurable (fun x => flx_rhoN ζ β f N hN t x / flx_rhot f t x) :=
    (Measure.measurable_rnDeriv _ _).div (flx_meas_rhot hf ht)
  have hPdens : volume.withDensity (flx_rhoN ζ β f N hN t) =
      (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst :=
    Measure.withDensity_rnDeriv_eq _ _ hPac
  have hgQ : (volume.withDensity (flx_rhot f t)).withDensity
      (fun x => flx_rhoN ζ β f N hN t x / flx_rhot f t x) =
      (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst := by
    rw [← withDensity_mul₀ (flx_meas_rhot hf ht).aemeasurable hgm.aemeasurable, ← hPdens]
    congr 1
    funext x
    exact ENNReal.mul_div_cancel' (fun h => absurd h (hrt_ne0 x)) (fun h => absurd h (hrt_ne_top x))
  have hfin : ∫⁻ x, flx_rhoN ζ β f N hN t x / flx_rhot f t x ∂(volume.withDensity (flx_rhot f t)) ≠ ⊤ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (flx_meas_rhot hf ht) hgm]
    have h2 : ∫⁻ x, (flx_rhot f t * fun x => flx_rhoN ζ β f N hN t x / flx_rhot f t x) x ∂volume
        = ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst) univ := by
      rw [← hPdens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      congr 1
      funext x
      exact ENNReal.mul_div_cancel' (fun h => absurd h (hrt_ne0 x)) (fun h => absurd h (hrt_ne_top x))
    rw [h2]
    exact measure_ne_top _ _
  have hint : Integrable (fun x => flx_rhoN ζ β f N hN t x / flx_rhot f t x)
      (volume.withDensity (flx_rhot f t)) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [enorm_eq_self]
    exact lt_top_iff_ne_top.2 hfin
  have hid : tvDist ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst)
      (volume.withDensity (flx_rhot f t)) =
      ∫ x, |(flx_rhoN ζ β f N hN t x).toReal - ∫ v, f t (x, v)| := by
    rw [← hgQ, tvDist_withDensity_self_eq_integral hint,
      integral_withDensity_eq_integral_toReal_smul (flx_meas_rhot hf ht)
        (ae_of_all _ fun x => lt_top_iff_ne_top.2 (hrt_ne_top x))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [smul_eq_mul, ENNReal.toReal_div, hrt_eq x, ← hrt_eq x]
    exact flx_abs_aux _ _ (by rw [hrt_eq x]; exact hrt_pos x)
  have hp := CoulombCutoff.tvDist_le_sqrt_klDiv _ _ hne
  rw [hid] at hp
  exact hp.trans (Real.sqrt_le_sqrt (by linarith))

end ChaosF.Proofs
