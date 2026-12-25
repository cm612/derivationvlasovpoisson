module

public import ChaosF.Final.Proofs.SgaDefs
public import ChaosF.Final.Proofs.FluxDefs
public import ChaosF.Final.Proofs.FluxF7L1
public import ChaosF.Final.Proofs.FluxKer
public import ChaosF.Final.Proofs.WeaC2
public import ChaosF.Final.Proofs.WeaC3
public import ChaosF.Final.Proofs.WeaInt1
public import ChaosF.Final.Proofs.WeaCBase
public import ChaosF.Final.Proofs.SgaRM
public import ChaosF.Final.Proofs.FluxEq
public import ChaosF.Final.Proofs.WeaRem
public import ChaosF.Final.Proofs.SgaIG

/-! # Job S-A, A4 step 4 (prefix `sgi_`): the Fubini identity for the kernel convolution (K odd)

* `sgi_dual_gen`: for a finite measure `mu` on phase space, `int (K*J) dmu = - int <E_mu, J> dy` with
  `E_mu(y) = int K(y - z) dmu(z)` (Fubini with the kernel bound `flx_kernel_split`, and `K` odd).
* `sgi_E_phase`: `int f_t(z) K(y - z.1) dz = E f_t(y)` (phase form of the mean field).
* `sgi_IE`: `E_N - E` is integrable against the first marginal, from `flx_B < infinity`.
* `sgi_KJ_split`: `int (K*J) (dg - f) = - int <A, E_N - E> f` (the mean-field term of `sga_A4`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- Duality for a finite measure: `int (K*J) dmu = - int <int K(y - z) dmu(z), J(y)> dy`. -/
theorem sgi_dual_gen (μ : Measure Phase) [IsFiniteMeasure μ] (J : Pos → Pos) (hJm : Measurable J)
    (B c : ℝ) (hc : 0 < c) (hJb : ∀ y, ‖J y‖ ≤ B * Real.exp (-(c * ‖y‖)))
    (hKz : ∀ y : Pos, Integrable (fun z : Phase => CoulombCutoff.coulombKernel 1 (z.1 - y)) μ) :
    Integrable (fun y : Pos => inner ℝ (∫ z, CoulombCutoff.coulombKernel 1 (y - z.1) ∂μ) (J y)) ∧
      ∫ z, kernelConvolution J z.1 ∂μ =
        -∫ y : Pos, inner ℝ (∫ z, CoulombCutoff.coulombKernel 1 (y - z.1) ∂μ) (J y) := by
  set w : Pos → ℝ := fun y => Real.exp (-(c * ‖y‖)) with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => (Real.exp_pos _).le
  have hwM : ∀ y, w y ≤ 1 := fun y => Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hc.le (norm_nonneg y); linarith)
  have hwi : Integrable w := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  set Bp : ℝ := |B| with hBp
  have hJb' : ∀ y, ‖J y‖ ≤ Bp * w y := fun y =>
    (hJb y).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (hw0 y))
  obtain ⟨Mk, hMk⟩ : ∃ Mk : ℝ, ∀ x : Pos, ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y ≤ Mk :=
    ⟨_, fun x => flx_kernel_split 1 1 one_pos w hw0 hwM hwi x⟩
  have hKm : Measurable (fun p : Phase × Pos => CoulombCutoff.coulombKernel 1 (p.1.1 - p.2)) :=
    wc2_K_meas.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)
  have hG_m : Measurable (fun p : Phase × Pos => inner ℝ (CoulombCutoff.coulombKernel 1 (p.1.1 - p.2)) (J p.2)) :=
    Measurable.inner (𝕜 := ℝ) hKm (hJm.comp measurable_snd)
  have hKint : ∀ x : Pos, Integrable (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y) :=
    fun x => flx_kint x w hw0 hwi 1 (ae_of_all _ hwM)
  have hbound : ∀ (z : Phase) (y : Pos),
      ‖inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y)‖ ≤
        Bp * (‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖ * w y) := fun z y => by
    refine (norm_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (hJb' y) (norm_nonneg (CoulombCutoff.coulombKernel 1 (z.1 - y)))
    linarith
  have hGint : Integrable (fun p : Phase × Pos => inner ℝ (CoulombCutoff.coulombKernel 1 (p.1.1 - p.2)) (J p.2))
      (μ.prod volume) := by
    rw [integrable_prod_iff hG_m.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => ?_, ?_⟩
    · exact Integrable.mono' ((hKint z.1).const_mul Bp)
        (hG_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun y => hbound z y)
    · have hmeas : Measurable (fun z : Phase => ∫ y : Pos,
          ‖inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y)‖ ∂volume) :=
        (hG_m.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      refine Integrable.mono' (integrable_const (Bp * Mk)) hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      have hnn : 0 ≤ ∫ y : Pos, ‖inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y)‖ :=
        integral_nonneg (fun y => norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      calc ∫ y : Pos, ‖inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y)‖
          ≤ ∫ y : Pos, Bp * (‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖ * w y) :=
            integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) ((hKint z.1).const_mul Bp)
              (ae_of_all _ fun y => hbound z y)
        _ = Bp * ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 (z.1 - y)‖ * w y := integral_const_mul _ _
        _ ≤ Bp * Mk := mul_le_mul_of_nonneg_left (hMk z.1) (abs_nonneg B)
  -- oddness of the kernel and the per-`y` identity
  have hodd : ∀ x : Pos, CoulombCutoff.coulombKernel 1 (-x) = -CoulombCutoff.coulombKernel 1 x := fun x => by
    simp only [CoulombCutoff.coulombKernel, norm_neg, smul_neg]
  have hkey : ∀ y : Pos, ∫ z : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y) ∂μ =
      -inner ℝ (∫ z : Phase, CoulombCutoff.coulombKernel 1 (y - z.1) ∂μ) (J y) := fun y => by
    have hneg : ∫ z : Phase, CoulombCutoff.coulombKernel 1 (z.1 - y) ∂μ =
        -∫ z : Phase, CoulombCutoff.coulombKernel 1 (y - z.1) ∂μ := by
      rw [← integral_neg]
      congr 1
      funext z
      rw [← neg_sub (y) (z.1), hodd]
    calc ∫ z : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y) ∂μ
        = ∫ z : Phase, inner ℝ (J y) (CoulombCutoff.coulombKernel 1 (z.1 - y)) ∂μ :=
          integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
      _ = inner ℝ (J y) (∫ z : Phase, CoulombCutoff.coulombKernel 1 (z.1 - y) ∂μ) := integral_inner (hKz y) (J y)
      _ = inner ℝ (∫ z : Phase, CoulombCutoff.coulombKernel 1 (z.1 - y) ∂μ) (J y) := real_inner_comm _ _
      _ = -inner ℝ (∫ z : Phase, CoulombCutoff.coulombKernel 1 (y - z.1) ∂μ) (J y) := by
          rw [hneg, inner_neg_left]
  have hY : Integrable (fun y : Pos => ∫ z : Phase,
      inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y) ∂μ) volume :=
    hGint.integral_prod_right
  constructor
  · have hfun : (fun y : Pos => inner ℝ (∫ z : Phase, CoulombCutoff.coulombKernel 1 (y - z.1) ∂μ) (J y)) =
        fun y => -∫ z : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y) ∂μ := by
      funext y
      rw [hkey y, neg_neg]
    rw [hfun]
    exact hY.neg
  · have hfirst : ∫ z : Phase, kernelConvolution J z.1 ∂μ =
        ∫ z : Phase, (∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (z.1 - y)) (J y)) ∂μ := rfl
    rw [hfirst, integral_integral_swap hGint]
    simp_rw [hkey]
    rw [integral_neg]

/-- The phase form of the mean field: `int f_t(z) K(y - z.1) dz = E f_t(y)`. -/
theorem sgi_E_phase {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ∫ z : Phase, f t z • CoulombCutoff.coulombKernel 1 (y - z.1) = E f t y := by
  have hc : 0 < c := hf.c_pos
  have hcont : Continuous (f t) := by
    have h1 : ContinuousOn (fun z : Phase => f t z) univ := by
      have h3 : ContinuousOn (fun z : Phase => ((t, z) : ℝ × Phase)) univ :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact hf.smooth.continuousOn.comp h3 (fun z _ => ⟨ht, mem_univ z⟩)
    exact continuousOn_univ.mp h1
  have hfm : Measurable (f t) := hcont.measurable
  set w : Pos → ℝ := fun v => Real.exp (-(c * ‖v‖)) with hw
  have hw0 : ∀ v, 0 ≤ w v := fun v => (Real.exp_pos _).le
  have hwM : ∀ v, w v ≤ 1 := fun v => Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hc.le (norm_nonneg v); linarith)
  have hwi : Integrable w := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hKint := flx_kint y w hw0 hwi 1 (ae_of_all _ hwM)
  have hprod : Integrable (fun z : Phase => (‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ * w z.1) * w z.2)
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    exact hKint.mul_prod hwi
  have hfb : ∀ z : Phase, ‖f t z‖ ≤ C * (w z.1 * w z.2) := fun z => by
    have h := hf.density_derivatives t ht z 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at h
    have he : Real.exp (-c * (‖z.1‖ + ‖z.2‖)) = w z.1 * w z.2 := by
      simp only [hw]
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖f t z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := h
      _ = C * (w z.1 * w z.2) := by rw [he]
  have hKm : Measurable (fun z : Phase => CoulombCutoff.coulombKernel 1 (y - z.1)) :=
    wc2_K_meas.comp (measurable_const.sub measurable_fst)
  have hF : Integrable (fun z : Phase => f t z • CoulombCutoff.coulombKernel 1 (y - z.1))
      (volume : Measure Phase) := by
    refine Integrable.mono' (hprod.const_mul C) (hfm.smul hKm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_smul]
    calc ‖f t z‖ * ‖CoulombCutoff.coulombKernel 1 (y - z.1)‖
        ≤ (C * (w z.1 * w z.2)) * ‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ :=
          mul_le_mul_of_nonneg_right (hfb z) (norm_nonneg _)
      _ = C * ((‖CoulombCutoff.coulombKernel 1 (y - z.1)‖ * w z.1) * w z.2) := by ring
  rw [Measure.volume_eq_prod] at hF ⊢
  rw [integral_prod _ hF]
  simp only [integral_smul_const]
  simp only [E, CoulombCutoff.selfField, CoulombCutoff.spatialDensity]

/-- `E_N - E` is integrable against the first marginal when `flx_B` is finite. -/
theorem sgi_IE (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (u : ℝ) (hu : u ∈ Icc 0 T)
    (hB : flx_B ζ β f N hN u < ⊤) :
    Integrable (fun z : Phase => fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
      (firstMarginal (N := N) ζ β f u (by omega)) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hwin : u ∈ paddedWindow T pad := ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩
  refine ⟨?_, ?_⟩
  · exact ((fe_flux_meas ζ β hζ hf hN1 hN0 u).comp measurable_fst |>.sub
      ((wrm_E_meas hf hwin).comp measurable_fst)).aestronglyMeasurable
  · have key : ∫⁻ z, ‖fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1‖ₑ
        ∂(firstMarginal (N := N) ζ β f u (by omega)) < ⊤ := by
      simpa [flx_B, eNorm_eq_nnNorm] using hB
    exact key

/-- The mean-field identity: `int (K*J_phi)(dg - f) = - int <A, E_N - E> f`, with `A = nabla_v phi`. -/
theorem sgi_KJ_split (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ) (hT : 0 < T)
    (hpad : 0 < pad) (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ)
    {N : ℕ} (hN : 2 ≤ N) (J : ℝ → Phase → Pos) (hJ : sgaIsFlux ζ β T f N hN J) (u : ℝ) (hu : u ∈ Icc 0 T)
    (hIE : Integrable (fun z : Phase => fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
      (firstMarginal (N := N) ζ β f u (by omega))) :
    (∫ z, kernelConvolution (testCurrent f φ u) z.1 ∂(firstMarginal (N := N) ζ β f u (by omega))) -
        ∫ z, kernelConvolution (testCurrent f φ u) z.1 * f u z =
      -∫ z, inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hwin : u ∈ paddedWindow T pad := ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩
  have hc : 0 < c₀ := hf.c_pos
  have hfm : Measurable (f u) := sgi_f_meas hf hwin
  have hfint : Integrable (f u) (volume : Measure Phase) := (hf.probability u hwin).1
  have hpos : ∀ z : Phase, 0 < f u z := hf.positive u hwin
  haveI : IsProbabilityMeasure (particleLaw (N := N) ζ β f u) := flx_prob ζ hζ β hf hN1 hu
  haveI : IsFiniteMeasure (firstMarginal (N := N) ζ β f u hN0) := by
    unfold firstMarginal
    infer_instance
  have hJm : Measurable (testCurrent f φ u) := wc3_J_meas hf hφ hwin
  have hJb : ∀ y : Pos, ‖testCurrent f φ u y‖ ≤
      (K * C₀ * ∫ v : Pos, Real.exp (-(c₀ * ‖v‖))) * Real.exp (-(c₀ * ‖y‖)) :=
    fun y => wcb_J_bound hf hφ hwin y
  -- the second measure `f_u(z) dz` as a `withDensity`
  have hdens : Measurable (fun z : Phase => ENNReal.ofReal (f u z)) := ENNReal.measurable_ofReal.comp hfm
  have hfin : ∀ᵐ z ∂(volume : Measure Phase), ENNReal.ofReal (f u z) < ⊤ :=
    ae_of_all _ fun z => ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure ((volume : Measure Phase).withDensity fun z => ENNReal.ofReal (f u z)) :=
    isFiniteMeasure_withDensity_ofReal hfint.hasFiniteIntegral
  have htr : ∀ z : Phase, (ENNReal.ofReal (f u z)).toReal = f u z :=
    fun z => ENNReal.toReal_ofReal (hpos z).le
  have hwdP : ∀ g : Phase → Pos,
      ∫ z, g z ∂((volume : Measure Phase).withDensity fun z => ENNReal.ofReal (f u z)) =
        ∫ z, f u z • g z := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul hdens hfin g]
    simp only [htr]
  have hwdR : ∀ g : Phase → ℝ,
      ∫ z, g z ∂((volume : Measure Phase).withDensity fun z => ENNReal.ofReal (f u z)) =
        ∫ z, f u z * g z := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul hdens hfin g]
    simp only [htr, smul_eq_mul]
  have hKz2 : ∀ y : Pos, Integrable (fun z : Phase => CoulombCutoff.coulombKernel 1 (z.1 - y))
      ((volume : Measure Phase).withDensity fun z => ENNReal.ofReal (f u z)) := by
    intro y
    rw [integrable_withDensity_iff_integrable_smul' hdens hfin]
    simp only [htr]
    exact sgi_fKv_int hf hwin y
  -- the first marginal: `K(z.1 - y)` is integrable by the flux bound and oddness of `K`
  have hodd : ∀ x : Pos, CoulombCutoff.coulombKernel 1 (-x) = -CoulombCutoff.coulombKernel 1 x := fun x => by
    simp only [CoulombCutoff.coulombKernel, norm_neg, smul_neg]
  have hkey : ∀ a b : Pos, CoulombCutoff.coulombKernel 1 (a - b) = -CoulombCutoff.coulombKernel 1 (b - a) :=
    fun a b => by rw [← neg_sub b a, hodd]
  have hKz1 : ∀ y : Pos, Integrable (fun z : Phase => CoulombCutoff.coulombKernel 1 (z.1 - y))
      (firstMarginal (N := N) ζ β f u hN0) := by
    intro y
    refine (((hJ u hu).2.1 y).neg).congr (ae_of_all _ fun z => ?_)
    show -CoulombCutoff.coulombKernel 1 (y - z.1) = CoulombCutoff.coulombKernel 1 (z.1 - y)
    rw [hkey z.1 y]
  -- the two dual identities
  obtain ⟨ia1, ea⟩ := sgi_dual_gen (firstMarginal (N := N) ζ β f u hN0) (testCurrent f φ u) hJm
    (K * C₀ * ∫ v : Pos, Real.exp (-(c₀ * ‖v‖))) c₀ hc hJb hKz1
  obtain ⟨ia2, eb⟩ := sgi_dual_gen ((volume : Measure Phase).withDensity fun z => ENNReal.ofReal (f u z))
    (testCurrent f φ u) hJm (K * C₀ * ∫ v : Pos, Real.exp (-(c₀ * ‖v‖))) c₀ hc hJb hKz2
  have eN : ∀ y : Pos, ∫ z : Phase, CoulombCutoff.coulombKernel 1 (y - z.1)
      ∂(firstMarginal (N := N) ζ β f u hN0) = fluxField (N := N) ζ β f u hN0 y :=
    fun y => rfl
  have eE : ∀ y : Pos, ∫ z : Phase, CoulombCutoff.coulombKernel 1 (y - z.1)
      ∂((volume : Measure Phase).withDensity fun z => ENNReal.ofReal (f u z)) = E f u y :=
    fun y => (hwdP (fun z : Phase => CoulombCutoff.coulombKernel 1 (y - z.1))).trans (sgi_E_phase hf hwin y)
  simp only [eN] at ia1 ea
  simp only [eE] at ia2 eb
  have hkc : ∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1
      ∂((volume : Measure Phase).withDensity fun z => ENNReal.ofReal (f u z)) =
        ∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1 * f u z :=
    (hwdR (fun z : Phase => kernelConvolution (testCurrent f φ u) z.1)).trans
      (integral_congr_ae (ae_of_all _ fun z => mul_comm _ _))
  -- the current `Phi(z) = f_u(z) grad_v phi(z)` and its integrability
  have hΦm : Measurable (fun z : Phase => f u z • velocityGrad φ u z) :=
    hfm.smul (wc3_cont_vg hφ hwin).measurable
  have hΦb : ∀ z : Phase, ‖f u z • velocityGrad φ u z‖ ≤ K * f u z := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (hpos z).le, mul_comm K]
    exact mul_le_mul_of_nonneg_left (wcb_vel_bound hφ hwin z) (hpos z).le
  have hΦint : Integrable (fun z : Phase => f u z • velocityGrad φ u z) (volume : Measure Phase) :=
    (hfint.const_mul K).mono' hΦm.aestronglyMeasurable (ae_of_all _ hΦb)
  have hEb : ∀ x : Pos, ‖E f u x‖ ≤ C₀ := fun x => by
    have h := hf.field_score_derivatives u hwin (x, 0) 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at h
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
  have hfe : Measurable (fun x : Pos => fluxField (N := N) ζ β f u hN0 x) :=
    fe_flux_meas ζ β hζ hf hN1 hN0 u
  have hGm : Measurable (fun z : Phase => fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1) :=
    (hfe.comp measurable_fst).sub ((wrm_E_meas hf hwin).comp measurable_fst)
  have hΨint : Integrable (fun z : Phase => inner ℝ (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1)
      (f u z • velocityGrad φ u z)) (volume : Measure Phase) := by
    have hg : Integrable (fun z : Phase => K * (f u z * ‖fluxField (N := N) ζ β f u hN0 z.1‖)
        + (K * C₀) * f u z) (volume : Measure Phase) :=
      ((sgi_flux_int ζ hζ β hf hN hwin).const_mul K).add (hfint.const_mul (K * C₀))
    refine hg.mono' (Measurable.inner (𝕜 := ℝ) hGm hΦm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hG : ‖fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1‖
        ≤ ‖fluxField (N := N) ζ β f u hN0 z.1‖ + C₀ :=
      (norm_sub_le _ _).trans (by have := hEb z.1; linarith)
    calc ‖inner ℝ (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1) (f u z • velocityGrad φ u z)‖
        ≤ ‖fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1‖ * ‖f u z • velocityGrad φ u z‖ :=
          norm_inner_le_norm _ _
      _ ≤ (‖fluxField (N := N) ζ β f u hN0 z.1‖ + C₀) * (K * f u z) :=
          mul_le_mul hG (hΦb z) (norm_nonneg _) (add_nonneg (norm_nonneg _) hf.C_pos.le)
      _ = K * (f u z * ‖fluxField (N := N) ζ β f u hN0 z.1‖) + (K * C₀) * f u z := by ring
  -- Fubini: `∫ <G, J> dy = ∫ <G(z.1), Phi(z)> dz`
  have hΨp : Integrable (fun z : Phase => inner ℝ (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1)
      (f u z • velocityGrad φ u z)) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]
    exact hΨint
  have hΦp : Integrable (fun z : Phase => f u z • velocityGrad φ u z)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]
    exact hΦint
  have hD1 : ∀ᵐ y ∂(volume : Measure Pos), inner ℝ (fluxField (N := N) ζ β f u hN0 y - E f u y)
      (testCurrent f φ u y) = ∫ v : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y - E f u y)
        (f u (y, v) • velocityGrad φ u (y, v)) := by
    filter_upwards [hΦp.prod_right_ae] with y hy
    exact (integral_inner hy (fluxField (N := N) ζ β f u hN0 y - E f u y)).symm
  have hpt : ∀ z : Phase, inner ℝ (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1)
      (f u z • velocityGrad φ u z) = inner ℝ (velocityGrad φ u z)
        (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1) * f u z := fun z => by
    rw [real_inner_smul_right, real_inner_comm (velocityGrad φ u z)
      (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1), mul_comm]
  have hFub : ∫ y : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y - E f u y) (testCurrent f φ u y)
      = ∫ z : Phase, inner ℝ (velocityGrad φ u z)
        (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1) * f u z := by
    calc ∫ y : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y - E f u y) (testCurrent f φ u y)
        = ∫ y : Pos, ∫ v : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y - E f u y)
          (f u (y, v) • velocityGrad φ u (y, v)) := integral_congr_ae hD1
      _ = ∫ z : Phase, inner ℝ (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1)
          (f u z • velocityGrad φ u z) := (integral_prod _ hΨp).symm
      _ = ∫ z : Phase, inner ℝ (velocityGrad φ u z)
          (fluxField (N := N) ζ β f u hN0 z.1 - E f u z.1) * f u z := integral_congr_ae (ae_of_all _ hpt)
  -- splitting the two dual identities
  have hsplit : (∫ y : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y) (testCurrent f φ u y))
      - (∫ y : Pos, inner ℝ (E f u y) (testCurrent f φ u y))
      = ∫ y : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y - E f u y) (testCurrent f φ u y) := by
    have h1 : ∫ y : Pos, (inner ℝ (fluxField (N := N) ζ β f u hN0 y) (testCurrent f φ u y)
        - inner ℝ (E f u y) (testCurrent f φ u y))
        = ∫ y : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y - E f u y) (testCurrent f φ u y) :=
      integral_congr_ae (ae_of_all _ fun y => by simp only [inner_sub_left])
    rw [← h1]
    exact (integral_sub ia1 ia2).symm
  rw [← hkc, ea, eb]
  have e2 : -(∫ y : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y) (testCurrent f φ u y))
      - -(∫ y : Pos, inner ℝ (E f u y) (testCurrent f φ u y))
      = -((∫ y : Pos, inner ℝ (fluxField (N := N) ζ β f u hN0 y) (testCurrent f φ u y))
        - (∫ y : Pos, inner ℝ (E f u y) (testCurrent f φ u y))) := by ring
  rw [e2, hsplit, hFub]

end ChaosF.Proofs
