module

public import VPFPChaos.Tracking.A1.Cylinder
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Block A1: spherical and cylindrical reduction for radial integrals

This file proves the half-plane polar formula, the cosine substitution on `(0, π)`, and the
spherical reduction of a radial-weighted integral on `ℝ³` to a one-dimensional radial
integral with an angular integral over a cosine parameter.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open scoped NNReal ENNReal

/-- First coordinate of the inverse cylindrical split. -/
lemma trkA1_cylEquiv_symm_fst (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (trkA1_cylEquiv.symm p) 0 = p.1 := by
  have h := trkA1_cylEquiv_apply (trkA1_cylEquiv.symm p)
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact congrArg Prod.fst h.symm

/-- Second component of the inverse cylindrical split. -/
lemma trkA1_cylEquiv_symm_snd (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    trkA1_cylE2 (trkA1_cylEquiv.symm p) = p.2 := by
  have h := trkA1_cylEquiv_apply (trkA1_cylEquiv.symm p)
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact congrArg Prod.snd h.symm

/-- Norm formula for the inverse cylindrical split. -/
lemma trkA1_cylEquiv_symm_norm (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ‖trkA1_cylEquiv.symm p‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) := by
  rw [trkA1_norm_eq_cyl, trkA1_cylEquiv_symm_fst, trkA1_cylEquiv_symm_snd]

/-- The upper half-plane differs from `polarCoord.target` by a null set in angular
coordinates: the polar change of variables for `lintegral` on `{s > 0}`. -/
lemma trkA1_lintegral_halfplane_polar (Φ : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in {q : ℝ × ℝ | 0 < q.2}, Φ q =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal p.1 * Φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun q => if 0 < q.2 then Φ q else 0
  have hF : ∫⁻ q : ℝ × ℝ, F q = ∫⁻ q in {q : ℝ × ℝ | 0 < q.2}, Φ q := by
    have hs : MeasurableSet {q : ℝ × ℝ | 0 < q.2} :=
      isOpen_lt continuous_const continuous_snd |>.measurableSet
    rw [← lintegral_indicator hs (f := Φ)]
    refine lintegral_congr fun q => ?_
    by_cases hq : 0 < q.2 <;> simp [F, Set.indicator, hq]
  rw [← hF]
  rw [← lintegral_comp_polarCoord_symm F]
  simp only [smul_eq_mul]
  -- restrict from target to Ioi 0 x Ioo 0 pi
  set T : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi with hTdef
  have hTmeas : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hTsub : T ⊆ polarCoord.target := by
    rw [htarget, hTdef]
    exact prod_mono (le_refl _) (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)
  have hzero : ∫⁻ p in polarCoord.target \ T,
      ENNReal.ofReal p.1 * F (polarCoord.symm p) = 0 := by
    have hmeasdiff : MeasurableSet (polarCoord.target \ T) :=
      polarCoord.open_target.measurableSet.diff hTmeas
    refine setLIntegral_eq_zero hmeasdiff ?_
    intro p hp
    have hp1 : 0 < p.1 := hp.1.1
    have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.1.2
    have hnotT : ¬ (p.2 ∈ Ioo (0 : ℝ) Real.pi) := by
      intro hmem
      exact hp.2 ⟨hp1, hmem⟩
    have hsin : p.1 * Real.sin p.2 ≤ 0 := by
      have hsin' : Real.sin p.2 ≤ 0 := by
        by_cases hle : p.2 ≤ 0
        · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hp2.1.le
        · exfalso
          exact hnotT ⟨lt_of_not_ge hle, hp2.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos hp1.le hsin'
    have hnot : ¬ 0 < p.1 * Real.sin p.2 := by linarith
    simp [F, polarCoord, hnot]
  have hsplit := lintegral_inter_add_sdiff (μ := volume)
    (fun p => ENNReal.ofReal p.1 * F (polarCoord.symm p)) polarCoord.target hTmeas
  -- hsplit : ∫ in target ∩ T + ∫ in target \ T = ∫ in target
  rw [← hsplit, hzero, add_zero]
  have hinter : polarCoord.target ∩ T = T := inter_eq_right.mpr hTsub
  rw [hinter]
  refine setLIntegral_congr_fun hTmeas fun p hp => ?_
  simp only [F, polarCoord]
  have hp1 : 0 < p.1 := hp.1
  have hsin : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have hpos : 0 < p.1 * Real.sin p.2 := mul_pos hp1 hsin
  simp [hpos]

/-- `cos` maps `(0, π)` onto `(-1, 1)` strictly decreasingly. -/
lemma trkA1_cos_image_Ioo : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 : θ < Real.pi := hθ.2
    have h0 : 0 < θ := hθ.1
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
    have hsq : Real.cos θ ^ 2 < 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos hsin]
    have habs : |Real.cos θ| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      exact hsq
    have hlt1 : Real.cos θ < 1 := by linarith [(abs_lt.mp habs).2]
    have hgt1 : -1 < Real.cos θ := by linarith [(abs_lt.mp habs).1]
    exact ⟨hgt1, hlt1⟩
  · rintro ⟨ht1, ht2⟩
    refine ⟨Real.arccos t, ⟨?_, ?_⟩, ?_⟩
    · exact Real.arccos_pos.mpr ht2
    · exact Real.arccos_lt_pi.mpr ht1
    · exact Real.cos_arccos ht1.le ht2.le

/-- Substitution `t = cos θ` on `(0, π)`. -/
lemma trkA1_lintegral_cos_subst (u : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, u t =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) * u (Real.cos θ) := by
  have h := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    (f := Real.cos) (f' := fun θ => -Real.sin θ) measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.antitoneOn.mono Ioo_subset_Icc_self)
    u
  rw [trkA1_cos_image_Ioo] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp

/-- Spherical reduction: integration over `ℝ³` of a radial weight times a function of the
radius and of the normalised first coordinate reduces to `2π ∫ R² h(R) (∫_{-1}^1 F(R,t) dt)`. -/
lemma trkA1_lintegral_sphere (h : ℝ → ℝ≥0∞) (F : ℝ → ℝ → ℝ≥0∞)
    (hh : Measurable h) (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    ∫⁻ y : Pos, h ‖y‖ * F ‖y‖ (y 0 / ‖y‖) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * h R *
          (∫⁻ t in Ioo (-1 : ℝ) 1, F R t) := by
  let gy : ℝ → ℝ → ℝ≥0∞ := fun y0 r =>
    h (Real.sqrt (y0 ^ 2 + r ^ 2)) *
      F (Real.sqrt (y0 ^ 2 + r ^ 2)) (y0 / Real.sqrt (y0 ^ 2 + r ^ 2))
  have hsqrt_cont : Continuous (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) := by fun_prop
  have hgy_joint : Measurable fun q : ℝ × ℝ => gy q.1 q.2 := by
    have h1 : Measurable (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) :=
      hsqrt_cont.measurable
    have h2 : Measurable (fun q : ℝ × ℝ =>
        q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) :=
      measurable_fst.div h1
    exact (hh.comp h1).mul (hF.comp (h1.prodMk h2))
  have hgy_meas : ∀ y0 : ℝ, Measurable (gy y0) := by
    intro y0
    have h1 : Measurable (fun r : ℝ => Real.sqrt (y0 ^ 2 + r ^ 2)) := by
      have : Continuous (fun r : ℝ => Real.sqrt (y0 ^ 2 + r ^ 2)) := by fun_prop
      exact this.measurable
    have h2 : Measurable (fun r : ℝ => y0 / Real.sqrt (y0 ^ 2 + r ^ 2)) :=
      measurable_const.div h1
    exact (hh.comp h1).mul (hF.comp (h1.prodMk h2))
  have hlin : ∫⁻ y : Pos, h ‖y‖ * F ‖y‖ (y 0 / ‖y‖) =
      ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin 2), gy p.1 ‖p.2‖ := by
    rw [← trkA1_cylEquiv_measurePreserving.symm.lintegral_comp_emb
      trkA1_cylEquiv.symm.measurableEmbedding
      (fun y : Pos => h ‖y‖ * F ‖y‖ (y 0 / ‖y‖))]
    refine lintegral_congr fun p => ?_
    simp only [gy]
    rw [trkA1_cylEquiv_symm_norm, trkA1_cylEquiv_symm_fst]
  rw [hlin]
  have hpair_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => gy p.1 ‖p.2‖) := by
    have hnorm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ‖p.2‖) :=
      continuous_norm.comp continuous_snd |>.measurable
    exact hgy_joint.comp (measurable_fst.prodMk hnorm)
  rw [Measure.volume_eq_prod]
  rw [lintegral_prod (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => gy p.1 ‖p.2‖)
    hpair_meas.aemeasurable]
  have hstep : ∀ y0 : ℝ, ∫⁻ z : EuclideanSpace ℝ (Fin 2), gy y0 ‖z‖ =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * gy y0 r := by
    intro y0
    exact trkA1_lintegral_radial_fin_two (gy y0) (hgy_meas y0)
  simp_rw [hstep]
  -- pull out the constant `2π` from the outer integral
  let K : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal q.2 * gy q.1 q.2
  have hK_meas : Measurable K := by
    have hof : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.2) :=
      ENNReal.measurable_ofReal.comp measurable_snd
    exact hof.mul hgy_joint
  have hinner_meas : Measurable (fun y0 : ℝ =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * gy y0 r) := by
    have hcur : Measurable (Function.uncurry fun y0 r : ℝ =>
        ENNReal.ofReal r * gy y0 r) := by
      show Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.2 * gy p.1 p.2)
      exact hK_meas
    exact hcur.lintegral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))
  rw [lintegral_const_mul _ hinner_meas]
  congr 1
  have hprod : ∫⁻ y0 : ℝ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * gy y0 r =
      ∫⁻ q in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), K q := by
    symm
    rw [Measure.volume_eq_prod]
    rw [setLIntegral_prod K hK_meas.aemeasurable]
    simp only [setLIntegral_univ]
    rfl
  rw [hprod]
  rw [show (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) = {q : ℝ × ℝ | 0 < q.2} from by
    ext q; simp]
  rw [trkA1_lintegral_halfplane_polar K]
  -- evaluate the integrand on the polar image and split the integral
  have hTmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hcongr : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal p.1 * K (p.1 * Real.cos p.2, p.1 * Real.sin p.2) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi,
        (ENNReal.ofReal (p.1 ^ 2) * h p.1) *
          (ENNReal.ofReal (Real.sin p.2) * F p.1 (Real.cos p.2)) := by
    refine setLIntegral_congr_fun hTmeas fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    have hsin : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
    have hsqrt : Real.sqrt ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) = p.1 := by
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hp1.le]
    have hquot : p.1 * Real.cos p.2 / p.1 = Real.cos p.2 := by
      field_simp [hp1.ne']
    simp only [K, gy, hsqrt, hquot]
    rw [show ENNReal.ofReal (p.1 * Real.sin p.2) =
        ENNReal.ofReal p.1 * ENNReal.ofReal (Real.sin p.2) from
      ENNReal.ofReal_mul hp1.le]
    rw [show ENNReal.ofReal (p.1 ^ 2) =
        ENNReal.ofReal p.1 * ENNReal.ofReal p.1 from by
      rw [sq, ENNReal.ofReal_mul hp1.le]]
    ring
  rw [hcongr]
  have hm : Measurable (fun p : ℝ × ℝ =>
      (ENNReal.ofReal (p.1 ^ 2) * h p.1) *
        (ENNReal.ofReal (Real.sin p.2) * F p.1 (Real.cos p.2))) := by
    have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2) * h p.1) :=
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)).mul (hh.comp measurable_fst)
    have h2 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.sin p.2) * F p.1 (Real.cos p.2)) := by
      refine (ENNReal.measurable_ofReal.comp
        (Real.continuous_sin.comp continuous_snd).measurable).mul ?_
      exact hF.comp (measurable_fst.prodMk (Real.continuous_cos.comp continuous_snd).measurable)
    exact h1.mul h2
  rw [Measure.volume_eq_prod]
  rw [setLIntegral_prod _ hm.aemeasurable]
  simp only [Prod.fst, Prod.snd]
  -- inner theta integral
  have htheta : ∀ R : ℝ,
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        (ENNReal.ofReal (R ^ 2) * h R) *
          (ENNReal.ofReal (Real.sin θ) * F R (Real.cos θ)) =
      (ENNReal.ofReal (R ^ 2) * h R) * (∫⁻ t in Ioo (-1 : ℝ) 1, F R t) := by
    intro R
    have hm : Measurable (fun θ : ℝ => ENNReal.ofReal (Real.sin θ) * F R (Real.cos θ)) := by
      refine (ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable).mul ?_
      exact hF.comp (measurable_const.prodMk Real.continuous_cos.measurable)
    rw [lintegral_const_mul _ hm]
    congr 1
    rw [← trkA1_lintegral_cos_subst (fun t => F R t)]
  simp_rw [htheta]

end VPFPChaos.Tracking.A1
