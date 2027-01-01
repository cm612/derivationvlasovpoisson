module

public import VPFPChaos.Tracking.A3.OscillationPolar
public import VPFPChaos.Tracking.A3.Polar
public import VPFPChaos.Tracking.A3.MaximalLp
public import VPFPChaos.Tracking.A3.RieszMax
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Group.Measure

/-!
# A3 support: ball Poincaré estimate

For a `C¹` function, the oscillation integral over a ball is controlled by the `L¹`
Riesz potential of the gradient over the same ball.  This is the whole proof
`trkA3_ball_poincare`, split at whole-proof boundaries from `Oscillation.lean`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- Ball Poincaré estimate: for a `C¹` function, the oscillation integral over a ball is
controlled by the `L¹` Riesz potential of the gradient over the same ball. -/
theorem trkA3_ball_poincare {f : Pos → ℝ} (hf : ContDiff ℝ 1 f)
    (x0 a : Pos) {R : ℝ} (hR : 0 < R) (ha : a ∈ closedBall x0 R) :
    (∫⁻ y in closedBall x0 R, ENNReal.ofReal |f a - f y|)
      ≤ ENNReal.ofReal ((2 * R) ^ 3 / 3) *
        ∫⁻ z in closedBall x0 R,
          ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2) := by
  classical
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  let B : Set Pos := closedBall x0 R
  have hBmeas : MeasurableSet B := measurableSet_closedBall
  let Fib : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal |f a - f y|
  let Hib : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ f z‖
  have hFib_meas : Measurable Fib := by
    have hcont : Continuous (fun y : Pos => |f a - f y|) :=
      (continuous_const.sub hf.continuous).abs
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hHib_meas : Measurable Hib :=
    ENNReal.measurable_ofReal.comp hcont_fderiv.norm.measurable
  let Ccoef : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ 3 / 3)
  -- polar form of the left-hand side
  have hFpolar : (∫⁻ y in B, Fib y) =
      ∫⁻ ω : sphere (0 : Pos) 1,
        ∫⁻ r in Ioi (0 : ℝ),
          B.indicator Fib (a + r • (ω : Pos)) * ENNReal.ofReal (r ^ 2)
          ∂(volume : Measure ℝ) ∂((volume : Measure Pos).toSphere) := by
    rw [← lintegral_indicator hBmeas Fib]
    have hmeas_ind : Measurable (B.indicator Fib) := hFib_meas.indicator hBmeas
    exact trkA3_polar_lintegral_center a hmeas_ind
  -- polar form of the right-hand side
  have hGpolar : (∫⁻ z in B, ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2)) =
      ∫⁻ ω : sphere (0 : Pos) 1,
        ∫⁻ s in Ioi (0 : ℝ),
          B.indicator Hib (a + s • (ω : Pos))
          ∂(volume : Measure ℝ) ∂((volume : Measure Pos).toSphere) := by
    rw [← lintegral_indicator hBmeas (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2))]
    exact trkA3_polar_gradient_identity hf x0 a
  rw [hFpolar, hGpolar]
  have hdir_bound : ∀ ω : sphere (0 : Pos) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        B.indicator Fib (a + r • (ω : Pos)) * ENNReal.ofReal (r ^ 2)
        ∂(volume : Measure ℝ))
      ≤ Ccoef * ∫⁻ s in Ioi (0 : ℝ),
        B.indicator Hib (a + s • (ω : Pos)) ∂(volume : Measure ℝ) := by
    intro ω
    let ωp : Pos := (ω : Pos)
    have hωnorm : ‖ωp‖ = 1 := by
      change ‖(ω : Pos)‖ = 1
      exact mem_sphere_zero_iff_norm.mp ω.property
    let Ap : Set ℝ := {r : ℝ | a + r • ωp ∈ B}
    have hApmeas : MeasurableSet Ap :=
      hBmeas.preimage (by
        exact (by fun_prop : Continuous fun r : ℝ => a + r • ωp).measurable)
    let Hω : ℝ → ℝ≥0∞ := fun s => Hib (a + s • ωp)
    have hcont_s : Continuous (fun s : ℝ => a + s • ωp) := by fun_prop
    have hHω_meas : Measurable Hω :=
      ENNReal.measurable_ofReal.comp (hcont_fderiv.norm.comp hcont_s).measurable
    let Gs : ℝ → ℝ≥0∞ := Ap.indicator Hω
    have hGs_meas : Measurable Gs := hHω_meas.indicator hApmeas
    let Ar : ℝ → ℝ≥0∞ := Ap.indicator (fun r : ℝ => ENNReal.ofReal (r ^ 2))
    have hAr_meas : Measurable Ar := by
      have hpow : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 2)) := by fun_prop
      exact hpow.indicator hApmeas
    let Fr : ℝ → ℝ≥0∞ := Ap.indicator (fun r : ℝ => Fib (a + r • ωp))
    -- pointwise FTC bound on a ray
    have hFr_le : ∀ r ∈ Ioi (0 : ℝ),
        Fr r ≤ (Ap.indicator (fun r : ℝ =>
          ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ))) r := by
      intro r hr
      have hr0 : 0 < r := hr
      by_cases hrA : r ∈ Ap
      · have hFr_eq : Fr r = Fib (a + r • ωp) := Set.indicator_of_mem hrA _
        have hRHS_eq : (Ap.indicator (fun r : ℝ =>
            ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ))) r =
            ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ) :=
          Set.indicator_of_mem hrA _
        rw [hFr_eq, hRHS_eq]
        have hftc := trkA3_ray_ftc hf a ωp hωnorm (le_of_lt hr0)
        have hFib_eq : Fib (a + r • ωp) =
            ENNReal.ofReal |f (a + r • ωp) - f a| := by
          simp only [Fib]
          rw [abs_sub_comm]
        rw [hFib_eq]
        refine hftc.trans ?_
        have hift : (fun s : ℝ => if s < r then ENNReal.ofReal ‖fderiv ℝ f (a + s • ωp)‖ else 0)
            = (Iio r).indicator Hω := by
          funext s
          by_cases hs : s < r
          · have hs' : s ∈ Iio r := hs
            rw [if_pos hs, Set.indicator_of_mem hs']
          · have hs' : s ∉ Iio r := hs
            rw [if_neg hs, Set.indicator_of_notMem hs']
        rw [hift]
        refine setLIntegral_mono ?_ ?_
        · exact (hGs_meas.indicator measurableSet_Iio)
        · intro s hs
          by_cases hsr : s < r
          · have hsA : s ∈ Ap := by
              have hmem := trkA3_closedBall_ray_mem ha hωnorm (le_of_lt hr0)
                (by linarith [show (0 : ℝ) < s from hs]) (le_of_lt hsr) hrA
              exact hmem
            rw [Set.indicator_of_mem (show s ∈ Iio r from hsr) Gs]
            have hGs_s : Gs s = Hω s := by
              simp only [Gs]
              exact Set.indicator_of_mem hsA Hω
            rw [hGs_s]
            exact le_of_eq (Set.indicator_of_mem (show s ∈ Iio r from hsr) Hω)
          · have hsnot : s ∉ Iio r := hsr
            rw [Set.indicator_of_notMem hsnot, Set.indicator_of_notMem hsnot]
      · have hFr0 : Fr r = 0 := Set.indicator_of_notMem hrA _
        have hRHS0 : (Ap.indicator (fun r : ℝ =>
            ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ))) r = 0 :=
          Set.indicator_of_notMem hrA _
        rw [hFr0, hRHS0]
    -- measurability of the inner integral in r
    have hInner_meas : Measurable (fun r : ℝ =>
        ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ)) := by
      let Slt : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
      have hSlt_meas : MeasurableSet Slt := measurableSet_lt measurable_snd measurable_fst
      let fpair : ℝ → ℝ → ℝ≥0∞ := fun r s =>
        Slt.indicator (fun q : ℝ × ℝ => Gs q.2) (r, s)
      have hpair' : Measurable (Function.uncurry fpair) := by
        have hcurry : Function.uncurry fpair =
            fun q : ℝ × ℝ => Slt.indicator (fun q : ℝ × ℝ => Gs q.2) q := by
          funext q
          rfl
        rw [hcurry]
        exact (hGs_meas.comp measurable_snd).indicator hSlt_meas
      have h1 : Measurable (fun r : ℝ =>
          ∫⁻ s : ℝ, fpair r s ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
        Measurable.lintegral_prod_right
          (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) hpair'
      have hfun_eq : (fun r : ℝ =>
            ∫⁻ s : ℝ, fpair r s ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) =
          fun r : ℝ => ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s
            ∂(volume : Measure ℝ) := by
        funext r
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        simp only [fpair]
        by_cases hsr : s < r
        · rw [Set.indicator_of_mem (show (r, s) ∈ Slt from hsr),
            Set.indicator_of_mem (show s ∈ Iio r from hsr)]
        · rw [Set.indicator_of_notMem (show (r, s) ∉ Slt from hsr),
            Set.indicator_of_notMem (show s ∉ Iio r from hsr)]
      rwa [hfun_eq] at h1
    -- inequality on the `r`-integral
    have hstep1 : (∫⁻ r in Ioi (0 : ℝ),
          B.indicator Fib (a + r • ωp) * ENNReal.ofReal (r ^ 2) ∂(volume : Measure ℝ))
        ≤ ∫⁻ r in Ioi (0 : ℝ),
          Ar r * (∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s
            ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) := by
      refine setLIntegral_mono ?_ ?_
      · exact hAr_meas.mul hInner_meas
      · intro r hr
        have hchange : B.indicator Fib (a + r • ωp) = Fr r := rfl
        rw [hchange]
        have h1 := hFr_le r hr
        have hmult := mul_le_mul_of_nonneg_right h1
          (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ 2))
        refine hmult.trans_eq ?_
        by_cases hrA : r ∈ Ap
        · have hAr_eq : Ar r = ENNReal.ofReal (r ^ 2) := by
            simp only [Ar]
            exact Set.indicator_of_mem hrA _
          have hind_eq : (Ap.indicator (fun r : ℝ =>
              ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ))) r =
              ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ) :=
            Set.indicator_of_mem hrA _
          rw [hAr_eq, hind_eq]
          ring
        · have hAr_eq : Ar r = 0 := by
            simp only [Ar]
            exact Set.indicator_of_notMem hrA _
          have hind_eq : (Ap.indicator (fun r : ℝ =>
              ∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s ∂(volume : Measure ℝ))) r = 0 :=
            Set.indicator_of_notMem hrA _
          rw [hAr_eq, hind_eq, zero_mul, zero_mul]
    -- Tonelli swap
    let K : ℝ → ℝ → ℝ≥0∞ := fun r s => Ar r * (Iio r).indicator Gs s
    have hK_meas : Measurable (Function.uncurry K) := by
      let Slt : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
      have hSlt_meas : MeasurableSet Slt := measurableSet_lt measurable_snd measurable_fst
      have hpair : Measurable (fun q : ℝ × ℝ =>
          Slt.indicator (fun q : ℝ × ℝ => Gs q.2) q) :=
        (hGs_meas.comp measurable_snd).indicator hSlt_meas
      have hAr_pair : Measurable (fun q : ℝ × ℝ => Ar q.1) :=
        hAr_meas.comp measurable_fst
      have hfun_eq : Function.uncurry K = fun q : ℝ × ℝ =>
          Ar q.1 * Slt.indicator (fun q : ℝ × ℝ => Gs q.2) q := by
        funext q
        obtain ⟨r, s⟩ := q
        by_cases hsr : s < r
        · simp [Function.uncurry, K, Set.indicator, Slt, hsr]
        · simp [Function.uncurry, K, Set.indicator, Slt, hsr]
      rw [hfun_eq]
      exact hAr_pair.mul hpair
    have hstep2 : (∫⁻ r in Ioi (0 : ℝ),
          Ar r * (∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s
            ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ))
        = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K r s
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
        (Ar r) ((hGs_meas.indicator measurableSet_Iio))]
    have hstep3 : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K r s
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ))
        = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), K r s
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) :=
      lintegral_lintegral_swap (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
        (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) hK_meas.aemeasurable
    -- bound the inner `r`-integral after the swap
    have hJ_bound : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ r in Ioi (0 : ℝ), Ar r * (Iio r).indicator Gs s
          ∂(volume : Measure ℝ)) ≤ Ccoef * Gs s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hbase_meas : Measurable (fun r : ℝ =>
          Ar r * (Ioi s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r) :=
        hAr_meas.mul (measurable_const.indicator measurableSet_Ioi)
      have hJ : (∫⁻ r in Ioi (0 : ℝ), Ar r * (Iio r).indicator Gs s
            ∂(volume : Measure ℝ))
          = (∫⁻ r in Ioi (0 : ℝ),
              Ar r * (Ioi s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r
              ∂(volume : Measure ℝ)) * Gs s := by
        calc (∫⁻ r in Ioi (0 : ℝ), Ar r * (Iio r).indicator Gs s
              ∂(volume : Measure ℝ))
            = ∫⁻ r in Ioi (0 : ℝ),
                (Ar r * (Ioi s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r) * Gs s
                ∂(volume : Measure ℝ) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
              by_cases hsr : s < r
              · rw [Set.indicator_of_mem (show s ∈ Iio r from hsr),
                  Set.indicator_of_mem (show r ∈ Ioi s from hsr)]
                ring
              · have hsnot : s ∉ Iio r := hsr
                have hrnot : r ∉ Ioi s := hsr
                rw [Set.indicator_of_notMem hsnot, Set.indicator_of_notMem hrnot]
                ring
          _ = (∫⁻ r in Ioi (0 : ℝ),
                Ar r * (Ioi s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r
                ∂(volume : Measure ℝ)) * Gs s := by
              rw [lintegral_mul_const (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
                (Gs s) hbase_meas]
      have hJ_bound' : (∫⁻ r in Ioi (0 : ℝ),
            Ar r * (Ioi s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r
            ∂(volume : Measure ℝ)) ≤ Ccoef := by
        -- compare with the integral of `r²` over `(0, 2R)`
        have hle_ae : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
            Ar r * (Ioi s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r ≤
              (Iio (2 * R)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ 2)) r := by
          have hnull : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) {2 * R} = 0 := by
            rw [Measure.restrict_apply (measurableSet_singleton _)]
            exact measure_mono_null (μ := (volume : Measure ℝ))
              (show {2 * R} ∩ Ioi (0 : ℝ) ⊆ {2 * R} from fun x hx => hx.1)
              (measure_singleton (2 * R))
          have hae : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), r ≠ 2 * R := by
            rw [ae_iff]
            simpa using hnull
          filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with r hrne hrpos
          by_cases hrA : r ∈ Ap
          · have hray : a + r • ωp ∈ B := hrA
            have hrb : r ≤ 2 * R :=
              trkA3_ray_radius_le ha hωnorm (le_of_lt hrpos) hray
            have hrlt : r < 2 * R := lt_of_le_of_ne hrb hrne
            rw [Set.indicator_of_mem (show r ∈ Iio (2 * R) from hrlt)]
            by_cases hsr : s < r
            · have hAr_eq : Ar r = ENNReal.ofReal (r ^ 2) := by
                simp only [Ar]
                exact Set.indicator_of_mem hrA _
              rw [Set.indicator_of_mem (show r ∈ Ioi s from hsr), hAr_eq, mul_one]
            · rw [Set.indicator_of_notMem (show r ∉ Ioi s from hsr), mul_zero]
              exact bot_le
          · have hAr_eq : Ar r = 0 := by
              simp only [Ar]
              exact Set.indicator_of_notMem hrA _
            rw [hAr_eq, zero_mul]
            exact bot_le
        have hmono := lintegral_mono_ae hle_ae
        refine hmono.trans_eq ?_
        have hind_eq : (∫⁻ r in Ioi (0 : ℝ),
              (Iio (2 * R)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ 2)) r
              ∂(volume : Measure ℝ))
            = ∫⁻ r in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (r ^ 2) := by
          calc (∫⁻ r in Ioi (0 : ℝ),
                (Iio (2 * R)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ 2)) r
                ∂(volume : Measure ℝ))
              = ∫⁻ r : ℝ,
                  (Ioo (0 : ℝ) (2 * R)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ 2)) r
                  ∂(volume : Measure ℝ) := by
                rw [← lintegral_indicator measurableSet_Ioi
                  (fun r : ℝ => (Iio (2 * R)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ 2)) r)]
                refine lintegral_congr fun r => ?_
                by_cases hr : r ∈ Ioi (0 : ℝ)
                · rw [Set.indicator_of_mem hr]
                  by_cases h2 : r ∈ Iio (2 * R)
                  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show r ∈ Ioo 0 (2*R) from ⟨hr, h2⟩)]
                  · rw [Set.indicator_of_notMem h2]
                    have : r ∉ Ioo (0 : ℝ) (2 * R) := fun h => h2 h.2
                    rw [Set.indicator_of_notMem this]
                · rw [Set.indicator_of_notMem hr]
                  have : r ∉ Ioo (0 : ℝ) (2 * R) := fun h => hr h.1
                  rw [Set.indicator_of_notMem this]
            _ = ∫⁻ r in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (r ^ 2) :=
                lintegral_indicator measurableSet_Ioo _
        rw [hind_eq, trkA3_lintegral_Ioo_sq (by positivity : (0 : ℝ) ≤ 2 * R)]
      calc (∫⁻ r in Ioi (0 : ℝ), Ar r * (Iio r).indicator Gs s
            ∂(volume : Measure ℝ))
          = (∫⁻ r in Ioi (0 : ℝ),
              Ar r * (Ioi s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r
              ∂(volume : Measure ℝ)) * Gs s := hJ
        _ ≤ Ccoef * Gs s := by
            exact mul_le_mul_of_nonneg_right hJ_bound' bot_le
    have hstep4 : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), K r s
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ))
        ≤ ∫⁻ s in Ioi (0 : ℝ), Ccoef * Gs s ∂(volume : Measure ℝ) := by
      refine setLIntegral_mono ?_ ?_
      · exact (measurable_const.mul hGs_meas)
      · intro s hs
        exact hJ_bound s hs
    have hstep5 : (∫⁻ s in Ioi (0 : ℝ), Ccoef * Gs s ∂(volume : Measure ℝ))
        = Ccoef * ∫⁻ s in Ioi (0 : ℝ), Gs s ∂(volume : Measure ℝ) := by
      rw [lintegral_const_mul _ hGs_meas]
    have hfinal : (∫⁻ r in Ioi (0 : ℝ),
          B.indicator Fib (a + r • ωp) * ENNReal.ofReal (r ^ 2) ∂(volume : Measure ℝ))
        ≤ Ccoef * ∫⁻ s in Ioi (0 : ℝ),
          B.indicator Hib (a + s • ωp) ∂(volume : Measure ℝ) := by
      have hGs_eq : (∫⁻ s in Ioi (0 : ℝ), Gs s ∂(volume : Measure ℝ)) =
          ∫⁻ s in Ioi (0 : ℝ), B.indicator Hib (a + s • ωp)
            ∂(volume : Measure ℝ) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        rfl
      calc (∫⁻ r in Ioi (0 : ℝ),
            B.indicator Fib (a + r • ωp) * ENNReal.ofReal (r ^ 2)
              ∂(volume : Measure ℝ))
          ≤ ∫⁻ r in Ioi (0 : ℝ),
              Ar r * (∫⁻ s in Ioi (0 : ℝ), (Iio r).indicator Gs s
                ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) := hstep1
        _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K r s
              ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) := hstep2
        _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), K r s
              ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) := hstep3
        _ ≤ ∫⁻ s in Ioi (0 : ℝ), Ccoef * Gs s ∂(volume : Measure ℝ) := hstep4
        _ = Ccoef * ∫⁻ s in Ioi (0 : ℝ), Gs s ∂(volume : Measure ℝ) := hstep5
        _ = Ccoef * ∫⁻ s in Ioi (0 : ℝ),
              B.indicator Hib (a + s • ωp) ∂(volume : Measure ℝ) := by rw [hGs_eq]
    simpa [ωp] using hfinal
  calc (∫⁻ ω : sphere (0 : Pos) 1,
        ∫⁻ r in Ioi (0 : ℝ),
          B.indicator Fib (a + r • (ω : Pos)) * ENNReal.ofReal (r ^ 2)
          ∂(volume : Measure ℝ) ∂((volume : Measure Pos).toSphere))
      ≤ ∫⁻ ω : sphere (0 : Pos) 1,
          Ccoef * ∫⁻ s in Ioi (0 : ℝ),
            B.indicator Hib (a + s • (ω : Pos)) ∂(volume : Measure ℝ)
          ∂((volume : Measure Pos).toSphere) := by
        refine lintegral_mono fun ω => ?_
        exact hdir_bound ω
    _ = Ccoef * ∫⁻ ω : sphere (0 : Pos) 1,
          ∫⁻ s in Ioi (0 : ℝ),
            B.indicator Hib (a + s • (ω : Pos)) ∂(volume : Measure ℝ)
          ∂((volume : Measure Pos).toSphere) := by
        let hpfun : sphere (0 : Pos) 1 → ℝ → ℝ≥0∞ := fun ω s =>
          B.indicator Hib (a + s • (ω : Pos))
        have hpair_meas : Measurable (Function.uncurry hpfun) := by
          have hfun : Function.uncurry hpfun =
              fun p : sphere (0 : Pos) 1 × ℝ =>
                B.indicator Hib (a + p.2 • (p.1 : Pos)) := by
            funext p
            rfl
          rw [hfun]
          have hcont : Continuous (fun p : sphere (0 : Pos) 1 × ℝ =>
              a + p.2 • (p.1 : Pos)) := by fun_prop
          exact (hHib_meas.indicator hBmeas).comp hcont.measurable
        have hmeas_final : Measurable (fun ω : sphere (0 : Pos) 1 =>
            ∫⁻ s in Ioi (0 : ℝ),
              B.indicator Hib (a + s • (ω : Pos)) ∂(volume : Measure ℝ)) := by
          have h1 : Measurable (fun ω : sphere (0 : Pos) 1 =>
              ∫⁻ s : ℝ, hpfun ω s ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
            Measurable.lintegral_prod_right
              (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) hpair_meas
          exact h1
        rw [lintegral_const_mul _ hmeas_final]

end VPFPChaos.Tracking.A3
