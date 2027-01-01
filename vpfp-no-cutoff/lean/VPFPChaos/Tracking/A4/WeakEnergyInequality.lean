module

public import VPFPChaos.Tracking.A4.WeakEnergyL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# A4 support: the weak backward energy inequality from the smooth energy identity

Starting from the integrated identity
`∫₀ᵗ (2ν ∫ |∇_v f|² w - ∫ f² L^* w) = M(t) - M(0)`, this file derives the real
weighted energy inequality and converts it to the `ENNReal`/`lintegral` shape of the
frozen weak backward energy inequality of block A4.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The signed potential energy slice is bounded in norm by the absolute potential. -/
lemma trkA4_energyPotential_abs_le {m lam ν : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (s : ℝ) :
    ‖trkA4_energyPotential m lam ν E f s‖ ≤
      trkA4_energyAbsPotential m lam ν E f s := by
  dsimp [trkA4_energyPotential, trkA4_energyAbsPotential]
  calc ‖∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z‖
      ≤ ∫ z : Phase, ‖f s z ^ 2 * trkA4_LstarW m lam ν E s z‖ :=
        norm_integral_le_integral_norm (μ := (volume : Measure Phase)) _
    _ = ∫ z : Phase, f s z ^ 2 * |trkA4_LstarW m lam ν E s z| := by
        apply integral_congr_ae
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]

set_option maxHeartbeats 400000 in
/-- **Real weak backward energy inequality.** For a classical smooth solution `f` of
the backward equation on `[0,t]`,
`2ν ∫₀ᵗ ∫ |∇_v f|² w ≤ M(t) + ∫₀ᵗ ∫ f² |L^* w|`. -/
theorem trkA4_weighted_energy_realInequality {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (ht : 0 ≤ t) :
    (2 * ν * ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyJ m lam f s) ≤
      (∫ z : Phase, f t z ^ 2 * trkA4_w m lam z)
        + ∫ s in Set.Ioc (0 : ℝ) t,
            trkA4_energyAbsPotential m lam ν E f s := by
  have hJ_ii : IntervalIntegrable (trkA4_energyJ m lam f) volume (0 : ℝ) t :=
    trkA4_energyJ_intervalIntegrable h hm hlam hC₀ hν0 hν1 ht
  have hPot_ii : IntervalIntegrable (trkA4_energyPotential m lam ν E f) volume (0 : ℝ) t :=
    trkA4_energyPotential_intervalIntegrable h hm hlam hC₀ hν0.le hν1 ht
  have hP_ii : IntervalIntegrable (trkA4_energyAbsPotential m lam ν E f) volume (0 : ℝ) t :=
    trkA4_energyAbsPotential_intervalIntegrable h hm hlam hC₀ hν0.le hν1 ht
  have hJ_on : IntegrableOn (trkA4_energyJ m lam f) (Set.Ioc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hJ_ii
  have hPot_on : IntegrableOn (trkA4_energyPotential m lam ν E f)
      (Set.Ioc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hPot_ii
  have hP_on : IntegrableOn (trkA4_energyAbsPotential m lam ν E f)
      (Set.Ioc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hP_ii
  have hDir_on : IntegrableOn (trkA4_energyDirichlet ν m lam f)
      (Set.Ioc (0 : ℝ) t) volume := by
    change Integrable (trkA4_energyDirichlet ν m lam f)
      (volume.restrict (Set.Ioc (0 : ℝ) t))
    have hJint : Integrable (trkA4_energyJ m lam f) (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
      hJ_on
    have h := hJint.const_mul (2 * ν)
    convert h using 1
    funext s
    dsimp [trkA4_energyDirichlet, trkA4_energyJ]
  -- split the integrated identity
  have hId := trkA4_weighted_energy_identity h hm hlam hC₀ hν0.le hν1 ht
  have hsplit : (∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyDeriv m lam ν E f s) =
      (∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyDirichlet ν m lam f s)
        - ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyPotential m lam ν E f s := by
    have hsub := integral_sub hDir_on hPot_on
    simpa [trkA4_energyDeriv] using hsub
  have hDir_eq : (∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyDirichlet ν m lam f s) =
      2 * ν * ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyJ m lam f s := by
    dsimp [trkA4_energyDirichlet, trkA4_energyJ]
    rw [integral_const_mul]
  have hId' : (2 * ν * ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyJ m lam f s)
      - ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyPotential m lam ν E f s =
      (∫ z : Phase, f t z ^ 2 * trkA4_w m lam z)
        - (∫ z : Phase, f 0 z ^ 2 * trkA4_w m lam z) := by
    rw [← hDir_eq, ← hsplit]
    exact hId
  have hQleP : (∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyPotential m lam ν E f s) ≤
      ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyAbsPotential m lam ν E f s := by
    refine integral_mono hPot_on hP_on fun s => ?_
    exact (le_abs_self _).trans (trkA4_energyPotential_abs_le s)
  have hM0_nn : 0 ≤ ∫ z : Phase, f 0 z ^ 2 * trkA4_w m lam z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (trkA4_w_nonneg m lam z)
  linarith

set_option maxHeartbeats 500000 in
/-- **Weak backward energy inequality in `lintegral` form.** -/
theorem trkA4_weighted_energy_weakInequality_of_smooth
    {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos} {f : ℝ → Phase → ℝ}
    (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (ht : 0 ≤ t) :
    ENNReal.ofReal (2 * ν) *
        (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase,
            ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal (‖trkA4_velGrad (f s) z‖ ^ 2))
      ≤ (∫⁻ z : Phase,
            ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal (f t z ^ 2))
        + ∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ z : Phase,
              ENNReal.ofReal (f s z ^ 2 * |trkA4_LstarW m lam ν E s z|) := by
  have hreal := trkA4_weighted_energy_realInequality h hm hlam hC₀ hν0 hν1 ht
  -- interval integrability inputs
  have hJ_ii : IntervalIntegrable (trkA4_energyJ m lam f) volume (0 : ℝ) t :=
    trkA4_energyJ_intervalIntegrable h hm hlam hC₀ hν0 hν1 ht
  have hP_ii : IntervalIntegrable (trkA4_energyAbsPotential m lam ν E f) volume (0 : ℝ) t :=
    trkA4_energyAbsPotential_intervalIntegrable h hm hlam hC₀ hν0.le hν1 ht
  have hJ_on : IntegrableOn (trkA4_energyJ m lam f) (Set.Ioc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hJ_ii
  have hP_on : IntegrableOn (trkA4_energyAbsPotential m lam ν E f)
      (Set.Ioc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hP_ii
  have hMt_int : Integrable (fun z : Phase => f t z ^ 2 * trkA4_w m lam z) volume :=
    trkA4_slice_sq_weight_integrable h hm hlam ⟨ht, le_rfl⟩
  -- Dirichlet double lintegral equals `ofReal` of the real integral
  have hDir_lint :
      (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ∫⁻ z : Phase,
          ENNReal.ofReal (trkA4_w m lam z) *
            ENNReal.ofReal (‖trkA4_velGrad (f s) z‖ ^ 2))
        = ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyJ m lam f s) := by
    have hinner_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) t)),
        (∫⁻ z : Phase,
          ENNReal.ofReal (trkA4_w m lam z) *
            ENNReal.ofReal (‖trkA4_velGrad (f s) z‖ ^ 2))
          = ENNReal.ofReal (trkA4_energyJ m lam f s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
      have hint := trkA4_slice_dirichlet_integrable h hm hlam hsIcc
      have hnn : 0 ≤ᵐ[volume] (fun z : Phase =>
          ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z) :=
        Filter.Eventually.of_forall fun z =>
          mul_nonneg (sq_nonneg _) (trkA4_w_nonneg m lam z)
      have hconv := (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      dsimp [trkA4_energyJ]
      rw [← hconv]
      apply lintegral_congr
      intro z
      rw [mul_comm (ENNReal.ofReal (trkA4_w m lam z))]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    calc (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase,
            ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal (‖trkA4_velGrad (f s) z‖ ^ 2))
        = ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (trkA4_energyJ m lam f s) :=
          lintegral_congr_ae hinner_ae
      _ = ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyJ m lam f s) :=
          (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc (0 : ℝ) t))
            hJ_on (Filter.Eventually.of_forall fun s =>
              integral_nonneg fun z =>
                mul_nonneg (sq_nonneg _) (trkA4_w_nonneg m lam z))).symm
  -- potential double lintegral equals `ofReal` of the absolute potential integral
  have hPot_lint :
      (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ∫⁻ z : Phase,
          ENNReal.ofReal (f s z ^ 2 * |trkA4_LstarW m lam ν E s z|))
        = ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) t,
            trkA4_energyAbsPotential m lam ν E f s) := by
    have hinner_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) t)),
        (∫⁻ z : Phase,
          ENNReal.ofReal (f s z ^ 2 * |trkA4_LstarW m lam ν E s z|))
          = ENNReal.ofReal (trkA4_energyAbsPotential m lam ν E f s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
      have hint := trkA4_slice_absPotential_integrable h hm hlam hC₀ hν0.le hν1 hsIcc
      have hnn : 0 ≤ᵐ[volume] (fun z : Phase =>
          f s z ^ 2 * |trkA4_LstarW m lam ν E s z|) :=
        Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
      exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    calc (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase,
            ENNReal.ofReal (f s z ^ 2 * |trkA4_LstarW m lam ν E s z|))
        = ∫⁻ s in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal (trkA4_energyAbsPotential m lam ν E f s) :=
          lintegral_congr_ae hinner_ae
      _ = ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) t,
            trkA4_energyAbsPotential m lam ν E f s) :=
          (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc (0 : ℝ) t))
            hP_on (Filter.Eventually.of_forall fun s =>
              integral_nonneg fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _))).symm
  -- terminal mass lintegral
  have hMt_lint :
      (∫⁻ z : Phase,
        ENNReal.ofReal (trkA4_w m lam z) * ENNReal.ofReal (f t z ^ 2))
        = ENNReal.ofReal (∫ z : Phase, f t z ^ 2 * trkA4_w m lam z) := by
    have hnn : 0 ≤ᵐ[volume] (fun z : Phase => f t z ^ 2 * trkA4_w m lam z) :=
      Filter.Eventually.of_forall fun z =>
        mul_nonneg (sq_nonneg _) (trkA4_w_nonneg m lam z)
    have hconv := (ofReal_integral_eq_lintegral_ofReal hMt_int hnn).symm
    rw [← hconv]
    apply lintegral_congr
    intro z
    rw [mul_comm (ENNReal.ofReal (trkA4_w m lam z))]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  -- apply `ofReal` to the real inequality and rewrite both sides
  have hle := ENNReal.ofReal_le_ofReal hreal
  have hleft : ENNReal.ofReal (2 * ν *
      ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyJ m lam f s) =
      ENNReal.ofReal (2 * ν) *
        (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase,
            ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal (‖trkA4_velGrad (f s) z‖ ^ 2)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ν)]
    congr 1
    exact hDir_lint.symm
  have hMt_nn : 0 ≤ ∫ z : Phase, f t z ^ 2 * trkA4_w m lam z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (trkA4_w_nonneg m lam z)
  have hPint_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) t,
      trkA4_energyAbsPotential m lam ν E f s :=
    integral_nonneg fun s => integral_nonneg fun z =>
      mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hright : ENNReal.ofReal ((∫ z : Phase, f t z ^ 2 * trkA4_w m lam z)
        + ∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyAbsPotential m lam ν E f s) =
      (∫⁻ z : Phase,
          ENNReal.ofReal (trkA4_w m lam z) * ENNReal.ofReal (f t z ^ 2))
        + ∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ z : Phase,
              ENNReal.ofReal (f s z ^ 2 * |trkA4_LstarW m lam ν E s z|) := by
    rw [ENNReal.ofReal_add hMt_nn hPint_nn]
    congr 1
    · exact hMt_lint.symm
    · exact hPot_lint.symm
  rwa [hleft, hright] at hle

end VPFPChaos.Tracking.A4
