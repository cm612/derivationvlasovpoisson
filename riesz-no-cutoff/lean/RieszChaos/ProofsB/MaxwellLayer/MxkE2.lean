module

public import RieszChaos.ProofsB.MaxwellLayer.MxkE1
public import RieszChaos.ProofsB.MaxwellLayer.MxkB3
public import RieszChaos.ProofsB.MaxwellLayer.MxkV0

/-! # Tail scaling and velocity-weighted kernel bounds under the Vlasov measure -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The velocity weight `(1 + |v|)^2` as an extended nonnegative real. -/
noncomputable def mxkWv (z : Phase) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖z.2‖) ^ (2 * (1 : ℕ)))

/-- The position integral `∫ Φ` of the majorant weight. -/
noncomputable def mxkI : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (mxkPhi y)

lemma mxkI_lt_top : mxkI < ⊤ := mxk_phi_lintegral_lt_top'

lemma mxk_tail_scale {τ : ℝ} (hτ : 0 < τ) (w : Pos) :
    mxkKL τ (τ • w) = τ ^ (-(4 : ℝ)) * mxkKL 1 w := by
  unfold mxkKL
  by_cases hw : (1 : ℝ) ≤ ‖w‖
  · have hmem1 : τ ≤ ‖τ • w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hτ.le]
      nlinarith
    rw [Set.indicator_of_mem (show τ • w ∈ {u : Pos | τ ≤ ‖u‖} from hmem1),
      Set.indicator_of_mem (show w ∈ {u : Pos | (1 : ℝ) ≤ ‖u‖} from hw)]
    rw [norm_smul, Real.norm_of_nonneg hτ.le, Real.mul_rpow hτ.le (norm_nonneg _)]
  · have hnm1 : ¬ τ ≤ ‖τ • w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hτ.le]
      intro hc
      have h1 : ‖w‖ < 1 := not_le.mp hw
      nlinarith
    rw [Set.indicator_of_notMem (show τ • w ∉ {u : Pos | τ ≤ ‖u‖} from hnm1),
      Set.indicator_of_notMem (show w ∉ {u : Pos | (1 : ℝ) ≤ ‖u‖} from hw), mul_zero]

lemma mxk_tail_integral {τ : ℝ} (hτ : 0 < τ) :
    ∫ u, mxkKL τ u = τ⁻¹ * ∫ u, mxkKL 1 u := by
  have h1 : ∫ w, mxkKL τ (τ • w) = τ ^ (-(4 : ℝ)) * ∫ w, mxkKL 1 w := by
    simp_rw [mxk_tail_scale hτ]
    rw [integral_const_mul]
  have h2 := Measure.integral_comp_smul (μ := (volume : Measure Pos)) (mxkKL τ) τ
  rw [RieszChaos.Geometry.finrank_pos_eq_three, smul_eq_mul] at h2
  rw [abs_of_pos (by positivity)] at h2
  have h4 : τ ^ (-(4 : ℝ)) = (τ ^ 4)⁻¹ := by
    rw [Real.rpow_neg hτ.le]; norm_num
  rw [h4] at h1
  rw [h1] at h2
  have hτ3 : (τ ^ 3)⁻¹ ≠ 0 := by positivity
  field_simp at h2 ⊢
  nlinarith [h2]

lemma mxk_tail_integrable {τ : ℝ} (hτ : 0 < τ) : Integrable (mxkKL τ) := by
  refine (integrable_comp_smul_iff (volume : Measure Pos) (mxkKL τ) hτ.ne').mp ?_
  simp_rw [mxk_tail_scale hτ]
  exact mxk_KL_one_integrable.const_mul _

lemma mxk_tail_lintegral {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ u, ENNReal.ofReal (mxkKL τ u) = ENNReal.ofReal (τ⁻¹ * ∫ u, mxkKL 1 u) := by
  have hnn : 0 ≤ᵐ[volume] fun u => mxkKL τ u :=
    ae_of_all _ fun u => Set.indicator_nonneg (fun u _ => by positivity) u
  rw [← ofReal_integral_eq_lintegral_ofReal (mxk_tail_integrable hτ) hnn, mxk_tail_integral hτ]

/-- Generic velocity bound: integrating the weighted kernel against the Vlasov measure. -/
lemma mxk_vel_G1 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {κ : Pos → ℝ≥0∞} (hκ : Measurable κ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫⁻ w : Phase, mxkWv w * κ (x - w.1) ∂(vlasovMeasure f t)
      ≤ ENNReal.ofReal A * ((∫⁻ y, κ y) * mxkI) := by
  have hm := mxk_meas_of_cont h ht
  have hWm : Measurable (fun w : Phase => mxkWv w) :=
    (((measurable_const.add (measurable_snd.norm)).pow_const _)).ennreal_ofReal
  have hH : Measurable (fun w : Phase => mxkWv w * κ (x - w.1)) :=
    hWm.mul (hκ.comp (measurable_const.sub measurable_fst))
  rw [mxk_vlasov_lintegral hm _ hH]
  have hpw : ∀ w : Phase, ENNReal.ofReal (f t w) * (mxkWv w * κ (x - w.1))
      ≤ ENNReal.ofReal A * ((ENNReal.ofReal (mxkPhi w.1) * κ (x - w.1)) * ENNReal.ofReal (mxkPhi w.2)) := by
    intro w
    have hfw := hpt t ht w
    calc ENNReal.ofReal (f t w) * (mxkWv w * κ (x - w.1))
        = ENNReal.ofReal (f t w * (1 + ‖w.2‖) ^ (2 * (1 : ℕ))) * κ (x - w.1) := by
          rw [mxkWv, ← mul_assoc, ← ENNReal.ofReal_mul (h.positive t ht w).le]
      _ ≤ ENNReal.ofReal (A * (mxkPhi w.1 * mxkPhi w.2)) * κ (x - w.1) := by
          gcongr
      _ = ENNReal.ofReal A * ((ENNReal.ofReal (mxkPhi w.1) * κ (x - w.1)) * ENNReal.ofReal (mxkPhi w.2)) := by
          rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (mxkPhi_nonneg w.1)]
          ring
  have hinner : ∫⁻ x' : Pos, ENNReal.ofReal (mxkPhi x') * κ (x - x') ≤ ∫⁻ y, κ y := by
    rw [← lintegral_sub_left_eq_self κ x]
    apply lintegral_mono
    intro x'
    calc ENNReal.ofReal (mxkPhi x') * κ (x - x') ≤ 1 * κ (x - x') := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (mxkPhi_le_one x')
      _ = κ (x - x') := one_mul _
  calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) * (mxkWv w * κ (x - w.1))
      ≤ ∫⁻ w : Phase, ENNReal.ofReal A * ((ENNReal.ofReal (mxkPhi w.1) * κ (x - w.1)) *
          ENNReal.ofReal (mxkPhi w.2)) := lintegral_mono hpw
    _ = ENNReal.ofReal A * ((∫⁻ x' : Pos, ENNReal.ofReal (mxkPhi x') * κ (x - x')) * mxkI) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod]
        congr 1
        exact lintegral_prod_mul
          (f := fun x' : Pos => ENNReal.ofReal (mxkPhi x') * κ (x - x'))
          (g := fun y : Pos => ENNReal.ofReal (mxkPhi y))
          (((ENNReal.measurable_ofReal.comp mxkPhi_measurable).mul
            (hκ.comp (measurable_const.sub measurable_id))).aemeasurable)
          ((ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable)
    _ ≤ ENNReal.ofReal A * ((∫⁻ y, κ y) * mxkI) := by
        gcongr

end RieszChaos.ProofsB.Mxw
