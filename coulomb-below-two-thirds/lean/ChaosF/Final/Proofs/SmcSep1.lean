module

public import ChaosF.Final.Proofs.SmcDefs
public import ChaosF.Section3.Proofs.VisitOne

/-! # Part F, `smc_sep_compl`, step (1): the speed tail at time `0`.

`productLaw f 0 N {some speed exceeds R} <= N * C * exp(-c R)`, from the exponential decay of the datum. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The one-particle mass of `{R < |v|}` for a density bounded by `Cf exp(-c|x|) exp(-c|v|)`. -/
lemma smc_vel_tail (Cf c Mx My R : ℝ) (hCf : 0 ≤ Cf) (hMx0 : 0 ≤ Mx) (hMy0 : 0 ≤ My) (hR : 0 ≤ R) (hc : 0 < c)
    (g : Phase → ℝ)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ Cf * (Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖)))
    (hMx : ∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-c * ‖x‖)) ≤ ENNReal.ofReal Mx)
    (hMy : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c / 2) * ‖v‖)) ≤ ENNReal.ofReal My) :
    CoulombCutoff.initialMeasure g {z | R < ‖z.2‖} ≤
      ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R) * (Mx * My)) := by
  have ham : Measurable (fun x : Pos => ENNReal.ofReal (Real.exp (-c * ‖x‖))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  have hbm : Measurable (fun v : Pos => ENNReal.ofReal (Real.exp (-(c / 2) * ‖v‖))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  have hSm : MeasurableSet {z : Phase | R < ‖z.2‖} :=
    measurableSet_lt measurable_const (measurable_snd.norm)
  have hCe : 0 ≤ Cf * Real.exp (-(c / 2) * R) := mul_nonneg hCf (Real.exp_pos _).le
  have hpt : ∀ z ∈ {z : Phase | R < ‖z.2‖}, ENNReal.ofReal (g z) ≤
      ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R)) *
        (ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) * ENNReal.ofReal (Real.exp (-(c / 2) * ‖z.2‖))) := by
    intro z hz
    have hzR : R ≤ ‖z.2‖ := le_of_lt hz
    have e1 : Real.exp (-c * ‖z.2‖) ≤ Real.exp (-(c / 2) * R) * Real.exp (-(c / 2) * ‖z.2‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hm : c / 2 * R ≤ c / 2 * ‖z.2‖ := mul_le_mul_of_nonneg_left hzR (by linarith)
      linarith
    have hx : 0 ≤ Real.exp (-c * ‖z.1‖) := (Real.exp_pos _).le
    have h2 : Cf * (Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖)) ≤
        Cf * Real.exp (-(c / 2) * R) * (Real.exp (-c * ‖z.1‖) * Real.exp (-(c / 2) * ‖z.2‖)) := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hx) hCf
      linarith [h3]
    calc ENNReal.ofReal (g z)
        ≤ ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R) * (Real.exp (-c * ‖z.1‖) * Real.exp (-(c / 2) * ‖z.2‖))) :=
          ENNReal.ofReal_le_ofReal ((hg z).2.trans h2)
      _ = ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R)) *
            (ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) * ENNReal.ofReal (Real.exp (-(c / 2) * ‖z.2‖))) := by
          rw [ENNReal.ofReal_mul hCe, ENNReal.ofReal_mul hx]
  have hsplit : ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R) * (Mx * My)) =
      ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R)) * (ENNReal.ofReal Mx * ENNReal.ofReal My) := by
    rw [ENNReal.ofReal_mul hCe, ENNReal.ofReal_mul hMx0]
  unfold CoulombCutoff.initialMeasure
  rw [withDensity_apply' _ _]
  calc ∫⁻ z in {z : Phase | R < ‖z.2‖}, ENNReal.ofReal (g z)
      ≤ ∫⁻ z in {z : Phase | R < ‖z.2‖}, ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R)) *
          (ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) * ENNReal.ofReal (Real.exp (-(c / 2) * ‖z.2‖))) :=
        setLIntegral_mono' hSm (fun z hz => hpt z hz)
    _ ≤ ∫⁻ z, ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R)) *
          (ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) * ENNReal.ofReal (Real.exp (-(c / 2) * ‖z.2‖))) :=
        lintegral_mono' Measure.restrict_le_self (le_refl _)
    _ = ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R)) *
          ((∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-c * ‖x‖))) *
            (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c / 2) * ‖v‖)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod]
        congr 1
        exact lintegral_prod_mul ham.aemeasurable hbm.aemeasurable
    _ ≤ ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R)) * (ENNReal.ofReal Mx * ENNReal.ofReal My) :=
        mul_le_mul_of_nonneg_left (mul_le_mul' hMx hMy) zero_le
    _ = ENNReal.ofReal (Cf * Real.exp (-(c / 2) * R) * (Mx * My)) := hsplit.symm

/-- The one-particle law of a datum is a probability measure. -/
theorem smc_init_prob {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f t)) := by
  constructor
  unfold CoulombCutoff.initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.probability t ht).1
      (ae_of_all _ fun z => (hf.positive t ht z).le), (hf.probability t ht).2, ENNReal.ofReal_one]

/-- The mass of a cylinder `{Z | Z i ∈ S}` under a product of probability measures. -/
theorem smc_pi_eval {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (i : Fin N) (S : Set Phase) :
    Measure.pi (fun _ : Fin N => μ) ((fun Z : Config N => Z i) ⁻¹' S) = μ S := by
  have h1 : (fun Z : Config N => Z i) ⁻¹' S =
      Set.pi univ (Function.update (fun _ : Fin N => (univ : Set Phase)) i S) := by
    rw [Set.univ_pi_update_univ]
  rw [h1, Measure.pi_pi, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- L1 (speed tail at time `0`): the probability that some particle has speed above `R` is at most `N C e^{-cR}`. -/
theorem smc_speed_tail (T pad C₀ c₀ : ℝ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ (N : ℕ) (R : ℝ), 0 ≤ R →
      productLaw f 0 N {Z | ∃ i, R < ‖(Z i).2‖} ≤ ENNReal.ofReal (N * (C * Real.exp (-c * R))) := by
  obtain ⟨Mx, hMx0, hMx⟩ := ChaosF.Proofs.vp_vel_lint c₀ hc₀
  obtain ⟨My, hMy0, hMy⟩ := ChaosF.Proofs.vp_vel_lint (c₀ / 2) (by linarith)
  have hMM : 0 ≤ Mx * My + 1 := by nlinarith [mul_nonneg hMx0 hMy0]
  have hMpos : 0 < Mx * My + 1 := by have := mul_nonneg hMx0 hMy0; linarith
  refine ⟨C₀ * (Mx * My + 1), c₀ / 2, mul_pos hC₀ hMpos, by linarith, fun f hf N R hR => ?_⟩
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hdec : ∀ z : Phase, 0 ≤ f 0 z ∧ f 0 z ≤ C₀ * (Real.exp (-c₀ * ‖z.1‖) * Real.exp (-c₀ * ‖z.2‖)) := by
    intro z
    have hb := hf.density_derivatives 0 h0 z 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive 0 h0 z).le] at hb
    refine ⟨(hf.positive 0 h0 z).le, hb.trans (le_of_eq ?_)⟩
    rw [← Real.exp_add]
    congr 2
    ring
  have : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f 0)) := smc_init_prob hf h0
  have hset : {Z : Config N | ∃ i, R < ‖(Z i).2‖} = ⋃ i : Fin N, (fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖} := by
    ext Z
    simp
  have hterm : ∀ i : Fin N, Measure.pi (fun _ : Fin N => CoulombCutoff.initialMeasure (f 0))
      ((fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖}) ≤
      ENNReal.ofReal (C₀ * (Mx * My + 1) * Real.exp (-(c₀ / 2) * R)) := by
    intro i
    rw [smc_pi_eval]
    refine (smc_vel_tail C₀ c₀ Mx My R hC₀.le hMx0 hMy0 hR hc₀ (f 0) hdec hMx hMy).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have he : 0 ≤ Real.exp (-(c₀ / 2) * R) := (Real.exp_pos _).le
    have : C₀ * Real.exp (-(c₀ / 2) * R) * (Mx * My) ≤ C₀ * (Mx * My + 1) * Real.exp (-(c₀ / 2) * R) := by
      have hC : 0 ≤ C₀ * Real.exp (-(c₀ / 2) * R) := mul_nonneg hC₀.le he
      nlinarith
    linarith
  unfold productLaw CoulombCutoff.productLaw
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

end ChaosF
