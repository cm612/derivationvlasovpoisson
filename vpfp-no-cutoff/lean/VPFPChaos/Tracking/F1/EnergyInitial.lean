module

public import VPFPChaos.Tracking.F1.EnergyGauss
public import VPFPChaos.Tracking.F1.EnergyPotential
public import VPFPChaos.Tracking.F1.InitRestrict

/-!
# Block F1: initial kinetic and total energy bounds

This file bounds the initial kinetic energy and combines it with the initial potential bound
to obtain a uniform bound on the expectation of the F1 truncated energy at time zero.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The initial kinetic energy expectation under `sampleLaw`'s initial product law is
bounded uniformly in `n ≤ N`. -/
lemma trkF1_initial_kinetic_energy_le {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (n : ℕ), (n : ℝ) ≤ (N : ℝ) →
        (∫⁻ z : Config n, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2)
          ∂(Measure.pi fun _ : Fin n => initialMeasure fIn)) ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨Cμ, hCμpos, hμbound⟩ := trkF1_initial_velocity_second_le hD hm hκ
  haveI : IsProbabilityMeasure (initialMeasure fIn) := trkF1_initialMeasure_isProb hD.mass
  let μ : Measure Phase := initialMeasure fIn
  let Kμ : ℝ≥0∞ := ∫⁻ x : Phase, ENNReal.ofReal (‖x.2‖ ^ 2) ∂μ
  have hKμ : Kμ ≤ ENNReal.ofReal Cμ := hμbound
  refine ⟨Cμ, hCμpos, fun N hN n hn => ?_⟩
  have hNpos : 0 < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNinv_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  let Pn : Measure (Config n) := Measure.pi fun _ : Fin n => μ
  have hterm_meas : ∀ i : Fin n, Measurable
      (fun z : Config n => ENNReal.ofReal ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2)) := by
    intro i
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact measurable_const
    · exact ((measurable_pi_apply i).snd.norm).pow_const 2
  have hsumfun : (fun z : Config n =>
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2))
      = fun z : Config n => ∑ i : Fin n,
          ENNReal.ofReal ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) := by
    funext z
    rw [Finset.mul_sum]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg hNinv_nn (sq_nonneg _)
  have hcoord : ∀ i : Fin n,
      (∫⁻ z : Config n, ENNReal.ofReal ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) ∂Pn)
        = ENNReal.ofReal (N : ℝ)⁻¹ * Kμ := by
    intro i
    have hf_meas : Measurable (fun x : Phase =>
        ENNReal.ofReal ((N : ℝ)⁻¹ * ‖x.2‖ ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · exact measurable_const
      · exact (measurable_snd.norm).pow_const 2
    calc (∫⁻ z : Config n, ENNReal.ofReal ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) ∂Pn)
        = ∫⁻ x : Phase, ENNReal.ofReal ((N : ℝ)⁻¹ * ‖x.2‖ ^ 2) ∂μ := by
          exact (measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp hf_meas
      _ = ∫⁻ x : Phase, ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (‖x.2‖ ^ 2) ∂μ := by
          refine lintegral_congr fun x => ?_
          exact ENNReal.ofReal_mul hNinv_nn
      _ = ENNReal.ofReal (N : ℝ)⁻¹ * Kμ := by
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hcoef : (n : ℝ≥0∞) * ENNReal.ofReal (N : ℝ)⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_inv_le_iff₀ hNpos]
    simpa using hn
  calc (∫⁻ z : Config n, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2) ∂Pn)
      = ∫⁻ z : Config n, ∑ i : Fin n,
          ENNReal.ofReal ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) ∂Pn := by rw [hsumfun]
    _ = ∑ i : Fin n, ∫⁻ z : Config n,
          ENNReal.ofReal ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) ∂Pn := by
        exact lintegral_finsetSum Finset.univ (fun i _ => hterm_meas i)
    _ = ∑ _i : Fin n, ENNReal.ofReal (N : ℝ)⁻¹ * Kμ := by
        refine Finset.sum_congr rfl fun i _ => hcoord i
    _ = (n : ℝ≥0∞) * ENNReal.ofReal (N : ℝ)⁻¹ * Kμ := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul, mul_assoc]
    _ ≤ Kμ := by
        calc (n : ℝ≥0∞) * ENNReal.ofReal (N : ℝ)⁻¹ * Kμ
            = ((n : ℝ≥0∞) * ENNReal.ofReal (N : ℝ)⁻¹) * Kμ := by ring
          _ ≤ 1 * Kμ := mul_le_mul_of_nonneg_right hcoef zero_le
          _ = Kμ := one_mul Kμ
    _ ≤ ENNReal.ofReal Cμ := hKμ

/-- **Block F1 initial energy bound.** The expectation of the F1 truncated energy at time
zero under the product initial configuration law is bounded uniformly in `n ≤ N`, `N ≥ 2`. -/
lemma trkF1_initial_energy_le {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (n : ℕ), (n : ℝ) ≤ (N : ℝ) →
        (∫⁻ z : Config n, trkF1_energy N (fun _ : ℝ => z) 0
          ∂(Measure.pi fun _ : Fin n => initialMeasure fIn)) ≤ ENNReal.ofReal C := by
  classical
  haveI : IsProbabilityMeasure (initialMeasure fIn) := trkF1_initialMeasure_isProb hD.mass
  haveI : IsProbabilityMeasure (marginalX (initialMeasure fIn)) := trkF1_marginal_isProb
  obtain ⟨Ck, hCkpos, hkin⟩ := trkF1_initial_kinetic_energy_le hD hm hκ
  obtain ⟨Cρ, hCρ, hρunif⟩ := trkF1_rho_uniform_bound C0 hκ m
  have hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := fun x => hρunif hD x
  set Cpair : ℝ := trkF1_cutK1 Cρ m
    + Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2) with hCpairdef
  have hCpairnonneg : 0 ≤ Cpair := by
    rw [hCpairdef]
    have hK1 := trkF1_cutK1_nonneg hCρ hm
    have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
    have hCV : 0 ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) := mul_nonneg hCρ hV
    have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
    exact add_nonneg hK1 (mul_nonneg hCV h32)
  refine ⟨Ck + 2 * Cpair + 1, by positivity, fun N hN n hn => ?_⟩
  let Pn : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  have hpot := trkF1_initial_potential_le (fIn := fIn) hD.measurable hCρ hm hρ N n hN hn
  have hkinN := hkin N hN n hn
  have hkin_meas : Measurable (fun z : Config n =>
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((measurable_pi_apply i).snd.norm).pow_const 2
  have hterm_meas : ∀ i j : Fin n,
      Measurable (fun z : Config n => trkF1_invLen ((z i).1 - (z j).1)) := by
    intro i j
    exact trkF1_invLen_measurable.comp
      (((measurable_pi_apply i).fst).sub ((measurable_pi_apply j).fst))
  have hpot_meas : Measurable (fun z : Config n =>
      2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkF1_invLen ((z i).1 - (z j).1)) := by
    refine measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    exact hterm_meas i j
  have hsplit : (∫⁻ z : Config n, trkF1_energy N (fun _ : ℝ => z) 0 ∂Pn)
      = (∫⁻ z : Config n, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2) ∂Pn)
        + ∫⁻ z : Config n,
            2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                trkF1_invLen ((z i).1 - (z j).1) ∂Pn := by
    have hfun : (fun z : Config n => trkF1_energy N (fun _ : ℝ => z) 0)
        = fun z : Config n =>
            ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2)
            + 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
                ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                  trkF1_invLen ((z i).1 - (z j).1) := by
      funext z
      rfl
    rw [hfun]
    exact lintegral_add_left hkin_meas _
  calc (∫⁻ z : Config n, trkF1_energy N (fun _ : ℝ => z) 0 ∂Pn)
      = (∫⁻ z : Config n, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2) ∂Pn)
        + ∫⁻ z : Config n,
            2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                trkF1_invLen ((z i).1 - (z j).1) ∂Pn := hsplit
    _ ≤ ENNReal.ofReal Ck + ENNReal.ofReal (2 * Cpair) := add_le_add hkinN hpot
    _ = ENNReal.ofReal (Ck + 2 * Cpair) := by
        rw [← ENNReal.ofReal_add hCkpos.le (by positivity)]
    _ ≤ ENNReal.ofReal (Ck + 2 * Cpair + 1) :=
        ENNReal.ofReal_le_ofReal (by linarith)

end VPFPChaos.Tracking.F1
