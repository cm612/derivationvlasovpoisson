module

public import RieszChaos.Proofs.Mass
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.S3.GoodMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal BigOperators

/-- A uniform Schwartz bound controls the large-mark tail, with the
one-particle probability supplied independently of the generating field. -/
theorem cut_repeat_schwartz_mark_tail {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : UniformSchwartz T f) (k : ℕ) :
    ∃ C ≥ 0, ∀ s ∈ profileTimeInterval T, ∀ R : ℝ, 0 < R →
      (vlasovMeasure f s) {z : Phase | R ≤ japaneseBracket z} ≤
        ENNReal.ofReal (C * R ^ (-(k : ℝ))) := by
  obtain ⟨C, hC, hdec⟩ := hf.bound 0 (k + 8)
  let g := fun z : Phase => japaneseBracket z ^ (-(8 : ℝ))
  have hgi : Integrable g := pr_jb_rpow_integrable (r := 8) (by norm_num)
  have hgp : ∀ z, 0 ≤ g z := fun z => Real.rpow_nonneg
    (zero_le_one.trans (pr_jb_one_le z)) _
  refine ⟨C * ∫ z, g z, mul_nonneg hC (integral_nonneg hgp), ?_⟩
  intro s hs R hR
  let A := {z : Phase | R ≤ japaneseBracket z}
  have hameas : MeasurableSet A := by
    have hj : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    exact measurableSet_le measurable_const hj.measurable
  change oneParticleMeasure (f s) A ≤ _
  rw [oneParticleMeasure_apply hameas]
  have hk : ∀ z ∈ A, f s z ≤ (C * R ^ (-(k : ℝ))) * g z := by
    intro z hz
    have hz₀ := zero_lt_one.trans_le (pr_jb_one_le z)
    have hh := hdec s hs z
    rw [norm_iteratedFDeriv_zero, pow_add] at hh
    have hpow := pow_le_pow_left₀ hR.le (show R ≤ japaneseBracket z from hz) k
    have hs₀ := mul_nonneg (pow_nonneg hz₀.le 8) (norm_nonneg (f s z))
    have hle := (mul_le_mul_of_nonneg_right hpow hs₀).trans (by simpa only [mul_assoc] using hh)
    have hcon : f s z * (R ^ k * japaneseBracket z ^ 8) ≤ C := calc
      _ ≤ ‖f s z‖ * (R ^ k * japaneseBracket z ^ 8) :=
        mul_le_mul_of_nonneg_right (Real.le_norm_self _) (by positivity)
      _ ≤ C := by simpa only [mul_left_comm, mul_comm, mul_assoc] using hle
    dsimp [g]
    rw [Real.rpow_neg hR.le, Real.rpow_natCast,
      show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hz₀.le, Real.rpow_natCast, mul_assoc, ← mul_inv,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hcon
  have hmul : 0 ≤ C * R ^ (-(k : ℝ)) := by positivity
  let B := C * R ^ (-(k : ℝ))
  calc
    _ ≤ ∫⁻ z in A, ENNReal.ofReal (B * g z) :=
      setLIntegral_mono' hameas fun z hz => ENNReal.ofReal_le_ofReal (hk z hz)
    _ ≤ ∫⁻ z, ENNReal.ofReal (B * g z) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hgi.const_mul B)
        (ae_of_all _ fun z => mul_nonneg hmul (hgp z)), integral_const_mul]
      congr 1
      dsimp [B]
      ring

/-- The same tail for the maximum of the sampled marks. -/
theorem cut_repeat_product_mark_tail {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : UniformSchwartz T f) (k : ℕ) :
    ∃ C ≥ 0, ∀ s ∈ profileTimeInterval T, ∀ [IsProbabilityMeasure (vlasovMeasure f s)],
      ∀ N : ℕ, ∀ R : ℝ, 0 < R →
      (productLaw f s N) {Z : Config N | ∃ i : Fin N, R ≤ japaneseBracket (Z i)} ≤
        ENNReal.ofReal ((N : ℝ) * (C * R ^ (-(k : ℝ)))) := by
  obtain ⟨C, hC, ht⟩ := cut_repeat_schwartz_mark_tail hf k
  refine ⟨C, hC, ?_⟩
  intro s hs hprob N R hR
  let A := {z : Phase | R ≤ japaneseBracket z}
  have hA : MeasurableSet A := by
    have hj : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    exact measurableSet_le measurable_const hj.measurable
  have hset : {Z : Config N | ∃ i : Fin N, R ≤ japaneseBracket (Z i)} =
      ⋃ i : Fin N, (fun Z : Config N => Z i) ⁻¹' A := by
    ext Z
    simp [A]
  rw [hset]
  calc
    _ ≤ ∑ i : Fin N, (productLaw f s N) ((fun Z : Config N => Z i) ⁻¹' A) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (C * R ^ (-(k : ℝ))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Measure.map_apply (measurable_pi_apply i) hA, productLaw_eq_pi,
        (measurePreserving_eval (fun _ : Fin N => vlasovMeasure f s) i).map_eq]
      exact ht s hs R hR
    _ = (N : ENNReal) * ENNReal.ofReal (C * R ^ (-(k : ℝ))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]

/-- A positive-power cutoff of the sampled marks has a superpolynomial
probability of failure, uniformly over the start time. -/
theorem cut_repeat_mark_tail_eventually {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {η : ℝ} (hη : 0 < η) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T,
      (productLaw f s N).real
        {Z : Config N | ∃ i : Fin N, (N : ℝ) ^ η ≤ japaneseBracket (Z i)} ≤
          (N : ℝ) ^ (-D) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 + D) / η)
  have hpow : 2 + D < (k : ℝ) * η := (div_lt_iff₀ hη).1 hk
  obtain ⟨C, hC, ht⟩ := cut_repeat_product_mark_tail hf.schwartz k
  obtain ⟨K, hK⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop K] with N hN hKN
  intro s hs
  have htime : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  letI := hf.isProbabilityMeasure_vlasovMeasure hframe htime
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hCN : C ≤ (N : ℝ) := hK.le.trans (by exact_mod_cast hKN)
  have hb := ht s htime N ((N : ℝ)^η) (Real.rpow_pos_of_pos hNp η)
  have ha : (N : ℝ) * (C * ((N : ℝ)^η) ^ (-(k : ℝ))) ≤ (N : ℝ) ^ (-D) := calc
    _ ≤ (N : ℝ) * ((N : ℝ) * ((N : ℝ)^η) ^ (-(k : ℝ))) := by gcongr
    _ = (N : ℝ) ^ (2 - (k : ℝ) * η) := by
      rw [← Real.rpow_mul hNp.le, ← mul_assoc, ← pow_two, ← Real.rpow_natCast,
        ← Real.rpow_add hNp]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb.trans (ENNReal.ofReal_le_ofReal ha))).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hNp.le _))

end RieszChaos.ProofsB
