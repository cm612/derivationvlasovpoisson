module

public import RieszChaos.ProofsB.VarConc.VarConcK1

/-! # K2: Chebyshev bound for the empirical mean under the product law -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

/-- A bounded continuous test function is in `L²` of any probability measure. -/
lemma conc_phi_memLp {μ : Measure Phase} [IsProbabilityMeasure μ] (φ : Phase →ᵇ ℝ) :
    MemLp (fun z : Phase => φ z) 2 μ :=
  MemLp.of_bound (φ.continuous.measurable.aestronglyMeasurable) ‖φ‖
    (Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm z)

/-- The mean of the empirical mean of `φ` under the product measure is `∫ φ dμ`. -/
lemma conc_mean_integral {N : ℕ} (hN : 0 < N) {μ : Measure Phase} [IsProbabilityMeasure μ]
    (φ : Phase →ᵇ ℝ) :
    ∫ Z, concMean φ Z ∂(Measure.pi (fun _ : Fin N => μ)) = ∫ z, φ z ∂μ := by
  have hint : ∀ i : Fin N, ∫ Z : Config N, φ (Z i) ∂(Measure.pi (fun _ : Fin N => μ))
      = ∫ z, φ z ∂μ := by
    intro i
    have hm : Measurable (fun Z : Config N => Z i) := measurable_pi_apply i
    have h := (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
    calc ∫ Z : Config N, φ (Z i) ∂(Measure.pi (fun _ : Fin N => μ))
        = ∫ y, φ y ∂(Measure.map (fun Z : Config N => Z i) (Measure.pi (fun _ : Fin N => μ))) :=
          (integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable).symm
      _ = ∫ z, φ z ∂μ := by rw [h]
  have hint_int : ∀ i : Fin N, Integrable (fun Z : Config N => φ (Z i))
      (Measure.pi (fun _ : Fin N => μ)) := fun i =>
    (MemLp.of_bound (φ.continuous.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
      ‖φ‖ (Filter.Eventually.of_forall fun Z : Config N => φ.norm_coe_le_norm (Z i))).integrable one_le_two
  unfold concMean
  rw [integral_const_mul, integral_finsetSum (f := fun (i : Fin N) (Z : Config N) => φ (Z i))
    Finset.univ (fun i _ => hint_int i)]
  simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp

/-- The variance of the empirical mean of `φ` under the product measure is at most `1/N`
when `‖φ‖ ≤ 1`. -/
lemma conc_mean_variance {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (φ : Phase →ᵇ ℝ) (hφ : ‖φ‖ ≤ 1) :
    variance (fun Z => concMean φ Z) (Measure.pi (fun _ : Fin N => μ)) ≤ 1 / (N : ℝ) := by
  have hfun : (fun Z : Config N => concMean φ Z)
      = ∑ i : Fin N, fun ω : Config N => (fun z : Phase => (N : ℝ)⁻¹ * φ z) (ω i) := by
    funext Z
    simp [concMean, Finset.sum_apply, Finset.mul_sum]
  have hmem : MemLp (fun z : Phase => (N : ℝ)⁻¹ * φ z) 2 μ :=
    (conc_phi_memLp φ).const_mul _
  have hv := variance_sum_pi (ι := Fin N) (Ω := fun _ => Phase) (μ := fun _ => μ)
    (X := fun _ z => (N : ℝ)⁻¹ * φ z) (fun _ => hmem)
  rw [hfun, hv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [variance_const_mul]
  have hsq : ∀ z, (φ z) ^ 2 ≤ 1 := fun z => by
    have h1 : ‖φ z‖ ≤ 1 := (φ.norm_coe_le_norm z).trans hφ
    rw [Real.norm_eq_abs] at h1
    nlinarith [abs_nonneg (φ z), sq_abs (φ z)]
  have hV : variance (fun z => φ z) μ ≤ 1 := by
    have hi : Integrable (fun z : Phase => φ z ^ 2) μ := (conc_phi_memLp φ).integrable_sq
    have h2 : ∫ z, φ z ^ 2 ∂μ ≤ 1 := by
      calc ∫ z, φ z ^ 2 ∂μ ≤ ∫ _z, (1 : ℝ) ∂μ :=
            integral_mono hi (integrable_const 1) (fun z => hsq z)
        _ = 1 := by simp
    exact (variance_le_expectation_sq (conc_phi_memLp φ).aestronglyMeasurable).trans h2
  rcases eq_or_ne (N : ℝ) 0 with hN | hN
  · simp [hN]
  · have hNpos : (0 : ℝ) < N := by
      rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).lt_or_eq with h | h
      · exact h
      · exact absurd h.symm hN
    have : (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * variance (fun z => φ z) μ) ≤ 1 / N := by
      rw [show (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * variance (fun z => φ z) μ)
          = (N : ℝ)⁻¹ * variance (fun z => φ z) μ by field_simp]
      calc (N : ℝ)⁻¹ * variance (fun z => φ z) μ ≤ (N : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hV (inv_nonneg.2 hNpos.le)
        _ = 1 / N := by simp [one_div]
    exact this

/-- Chebyshev bound for the empirical mean under the product law `productLaw f t N`,
centred at `∫ φ f_t`. -/
lemma conc_cheb {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {N : ℕ} (hN : 0 < N) (φ : Phase →ᵇ ℝ) (hφ : ‖φ‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    1 - 1 / ((N : ℝ) * r ^ 2)
      ≤ (productLaw f t N).real {Z | |concMean φ Z - ∫ z, φ z ∂vlasovMeasure f t| ≤ r} := by
  haveI := conc_one_isProb hf ht
  have hprod : productLaw f t N = Measure.pi (fun _ : Fin N => oneParticleMeasure (f t)) := rfl
  have hm : ∫ z, φ z ∂vlasovMeasure f t = ∫ z, φ z ∂(oneParticleMeasure (f t)) := rfl
  rw [hprod, hm]
  have hmean := conc_mean_integral (N := N) hN (μ := oneParticleMeasure (f t)) φ
  have hvar := conc_mean_variance (N := N) (μ := oneParticleMeasure (f t)) φ hφ
  have hmeas : Measurable (fun Z : Config N => concMean φ Z) := conc_mean_measurable φ
  have hX : MemLp (fun Z : Config N => concMean φ Z) 2
      (Measure.pi (fun _ : Fin N => oneParticleMeasure (f t))) :=
    MemLp.of_bound hmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun Z => by
        simpa [Real.norm_eq_abs] using conc_mean_abs_le φ hφ Z)
  have hset : {Z : Config N | |concMean φ Z - ∫ z, φ z ∂(oneParticleMeasure (f t))| ≤ r}
      = {Z : Config N | r < |concMean φ Z - ∫ z, φ z ∂(oneParticleMeasure (f t))|}ᶜ := by
    ext Z; simp
  have hcheb := meas_ge_le_variance_div_sq hX hr
  rw [hmean] at hcheb
  have hle : (Measure.pi (fun _ : Fin N => oneParticleMeasure (f t))).real
      {Z : Config N | r < |concMean φ Z - ∫ z, φ z ∂(oneParticleMeasure (f t))|}
      ≤ 1 / ((N : ℝ) * r ^ 2) := by
    have hNr : (0 : ℝ) < (N : ℝ) * r ^ 2 := by positivity
    have h1 : Measure.pi (fun _ : Fin N => oneParticleMeasure (f t))
        {Z : Config N | r < |concMean φ Z - ∫ z, φ z ∂(oneParticleMeasure (f t))|}
        ≤ ENNReal.ofReal (1 / ((N : ℝ) * r ^ 2)) := by
      refine le_trans (measure_mono ?_) (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro Z hZ
        simp only [Set.mem_setOf_eq] at hZ ⊢
        exact le_of_lt hZ
      · calc variance (fun Z : Config N => concMean φ Z)
              (Measure.pi (fun _ : Fin N => oneParticleMeasure (f t))) / r ^ 2
            ≤ (1 / (N : ℝ)) / r ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg r)
          _ = 1 / ((N : ℝ) * r ^ 2) := by field_simp
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  rw [hset, probReal_compl_eq_one_sub (measurableSet_lt measurable_const
    (((conc_mean_measurable φ).sub_const _).abs))]
  linarith

end RieszChaos.ProofsB
