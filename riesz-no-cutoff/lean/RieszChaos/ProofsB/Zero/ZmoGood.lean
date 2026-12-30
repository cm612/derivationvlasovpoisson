module
public import RieszChaos.ProofsB.Zero.ZmoTail

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter

namespace RieszChaos.Zmo

lemma zmo_rpow_mul_one_add {N : ℝ} (hN : 0 < N) (a : ℝ) :
    N * N ^ a = N ^ (1 + a) := by
  rw [Real.rpow_add hN, Real.rpow_one]

/-- Union bound on the product law for a coordinate event `{x | ∃ i, x i ∈ S}`. -/
lemma zmo_union_product {μF : Measure Phase} [IsProbabilityMeasure μF] (N : ℕ)
    (S : Set Phase) (hS : MeasurableSet S) (c : ENNReal) (h : μF S ≤ c) :
    productMeasure μF N {x : Config N | ∃ i, x i ∈ S} ≤ (N : ENNReal) * c := by
  have hset : {x : Config N | ∃ i, x i ∈ S} = ⋃ i : Fin N, (fun x : Config N => x i) ⁻¹' S := by
    ext x; simp
  have heach : ∀ i : Fin N, productMeasure μF N ((fun x : Config N => x i) ⁻¹' S) = μF S := by
    intro i
    unfold productMeasure
    exact (measurePreserving_eval (fun _ : Fin N => μF) i).measure_preimage hS.nullMeasurableSet
  unfold productMeasure at heach ⊢
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left h bot_le

/-- The one-particle density measure is a probability measure when `∫F = 1`. -/
lemma zmo_probability_of_mass {F : Phase → ℝ} {A : ℝ} (hFm : Measurable F) (hF : ∀ z, 0 < F z)
    (hA0 : 0 ≤ A) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A) (hprob : ∫ z, F z = 1) :
    IsProbabilityMeasure (oneParticleMeasure F) := by
  have hFint : Integrable F (volume : Measure Phase) := by
    have := (zmo_int hFm hF hA0 hA (le_refl (0:ℝ)) (by norm_num)).1
    simpa using this
  constructor
  unfold oneParticleMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ (fun z => (hF z).le)), hprob,
    ENNReal.ofReal_one]

/-- Tail of the score on one particle: `μ_F{R < ‖ψ‖} ≤ C^p max(A,1) I_14 R^(-p)`. -/
lemma zmo_tail_measure {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {F : Phase → ℝ} {ψ : Phase → E} {A C lam p R : ℝ} (hFm : Measurable F)
    (hF : ∀ z, 0 < F z) (hA0 : 0 ≤ A) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A)
    (hψm : Measurable ψ) (hC0 : 0 ≤ C) (hlam0 : 0 ≤ lam) (hp : 0 ≤ p)
    (hlp : lam * p ≤ 1 / 2) (hψb : ∀ z, ‖ψ z‖ ≤ C * F z ^ (-lam)) (hR : 0 < R) :
    oneParticleMeasure F {z | R < ‖ψ z‖} ≤
      ENNReal.ofReal (C ^ p * (max A 1 * zmoI14) * R ^ (-p)) := by
  obtain ⟨hI, hJ⟩ := zmo_score_moment hFm hF hA0 hA hψm hC0 hlam0 hp hlp hψb
  have hSm : MeasurableSet {z | R < ‖ψ z‖} := measurableSet_lt measurable_const hψm.norm
  have hGI : Integrable (fun z => R ^ (-p) * (F z * ‖ψ z‖ ^ p)) (volume : Measure Phase) :=
    hI.const_mul _
  have hGnn : ∀ z, 0 ≤ R ^ (-p) * (F z * ‖ψ z‖ ^ p) := fun z =>
    mul_nonneg (Real.rpow_nonneg hR.le _)
      (mul_nonneg (hF z).le (Real.rpow_nonneg (norm_nonneg _) _))
  have hpt : ∀ z, {z | R < ‖ψ z‖}.indicator (fun z => ENNReal.ofReal (F z)) z
      ≤ ENNReal.ofReal (R ^ (-p) * (F z * ‖ψ z‖ ^ p)) := by
    intro z
    by_cases hz : z ∈ {z | R < ‖ψ z‖}
    · rw [Set.indicator_of_mem hz]
      apply ENNReal.ofReal_le_ofReal
      have hz' : R < ‖ψ z‖ := hz
      have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR p
      have hle : R ^ p ≤ ‖ψ z‖ ^ p := Real.rpow_le_rpow hR.le hz'.le hp
      have hX : 1 ≤ R ^ (-p) * ‖ψ z‖ ^ p := by
        rw [Real.rpow_neg hR.le, inv_mul_eq_div, le_div_iff₀ hRp, one_mul]
        exact hle
      calc F z = F z * 1 := (mul_one _).symm
        _ ≤ F z * (R ^ (-p) * ‖ψ z‖ ^ p) := mul_le_mul_of_nonneg_left hX (hF z).le
        _ = F z * (R ^ (-p) * ‖ψ z‖ ^ p) := rfl
        _ = R ^ (-p) * (F z * ‖ψ z‖ ^ p) := by ring
    · rw [Set.indicator_of_notMem hz]
      exact bot_le
  calc oneParticleMeasure F {z | R < ‖ψ z‖}
      = ∫⁻ z in {z | R < ‖ψ z‖}, ENNReal.ofReal (F z) := by
        unfold oneParticleMeasure
        rw [withDensity_apply _ hSm]
    _ = ∫⁻ z, {z | R < ‖ψ z‖}.indicator (fun z => ENNReal.ofReal (F z)) z :=
        (lintegral_indicator hSm _).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (R ^ (-p) * (F z * ‖ψ z‖ ^ p)) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ z, R ^ (-p) * (F z * ‖ψ z‖ ^ p) ∂(volume : Measure Phase)) :=
        (ofReal_integral_eq_lintegral_ofReal hGI (ae_of_all _ hGnn)).symm
    _ ≤ ENNReal.ofReal (C ^ p * (max A 1 * zmoI14) * R ^ (-p)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul, mul_comm (C ^ p * (max A 1 * zmoI14)) _]
        exact mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hR.le _)

end RieszChaos.Zmo
