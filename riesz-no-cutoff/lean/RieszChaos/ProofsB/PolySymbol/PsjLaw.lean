module

public import RieszChaos.ProofsB.Cut.CutMicroRows

/-! # The product law of the profile is dominated by that of the mixture

The weight of the envelope in the mixture is at most `N⁻²`, so that the density of `N` particles
loses at most the factor `(1 - N⁻²)⁻ᴺ ≤ 2`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

theorem psj_law_le (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval D.T) :
    productLaw D.g t N ≤ (2 : ℝ≥0∞) • productLaw (D.F N) t N := by
  obtain ⟨G, hGpos, hGc, -, -, -, -, -, hF⟩ := hm.mixture
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ)) := ⟨_, rfl⟩
  have hFz : ∀ z, D.F N t z = (1 - η) * D.g t z + η * G (D.flow.Φ 0 t z) := fun z => by
    rw [hηdef]; exact hF N t z ht
  have hη0 : 0 ≤ η := by
    rw [hηdef]; exact le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hηh : η ≤ 1/2 := by rw [hηdef]; exact min_le_left _ _
  have hηN : η ≤ ((N : ℝ) ^ 2)⁻¹ := by
    have h1 : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_two]
    rw [hηdef]; exact (min_le_right _ _).trans h1.le
  have hpos : 0 < 1 - η := by linarith
  have hpow : 1/2 ≤ (1 - η) ^ N := by
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · norm_num
      · simp only [pow_one]; linarith
    · have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hbern := one_add_mul_le_pow (a := -η) (by linarith) N
      have hsub : (1 : ℝ) + -η = 1 - η := by ring
      rw [hsub] at hbern
      have h1 : (N : ℝ) * η ≤ (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hηN (by positivity)
      have h2 : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ ≤ 1/2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
  have hFnn : ∀ z, 0 ≤ D.F N t z := fun z => by
    rw [hFz z]
    exact add_nonneg (mul_nonneg hpos.le (hm.nonnegative t ht z)) (mul_nonneg hη0 (hGpos _).le)
  have hpt : ∀ z, D.g t z ≤ (1 - η)⁻¹ * D.F N t z := fun z => by
    have hle : (1 - η) * D.g t z ≤ D.F N t z := by
      rw [hFz z]
      nlinarith [mul_nonneg hη0 (hGpos (D.flow.Φ 0 t z)).le]
    calc D.g t z = (1 - η)⁻¹ * ((1 - η) * D.g t z) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (1 - η)⁻¹ * D.F N t z := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
  have hgm : Measurable (D.g t) := (hm.schwartz.contDiff t ht).continuous.measurable
  have hpair : Measurable (fun z : Phase => (((0 : ℝ), t), z)) :=
    measurable_const.prodMk measurable_id
  have hΦm : Measurable (fun z => D.flow.Φ 0 t z) := D.flow.measurable.comp hpair
  have hGm : Measurable G := hGc.continuous.measurable
  have hFm : Measurable (D.F N t) := by
    have : D.F N t = fun z => (1 - η) * D.g t z + η * G (D.flow.Φ 0 t z) := funext hFz
    rw [this]
    exact (hgm.const_mul _).add ((hGm.comp hΦm).const_mul _)
  have hL1 : productLaw D.g t N = (volume : Measure (Config N)).withDensity
      (fun Z => ENNReal.ofReal (productDensity (D.g t) Z)) :=
    productLaw_eq_withDensity_productDensity hgm (hm.nonnegative t ht)
  have hL2 : productLaw (D.F N) t N = (volume : Measure (Config N)).withDensity
      (fun Z => ENNReal.ofReal (productDensity (D.F N t) Z)) :=
    productLaw_eq_withDensity_productDensity hFm hFnn
  set K : ℝ≥0∞ := ENNReal.ofReal ((1 - η)⁻¹) ^ N with hKdef
  have hK : K ≤ 2 := by
    have hKeq : K = ENNReal.ofReal (((1 - η)⁻¹) ^ N) := by
      rw [hKdef, ENNReal.ofReal_pow (inv_nonneg.2 hpos.le)]
    rw [hKeq, inv_pow]
    have hle2 : ((1 - η) ^ N)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (pow_pos hpos N)]
      linarith
    calc ENNReal.ofReal (((1 - η) ^ N)⁻¹) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hle2
      _ = 2 := ENNReal.ofReal_ofNat 2
  have hkey : ∀ Z : Config N, ENNReal.ofReal (productDensity (D.g t) Z) ≤
      K * ENNReal.ofReal (productDensity (D.F N t) Z) := fun Z => by
    unfold productDensity
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hm.nonnegative t ht _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hFnn _)]
    have hi : ∀ i, ENNReal.ofReal (D.g t (Z i)) ≤
        ENNReal.ofReal ((1 - η)⁻¹) * ENNReal.ofReal (D.F N t (Z i)) := fun i => by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]
      exact ENNReal.ofReal_le_ofReal (hpt _)
    calc ∏ i, ENNReal.ofReal (D.g t (Z i))
        ≤ ∏ i, (ENNReal.ofReal ((1 - η)⁻¹) * ENNReal.ofReal (D.F N t (Z i))) :=
          Finset.prod_le_prod (fun i _ => hi i)
      _ = K * ∏ i, ENNReal.ofReal (D.F N t (Z i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmono : productLaw D.g t N ≤ K • productLaw (D.F N) t N := by
    rw [hL1, hL2, ← withDensity_smul' K _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine withDensity_mono (ae_of_all _ fun Z => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hkey Z
  have hsm : K • productLaw (D.F N) t N ≤ (2 : ℝ≥0∞) • productLaw (D.F N) t N := by
    refine Measure.le_iff'.2 fun s => ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
  exact hmono.trans hsm

theorem psj_law_integrable (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ}
    {t : ℝ} (ht : t ∈ profileTimeInterval D.T) {X : Config N → ℝ}
    (hX : Integrable X (productLaw (D.F N) t N)) :
    Integrable X (productLaw D.g t N) ∧
      configL1Norm D.g t X ≤ 2 * configL1Norm (D.F N) t X := by
  have hle := psj_law_le D hm N ht
  have hX2 : Integrable X ((2 : ℝ≥0∞) • productLaw (D.F N) t N) :=
    hX.smul_measure ENNReal.ofNat_ne_top
  refine ⟨hX2.mono_measure hle, ?_⟩
  unfold configL1Norm
  have habs : Integrable (fun Z => |X Z|) ((2 : ℝ≥0∞) • productLaw (D.F N) t N) :=
    hX.abs.smul_measure ENNReal.ofNat_ne_top
  calc ∫ Z, |X Z| ∂productLaw D.g t N
      ≤ ∫ Z, |X Z| ∂((2 : ℝ≥0∞) • productLaw (D.F N) t N) :=
        integral_mono_measure hle (ae_of_all _ fun Z => abs_nonneg _) habs
    _ = 2 * ∫ Z, |X Z| ∂productLaw (D.F N) t N := by
        rw [integral_smul_measure]
        simp

end RieszChaos.ProofsB
