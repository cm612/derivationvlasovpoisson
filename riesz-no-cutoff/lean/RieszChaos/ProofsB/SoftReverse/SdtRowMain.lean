module

public import RieszChaos.ProofsB.SoftReverse.SdtRow
public import RieszChaos.ProofsB.SoftReverse.SdtMeas

/-! # The one-time row bounds for `vlasovMeasure g 0` (prefix `sdt_`)

`∫ E_p(X_s(z,z')) dμ(z') ≤ C'` for `0 < p < 3`, `∫ E_3(X_s(z,z')) dμ(z') ≤ C' (1 + log(1/d))`, and the
same integrating over `z` with `z'` fixed (the envelope depends only on `‖X‖`, and `‖X_s(z,z')‖ = ‖X_s(z',z)‖`). -/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- The relative position is antisymmetric up to the norm. -/
lemma sdt_sdyX_norm_swap (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    ‖sdyX Φ s z z'‖ = ‖sdyX Φ s z' z‖ := by
  unfold sdyX
  exact norm_sub_rev _ _

/-- `E_p(X_s(z,z'))` is symmetric in `(z,z')`. -/
lemma sdt_sdyE_swap (p d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    sdyE p d (sdyX Φ s z z') = sdyE p d (sdyX Φ s z' z) := by
  unfold sdyE
  rw [sdt_sdyX_norm_swap Φ s z z']

theorem sdt_row (p : ℝ) (hp0 : 0 < p) (hp3 : p < 3) (C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
      ∀ s ∈ softTimeInterval T, ∀ z : Phase,
        ∫ z', sdyE p d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤ C' := by
  have he : 0 < 3 - p := by linarith
  have h1 : 1 < (2:ℝ) ^ (3 - p) := Real.one_lt_rpow (by norm_num) he
  have hc0 : 0 ≤ (2:ℝ) ^ (3 - p) / ((2:ℝ) ^ (3 - p) - 1) :=
    div_nonneg (by linarith) (by linarith)
  refine ⟨1 + 8 * (sdtQ C).toReal *
      ((2:ℝ) ^ (3 - p) / ((2:ℝ) ^ (3 - p) - 1) * (2:ℝ) ^ (3 - p)), ?_, ?_⟩
  · exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (mul_nonneg hc0 (Real.rpow_nonneg (by norm_num) _)))
  · intro d T χ g Φ hD s hs z
    have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
    have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
    obtain ⟨K, hK1, hK2, _⟩ := sdt_scale_exists hD.d_pos hD.d_le
    have hcore : ∫ z', sdyE p d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤
        1 + ∑ k ∈ Finset.range K, 8 * (sdtQ C).toReal * ((2:ℝ) ^ k * d) ^ (3 - p) :=
      sdt_row_core (vlasovMeasure g 0) (fun z' => sdyX Φ s z z')
        (sdt_sdyX_continuous_right hD.frame hs z).measurable hp0 ENNReal.toReal_nonneg
        (fun a ha => sdt_one_time_bound hD hs z ha) hD.d_pos K hK1
    have hgeo := sdt_geom_sum_rpow he hD.d_pos K
    have hpow : ((2:ℝ) ^ K * d) ^ (3 - p) ≤ (2:ℝ) ^ (3 - p) :=
      Real.rpow_le_rpow (by positivity) hK2 he.le
    have hsum_le : ∑ k ∈ Finset.range K, ((2:ℝ) ^ k * d) ^ (3 - p) ≤
        (2:ℝ) ^ (3 - p) / ((2:ℝ) ^ (3 - p) - 1) * (2:ℝ) ^ (3 - p) :=
      hgeo.trans (mul_le_mul_of_nonneg_left hpow hc0)
    have hMsum : ∑ k ∈ Finset.range K, 8 * (sdtQ C).toReal * ((2:ℝ) ^ k * d) ^ (3 - p) ≤
        8 * (sdtQ C).toReal * ((2:ℝ) ^ (3 - p) / ((2:ℝ) ^ (3 - p) - 1) * (2:ℝ) ^ (3 - p)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    linarith [hcore, hMsum]

theorem sdt_row3 (C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
      ∀ s ∈ softTimeInterval T, ∀ z : Phase,
        ∫ z', sdyE 3 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d)) := by
  refine ⟨1 + 16 * (sdtQ C).toReal, add_nonneg zero_le_one
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg), ?_⟩
  intro d T χ g Φ hD s hs z
  have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  obtain ⟨K, hK1, _, hKl⟩ := sdt_scale_exists hD.d_pos hD.d_le
  have hcore : ∫ z', sdyE 3 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤
      1 + ∑ k ∈ Finset.range K, 8 * (sdtQ C).toReal * ((2:ℝ) ^ k * d) ^ ((3:ℝ) - 3) :=
    sdt_row_core (vlasovMeasure g 0) (fun z' => sdyX Φ s z z')
      (sdt_sdyX_continuous_right hD.frame hs z).measurable (by norm_num) ENNReal.toReal_nonneg
      (fun a ha => sdt_one_time_bound hD hs z ha) hD.d_pos K hK1
  have hz : ∀ k : ℕ, ((2:ℝ) ^ k * d) ^ ((3:ℝ) - 3) = 1 := fun k => by
    rw [sub_self, Real.rpow_zero]
  simp only [hz, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcore
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hD.d_pos]; linarith [hD.d_le])
  have hM : 0 ≤ (sdtQ C).toReal := ENNReal.toReal_nonneg
  have hKM : (K:ℝ) * (8 * (sdtQ C).toReal) ≤ (2 * Real.log (1 / d) + 1) * (8 * (sdtQ C).toReal) :=
    mul_le_mul_of_nonneg_right hKl (by positivity)
  nlinarith [hcore, hKM, mul_nonneg hℓ hM]

/-- The row bound integrating over the first mark `z` with `z'` fixed. -/
theorem sdt_row_left (p : ℝ) (hp0 : 0 < p) (hp3 : p < 3) (C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
      ∀ s ∈ softTimeInterval T, ∀ z' : Phase,
        ∫ z, sdyE p d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤ C' := by
  obtain ⟨C', hC0, hC⟩ := sdt_row p hp0 hp3 C
  refine ⟨C', hC0, fun d T χ g Φ hD s hs z' => ?_⟩
  have hfun : (fun z => sdyE p d (sdyX Φ s z z')) = (fun z => sdyE p d (sdyX Φ s z' z)) :=
    funext fun z => sdt_sdyE_swap p d Φ s z z'
  rw [hfun]
  exact hC d T χ g Φ hD s hs z'

/-- The `E_3` row bound integrating over the first mark `z` with `z'` fixed. -/
theorem sdt_row3_left (C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
      ∀ s ∈ softTimeInterval T, ∀ z' : Phase,
        ∫ z, sdyE 3 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d)) := by
  obtain ⟨C', hC0, hC⟩ := sdt_row3 C
  refine ⟨C', hC0, fun d T χ g Φ hD s hs z' => ?_⟩
  have hfun : (fun z => sdyE 3 d (sdyX Φ s z z')) = (fun z => sdyE 3 d (sdyX Φ s z' z)) :=
    funext fun z => sdt_sdyE_swap 3 d Φ s z z'
  rw [hfun]
  exact hC d T χ g Φ hD s hs z'

end RieszChaos.ProofsB
