module

public import RieszChaos.ProofsB.VarSup.EncounterVolume

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal Classical

namespace RieszChaos.ProofsB

variable {f : ℝ → Phase → ℝ}

/-- The Lebesgue volume of a phase ball is the product of two `Pos` volumes. -/
lemma varSup_volume_phase_ball (a : Phase) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall a ρ) = ENNReal.ofReal (ρ ^ 3 * varSupW) * ENNReal.ofReal (ρ ^ 3 * varSupW) := by
  obtain ⟨x, y⟩ := a
  rw [← closedBall_prod_same, varSup_volume_prod_closedBall x y hρ hρ]

/-- The `f_0 dz` measure is bounded above on a Borel set inside a ball. -/
lemma varSup_mu_le {F : ℝ} {K : Set Phase} (hdens : ∀ q ∈ K, f 0 q ≤ F)
    {B : Set Phase} (hB : MeasurableSet B) (hBK : B ⊆ K) :
    vlasovMeasure f 0 B ≤ ENNReal.ofReal F * volume B := by
  unfold vlasovMeasure
  rw [withDensity_apply _ hB]
  calc ∫⁻ q in B, ENNReal.ofReal (f 0 q) ≤ ∫⁻ q in B, ENNReal.ofReal F :=
        setLIntegral_mono' hB (fun q hq => ENNReal.ofReal_le_ofReal (hdens q (hBK hq)))
    _ = ENNReal.ofReal F * volume B := setLIntegral_const _ _

/-- The `f_0 dz` measure is bounded below on a Borel set inside a ball. -/
lemma varSup_mu_ge {m0 : ℝ} {K : Set Phase} (hdens : ∀ q ∈ K, m0 ≤ f 0 q)
    {B : Set Phase} (hB : MeasurableSet B) (hBK : B ⊆ K) :
    ENNReal.ofReal m0 * volume B ≤ vlasovMeasure f 0 B := by
  unfold vlasovMeasure
  rw [withDensity_apply _ hB]
  calc ENNReal.ofReal m0 * volume B = ∫⁻ q in B, ENNReal.ofReal m0 := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in B, ENNReal.ofReal (f 0 q) :=
        setLIntegral_mono' hB (fun q hq => ENNReal.ofReal_le_ofReal (hdens q (hBK hq)))

/-- Cube-product bound: the `f_0 dz`-mass of a phase cube of radius `ρ` is at most
`F (ρ³ W)²`. -/
lemma varSup_cube_mass_le {F : ℝ} (hF : 0 ≤ F) {K : Set Phase} (hdens : ∀ q ∈ K, f 0 q ≤ F)
    (a : Phase) {ρ : ℝ} (hρ : 0 ≤ ρ) (hK : closedBall a ρ ⊆ K) :
    vlasovMeasure f 0 (closedBall a ρ) ≤ ENNReal.ofReal (F * (ρ ^ 3 * varSupW) ^ 2) := by
  refine le_trans (varSup_mu_le hdens measurableSet_closedBall hK) (le_of_eq ?_)
  have hX : 0 ≤ ρ ^ 3 * varSupW := mul_nonneg (pow_nonneg hρ 3) varSupW_pos.le
  rw [varSup_volume_phase_ball a hρ, ← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hF]
  congr 1; ring

/-- The counting set: centre pairs whose cube products meet `U`. -/
noncomputable def varSupCountSet (C : Finset Phase) (U : Set (Phase × Phase)) (m : ℕ) :
    Finset (Phase × Phase) :=
  (C ×ˢ C).filter (fun ab => ∃ p ∈ U, dist p.1 ab.1 ≤ 1 / m ∧ dist p.2 ab.2 ≤ 1 / m)

set_option maxHeartbeats 100000 in
/-- Counting: the `ν₀`-measure of `U` is at most the number of cube pairs meeting `U`,
times the maximal cube-pair mass `F² W⁴ m^{-12}`. -/
theorem varSup_count [IsFiniteMeasure (vlasovMeasure f 0)]
    {m : ℕ} (hm : 1 ≤ m) {R₀ : ℝ} (_hR₀ : 0 ≤ R₀) {C : Finset Phase}
    (hC : ∀ a ∈ C, a ∈ closedBall (0 : Phase) (2 * R₀ + 4))
    (hcov : ∀ p : Phase, ‖p‖ ≤ R₀ → ∃ c ∈ C, dist p c ≤ 1 / m)
    {U : Set (Phase × Phase)} (_hUm : MeasurableSet U)
    (hU : ∀ p ∈ U, ‖p.1‖ ≤ R₀ ∧ ‖p.2‖ ≤ R₀)
    {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), f 0 q ≤ F)
    {u : ℝ} (hu : ENNReal.ofReal u ≤ (vlasovMeasure f 0).prod (vlasovMeasure f 0) U) :
    u ≤ ((varSupCountSet C U m).card : ℝ) * (F ^ 2 * varSupW ^ 4) * (1 / (m : ℝ)) ^ 12 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (m : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set S := varSupCountSet C U m with hS
  -- every cube pair is in the ball of radius `2 R₀ + 5`
  have hball : ∀ a ∈ C, closedBall a ρ ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro a ha q hq
    have h1 := hC a ha
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [mem_closedBall] at hq
    have hm1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one hm0]; exact_mod_cast hm
    have := norm_le_insert' q a
    linarith [dist_eq_norm q a]
  -- covering of `U` by the cube products
  have hcover : U ⊆ ⋃ ab ∈ S, closedBall ab.1 ρ ×ˢ closedBall ab.2 ρ := by
    intro p hp
    obtain ⟨a, ha, hda⟩ := hcov p.1 (hU p hp).1
    obtain ⟨b, hb, hdb⟩ := hcov p.2 (hU p hp).2
    refine mem_biUnion (x := (a, b)) ?_ ⟨mem_closedBall.2 hda, mem_closedBall.2 hdb⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, p, hp, hda, hdb⟩
  -- each cube product has mass at most `F² (ρ^3 W)^4`
  have hcube : ∀ ab ∈ S, (vlasovMeasure f 0).prod (vlasovMeasure f 0)
      (closedBall ab.1 ρ ×ˢ closedBall ab.2 ρ) ≤ ENNReal.ofReal (F ^ 2 * varSupW ^ 4 * ρ ^ 12) := by
    intro ab hab
    have hab' := (Finset.mem_filter.mp hab).1
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab'
    rw [Measure.prod_prod]
    have h1 := varSup_cube_mass_le hF0 hF ab.1 hρ0 (hball ab.1 ha)
    have h2 := varSup_cube_mass_le hF0 hF ab.2 hρ0 (hball ab.2 hb)
    refine le_trans (mul_le_mul' h1 h2) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hsum : (vlasovMeasure f 0).prod (vlasovMeasure f 0) U ≤
      ∑ ab ∈ S, ENNReal.ofReal (F ^ 2 * varSupW ^ 4 * ρ ^ 12) := by
    refine le_trans (measure_mono hcover) ?_
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    exact Finset.sum_le_sum hcube
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hfin : ENNReal.ofReal u ≤ ENNReal.ofReal (((S.card : ℕ) : ℝ) * (F ^ 2 * varSupW ^ 4 * ρ ^ 12)) := by
    refine le_trans hu (le_trans hsum (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  calc u ≤ ((S.card : ℕ) : ℝ) * (F ^ 2 * varSupW ^ 4 * ρ ^ 12) := this
    _ = ((S.card : ℕ) : ℝ) * (F ^ 2 * varSupW ^ 4) * (1 / (m : ℝ)) ^ 12 := by
        rw [hρdef]; ring

end RieszChaos.ProofsB
