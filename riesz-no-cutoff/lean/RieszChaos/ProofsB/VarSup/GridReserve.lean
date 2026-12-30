module

public import RieszChaos.ProofsB.VarSup.EncounterIndex
public import RieszChaos.ProofsB.VarSup.EncounterMass
public import RieszChaos.ProofsB.VarSup.EncounterLp

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace

/-- The `L²` inner product of two `MemLp` functions is the integral of their product. -/
private lemma grid_inner {μ : Measure Phase} {g k : Phase → ℝ} (hg : MemLp g 2 μ) (hk : MemLp k 2 μ) :
    ⟪hg.toLp g, hk.toLp k⟫_ℝ = ∫ z, g z * k z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with z h1 h2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h1, h2]; ring

/-- Cauchy–Schwarz for a function vanishing off `S`: `(∫ g)² ≤ (∫ g²) μ(S)`. -/
private lemma grid_cs {μ : Measure Phase} [IsFiniteMeasure μ] {g : Phase → ℝ} {S : Set Phase}
    (hg : MemLp g 2 μ) (hS : MeasurableSet S) (hgS : ∀ z, z ∉ S → g z = 0) :
    (∫ z, g z ∂μ) ^ 2 ≤ (∫ z, g z * g z ∂μ) * μ.real S := by
  set k : Phase → ℝ := S.indicator (fun _ => (1 : ℝ)) with hkdef
  have hk : MemLp k 2 μ := (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  have hgk : ∀ z, g z * k z = g z := by
    intro z
    by_cases hz : z ∈ S
    · simp [hkdef, hz]
    · simp [hkdef, hz, hgS z hz]
  have hkk : ∀ z, k z * k z = k z := by
    intro z
    by_cases hz : z ∈ S
    · simp [hkdef, hz]
    · simp [hkdef, hz]
  have hI : ∫ z, k z * k z ∂μ = μ.real S := by
    simp only [hkk]
    rw [hkdef, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  have h1 := real_inner_mul_inner_self_le (hg.toLp g) (hk.toLp k)
  rw [grid_inner hg hk, grid_inner hg hg, grid_inner hk hk] at h1
  simp only [hgk, hI] at h1
  rw [sq]
  exact h1

set_option maxHeartbeats 100000 in
/-- A fixed ball outside the grid supports leaves positive mass for the centred Gram bound. -/
theorem varSup_grid_reserve {f : ℝ → Phase → ℝ} [IsProbabilityMeasure (vlasovMeasure f 0)]
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z ∈ closedBall (0 : Phase) (2 * 10 + 7), c ≤ f 0 z)
    (hpos : ∀ i : Fin (varSupDim m),
      0 < ∫ z, (varSupBumpAt m (varSupSite m i) z) ^ 2 ∂(vlasovMeasure f 0)) :
    ∑ i : Fin (varSupDim m),
      (∫ z, varSupBumpAt m (varSupSite m i) z ∂(vlasovMeasure f 0)) ^ 2 /
        (∫ z, (varSupBumpAt m (varSupSite m i) z) ^ 2 ∂(vlasovMeasure f 0)) ≤
      1 - c * ((1 / 2 : ℝ) ^ 3 * varSupW) ^ 2 := by
  let μ := vlasovMeasure f 0
  let p : Phase := (EuclideanSpace.single 0 26, 0)
  have hp : ‖p‖ = 26 := by simp [p, Prod.norm_def, PiLp.norm_single]
  let B := closedBall p (1 / 2 : ℝ)
  let ρ : ℝ := 1 / (2 * (m : ℝ))
  let A (i : Fin (varSupDim m)) := ball (varSupSite m i) ρ
  let U := ⋃ i ∈ (Finset.univ : Finset (Fin (varSupDim m))), A i
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : ρ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hBsub : B ⊆ closedBall (0 : Phase) (2 * 10 + 7) := by
    intro q hq
    have hq' : dist q p ≤ 1 / 2 := mem_closedBall.mp hq
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_insert' q p, dist_eq_norm q p]
  obtain ⟨hsite, _, hsep, _⟩ := varSup_sites_spec hm
  have hUsub : ∀ q ∈ U, ‖q‖ ≤ 25 := by
    intro q hq
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hq
    have hi' : dist q (varSupSite m i) < ρ := mem_ball.mp hi
    have hcenter := mem_closedBall_zero_iff.mp (hsite _ (varSup_site_mem m i))
    linarith [norm_le_insert' q (varSupSite m i), dist_eq_norm q (varSupSite m i)]
  have hdisj : Disjoint U B := by
    rw [Set.disjoint_left]
    intro q hqU hqB
    have hq' : ‖q - p‖ ≤ 1 / 2 := by simpa only [dist_eq_norm] using mem_closedBall.mp hqB
    have hnorm := norm_sub_norm_le p q
    rw [norm_sub_rev] at hnorm
    linarith [hUsub q hqU]
  have hpair : (↑(Finset.univ : Finset (Fin (varSupDim m))) :
      Set (Fin (varSupDim m))).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply ball_disjoint_ball
    have hdist := hsep _ (varSup_site_mem m i) _ (varSup_site_mem m j)
      (fun e => hij (varSup_site_injective m e))
    have hρ : ρ + ρ = 1 / (m : ℝ) := by
      dsimp only [ρ]
      field_simp [show (m : ℝ) ≠ 0 by linarith]
      ring
    exact hρ.trans_le hdist
  have hsum : μ.real U = ∑ i, μ.real (A i) := by
    rw [show U = _ from rfl, measureReal_biUnion_finset hpair (fun _ _ => measurableSet_ball)]
  have hsplit : μ.real (U ∪ B) = μ.real U + μ.real B :=
    measureReal_union hdisj measurableSet_closedBall (measure_ne_top _ _) (measure_ne_top _ _)
  have htot : μ.real (U ∪ B) ≤ 1 := by
    exact (measureReal_mono (μ := μ) (Set.subset_univ (U ∪ B))).trans_eq (by simp)
  have hBlow : c * ((1 / 2 : ℝ) ^ 3 * varSupW) ^ 2 ≤ μ.real B := by
    have hvol := varSup_mu_ge hlow (B := B) measurableSet_closedBall hBsub
    change ENNReal.ofReal c * volume (closedBall p (1 / 2)) ≤ μ B at hvol
    rw [varSup_volume_phase_ball p (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) varSupW_pos.le),
      ← ENNReal.ofReal_mul hc.le] at hvol
    rw [sq]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hvol
  have hterm (i : Fin (varSupDim m)) :
      (∫ z, varSupBumpAt m (varSupSite m i) z ∂μ) ^ 2 /
          (∫ z, (varSupBumpAt m (varSupSite m i) z) ^ 2 ∂μ) ≤ μ.real (A i) := by
    apply (div_le_iff₀ (hpos i)).mpr
    rw [mul_comm]
    have hvanish : ∀ z ∉ A i, varSupBumpAt m (varSupSite m i) z = 0 := by
      intro z hz
      by_contra hn
      exact hz (varSup_bump_dist hm hn)
    simpa only [pow_two] using
      grid_cs (varSup_bump_memLp μ m (varSupSite m i)) measurableSet_ball hvanish
  calc
    _ ≤ ∑ i, μ.real (A i) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = μ.real U := hsum.symm
    _ ≤ _ := by linarith

end RieszChaos.ProofsB
