module

public import RieszChaos.Proofs.TbGrid
public import RieszChaos.Loss.TubesDefs

/-!
# Counting cubes and bump masses (brief File 4, `TbGrid`, continued)

* `tb_mu_le`, `tb_mu_ge`: the measure `f_0 dz` of a set in a fixed ball is bounded above
  and below by the density bounds times the Lebesgue volume.
* `tb_count`: a measurable set `U` of pairs of phase points of norm `≤ R₀` has
  `ν₀(U) ≤ #{(a,b) ∈ C²: cube products meet U} · F² W⁴ m^{-12}`.
* `tb_mass_ge`: the mass `∫ bumpAt m a dμ₀ ≥ c m^{-3}` for centres in the fixed ball.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- The Lebesgue volume of a phase ball is the product of two `Pos` volumes. -/
lemma tb_volume_phase_ball (a : Phase) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall a ρ) = ENNReal.ofReal (ρ ^ 3 * tbW) * ENNReal.ofReal (ρ ^ 3 * tbW) := by
  obtain ⟨x, y⟩ := a
  rw [← closedBall_prod_same, tb_volume_prod_closedBall x y hρ hρ]

/-- Upper density bound for `f_0` on a ball. -/
lemma tb_density_upper (h : PathLossProfile T f) (R : ℝ) (hR : 0 ≤ R) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ q ∈ closedBall (0 : Phase) R, f 0 q ≤ F := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem h.hT
  have hc : ContinuousOn (f 0) (closedBall (0 : Phase) R) :=
    ((h.contDiff_two 0 h0).continuous).continuousOn
  obtain ⟨q₀, hq₀, hmax⟩ := (isCompact_closedBall (0 : Phase) R).exists_isMaxOn
    (⟨0, mem_closedBall_self hR⟩ : (closedBall (0 : Phase) R).Nonempty) hc
  refine ⟨f 0 q₀, (h.positive 0 h0 q₀).le, fun q hq => hmax hq⟩

/-- The `f_0 dz` measure is bounded above on a Borel set inside a ball. -/
lemma tb_mu_le {F : ℝ} {K : Set Phase} (hdens : ∀ q ∈ K, f 0 q ≤ F)
    {B : Set Phase} (hB : MeasurableSet B) (hBK : B ⊆ K) :
    vlasovMeasure f 0 B ≤ ENNReal.ofReal F * volume B := by
  unfold vlasovMeasure
  rw [withDensity_apply _ hB]
  calc ∫⁻ q in B, ENNReal.ofReal (f 0 q) ≤ ∫⁻ q in B, ENNReal.ofReal F :=
        setLIntegral_mono' hB (fun q hq => ENNReal.ofReal_le_ofReal (hdens q (hBK hq)))
    _ = ENNReal.ofReal F * volume B := setLIntegral_const _ _

/-- The `f_0 dz` measure is bounded below on a Borel set inside a ball. -/
lemma tb_mu_ge {m0 : ℝ} {K : Set Phase} (hdens : ∀ q ∈ K, m0 ≤ f 0 q)
    {B : Set Phase} (hB : MeasurableSet B) (hBK : B ⊆ K) :
    ENNReal.ofReal m0 * volume B ≤ vlasovMeasure f 0 B := by
  unfold vlasovMeasure
  rw [withDensity_apply _ hB]
  calc ENNReal.ofReal m0 * volume B = ∫⁻ q in B, ENNReal.ofReal m0 := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in B, ENNReal.ofReal (f 0 q) :=
        setLIntegral_mono' hB (fun q hq => ENNReal.ofReal_le_ofReal (hdens q (hBK hq)))

/-- Cube-product bound: the `f_0 dz`-mass of a phase cube of radius `ρ` is at most
`F (ρ³ W)²`. -/
lemma tb_cube_mass_le {F : ℝ} (hF : 0 ≤ F) {K : Set Phase} (hdens : ∀ q ∈ K, f 0 q ≤ F)
    (a : Phase) {ρ : ℝ} (hρ : 0 ≤ ρ) (hK : closedBall a ρ ⊆ K) :
    vlasovMeasure f 0 (closedBall a ρ) ≤ ENNReal.ofReal (F * (ρ ^ 3 * tbW) ^ 2) := by
  refine le_trans (tb_mu_le hdens measurableSet_closedBall hK) (le_of_eq ?_)
  have hX : 0 ≤ ρ ^ 3 * tbW := mul_nonneg (pow_nonneg hρ 3) tbW_pos.le
  rw [tb_volume_phase_ball a hρ, ← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hF]
  congr 1; ring

/-- The counting set: centre pairs whose cube products meet `U`. -/
noncomputable def tbCountSet (C : Finset Phase) (U : Set (Phase × Phase)) (m : ℕ) :
    Finset (Phase × Phase) :=
  (C ×ˢ C).filter (fun ab => ∃ p ∈ U, dist p.1 ab.1 ≤ 1 / m ∧ dist p.2 ab.2 ≤ 1 / m)

/-- Counting: the `ν₀`-measure of `U` is at most the number of cube pairs meeting `U`,
times the maximal cube-pair mass `F² W⁴ m^{-12}`. -/
theorem tb_count [IsFiniteMeasure (vlasovMeasure f 0)] (h : PathLossProfile T f)
    {m : ℕ} (hm : 1 ≤ m) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {C : Finset Phase}
    (hC : ∀ a ∈ C, a ∈ closedBall (0 : Phase) (2 * R₀ + 4))
    (hcov : ∀ p : Phase, ‖p‖ ≤ R₀ → ∃ c ∈ C, dist p c ≤ 1 / m)
    {U : Set (Phase × Phase)} (hUm : MeasurableSet U)
    (hU : ∀ p ∈ U, ‖p.1‖ ≤ R₀ ∧ ‖p.2‖ ≤ R₀)
    {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), f 0 q ≤ F)
    {u : ℝ} (hu : ENNReal.ofReal u ≤ (vlasovMeasure f 0).prod (vlasovMeasure f 0) U) :
    u ≤ ((tbCountSet C U m).card : ℝ) * (F ^ 2 * tbW ^ 4) * (1 / (m : ℝ)) ^ 12 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (m : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set S := tbCountSet C U m with hS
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
      (closedBall ab.1 ρ ×ˢ closedBall ab.2 ρ) ≤ ENNReal.ofReal (F ^ 2 * tbW ^ 4 * ρ ^ 12) := by
    intro ab hab
    have hab' := (Finset.mem_filter.mp hab).1
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab'
    rw [Measure.prod_prod]
    have h1 := tb_cube_mass_le hF0 hF ab.1 hρ0 (hball ab.1 ha)
    have h2 := tb_cube_mass_le hF0 hF ab.2 hρ0 (hball ab.2 hb)
    refine le_trans (mul_le_mul' h1 h2) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hsum : (vlasovMeasure f 0).prod (vlasovMeasure f 0) U ≤
      ∑ ab ∈ S, ENNReal.ofReal (F ^ 2 * tbW ^ 4 * ρ ^ 12) := by
    refine le_trans (measure_mono hcover) ?_
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    exact Finset.sum_le_sum hcube
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hK0 : 0 ≤ F ^ 2 * tbW ^ 4 * ρ ^ 12 := by positivity
  have hfin : ENNReal.ofReal u ≤ ENNReal.ofReal (((S.card : ℕ) : ℝ) * (F ^ 2 * tbW ^ 4 * ρ ^ 12)) := by
    refine le_trans hu (le_trans hsum (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  calc u ≤ ((S.card : ℕ) : ℝ) * (F ^ 2 * tbW ^ 4 * ρ ^ 12) := this
    _ = ((S.card : ℕ) : ℝ) * (F ^ 2 * tbW ^ 4) * (1 / (m : ℝ)) ^ 12 := by
        rw [hρdef]; ring

/-- Mass lower bound for the bumps centred in the fixed ball. -/
lemma tb_mass_ge (h : PathLossProfile T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {μlow : ℝ} (hμ0 : 0 ≤ μlow)
    (hlow : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), μlow ≤ f 0 q)
    {m : ℕ} (hm : 1 ≤ m) {a : Phase} (ha : a ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    μlow * tbW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3 ≤
      ∫ z, bumpAt m a z ∂(vlasovMeasure f 0) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (4 * (m : ℝ)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set B : Set Phase := closedBall a ρ with hB
  have hBK : B ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    have h1 := ha
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [hB, mem_closedBall] at hq
    have hm1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := norm_le_insert' q a
    linarith [dist_eq_norm q a]
  -- pointwise lower bound by an indicator
  have hpt : ∀ z, B.indicator (fun _ => (m : ℝ) ^ 3) z ≤ bumpAt m a z := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have hzb : z ∈ closedBall a ρ := hz
      rw [mem_closedBall, dist_eq_norm] at hzb
      have hn : ‖(m : ℝ) • (z - a)‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have : (m : ℝ) * ‖z - a‖ ≤ (m : ℝ) * ρ := mul_le_mul_of_nonneg_left hzb hm0.le
        have e : (m : ℝ) * ρ = 1 / 4 := by rw [hρdef]; field_simp
        linarith
      unfold bumpAt
      have hb1 : baseBump ((m : ℝ) • (z - a)) = 1 := by
        show baseBumpData ((m : ℝ) • (z - a)) = 1
        exact baseBumpData.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hn)
      rw [hb1, mul_one]
    · rw [indicator_of_notMem hz]
      exact bumpAt_nonneg m a z
  have hint1 : ∫ z, B.indicator (fun _ => (m : ℝ) ^ 3) z ∂(vlasovMeasure f 0) ≤
      ∫ z, bumpAt m a z ∂(vlasovMeasure f 0) :=
    integral_mono ((integrable_const _).indicator measurableSet_closedBall) (bumpAt_integrable m a)
      hpt
  have hind : ∫ z, B.indicator (fun _ => (m : ℝ) ^ 3) z ∂(vlasovMeasure f 0) =
      (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 := by
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real]
  -- the mass of the small ball
  have hmass : μlow * tbW ^ 2 * ρ ^ 6 ≤ (vlasovMeasure f 0 B).toReal := by
    have hlb := tb_mu_ge (m0 := μlow) (fun q hq => hlow q (hBK hq)) measurableSet_closedBall
      (subset_refl B)
    rw [tb_volume_phase_ball a hρ0] at hlb
    have hX : 0 ≤ ρ ^ 3 * tbW := mul_nonneg (pow_nonneg hρ0 3) tbW_pos.le
    have e : ENNReal.ofReal μlow * (ENNReal.ofReal (ρ ^ 3 * tbW) * ENNReal.ofReal (ρ ^ 3 * tbW))
        = ENNReal.ofReal (μlow * tbW ^ 2 * ρ ^ 6) := by
      rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hμ0]
      congr 1; ring
    rw [e] at hlb
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlb
  rw [hind] at hint1
  calc μlow * tbW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3
      ≤ (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 := by
        have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
        have key : μlow * tbW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3 = μlow * tbW ^ 2 * ρ ^ 6 * (m : ℝ) ^ 3 := by
          rw [hρdef]; field_simp <;> ring
        rw [key]
        exact mul_le_mul_of_nonneg_right hmass hm3
    _ = (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 := rfl
    _ ≤ ∫ z, bumpAt m a z ∂(vlasovMeasure f 0) := hint1

end RieszChaos
