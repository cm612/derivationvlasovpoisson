module

public import RieszChaos.ProofsB.M7Score.Zero.FiberZeroAux

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.KernelDefs

public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Bounds01

public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core

public import RieszChaos.ProofsB.S11.Adapters.Core
public import RieszChaos.ProofsB.S11.Adapters.M1Weighted

/-!
# Weighted `m1` fibre bound at `u = 0`

We combine the zero-offset fibre formula with the radial dyadic decomposition
of `(a + |x - x_i|)^(-2+d)` and the kernel-ball estimate of `S11Zero.Core`.
The resulting bound is `C N^η R_*^d a^(-1+d)`, with no `m7rf_S5FiberInput`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

lemma m7zz_lintegral_fiberGoodK_zero_mul_kernel_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hαd : α ≤ 2 - (row.d : ℝ))
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Mρ : ℝ} (hMρ0 : 0 ≤ Mρ)
    (hMρ : ∀ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ≤ Mρ)
    (hij : i ≠ j) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (Z : Config N) (ζ : Pos)
    (hL1 : 2 * signRstar row N < 1) :
    (∫⁻ z : Phase,
      ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j 0 Z z *
        ‖rieszKernel α (position z - ζ)‖) ∂(oneParticleMeasure (f s))) ≤
    ENNReal.ofReal
      ((10 * Mρ * (1 + spatialShellConstant (row.d : ℝ)) * zeroDyadicConst (row.d : ℝ)) *
        ((signRstar row N) ^ (row.d : ℝ) * (signA row N) ^ (-1 + (row.d : ℝ)))) := by
  classical
  set d : ℝ := (row.d : ℝ) with hd
  have hd0 : 0 ≤ d := by rw [hd]; exact predictionRow_d_nonneg hrow
  have hd1 : d < 1 / 2 := by rw [hd]; exact predictionRow_d_lt_half hrow
  have hβpos : 0 < 2 - d := by linarith
  have hαd' : α ≤ 2 - d := by rw [hd]; exact hαd
  set μ : Measure Phase := oneParticleMeasure (f s) with hμ
  set x0 : Pos := position (Z i) with hx0
  set a : ℝ := signA row N with ha
  set R : ℝ := signRstar row N with hR
  set L : ℝ := 2 * R with hL
  have hapos : 0 < a := by rw [ha]; exact signA_pos row hN
  have hRpos : 0 < R := by rw [hR]; exact signRstar_pos row hN
  have hLpos : 0 < L := by rw [hL]; positivity
  have hLlt : L < 1 := by rw [hL, hR]; exact hL1
  have haR : a ≤ R := by rw [ha, hR]; exact signA_le_signRstar hrow hN
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let Y : Phase → ℝ := fun z => ‖position z - x0‖
  let rwgt : Phase → ℝ := fun z => if Y z ≤ L then (a + Y z) ^ (-(2 - d)) else 0
  have hYmeas : Measurable Y := by
    dsimp only [Y]
    exact (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hYnn : ∀ z : Phase, 0 ≤ Y z := fun z => norm_nonneg _
  -- pointwise domination by the radial weight
  have hK_le : ∀ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j 0 Z z ≤ rwgt z := by
    intro z
    rw [m7zz_fiberGoodK_zero_eq_indicator hij hsprof Z]
    by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z
    · rw [Set.indicator_of_mem hz]
      dsimp only [rwgt, Y, x0, L, R]
      split_ifs with hle
      · rw [show -(2 - d) = -2 + (row.d : ℝ) by rw [hd]; ring,
          show a + ‖position z - position (Z i)‖ =
            signA row N + ‖position z - position (Z i)‖ by rw [ha]]
      · exact le_rfl
    · rw [Set.indicator_of_notMem hz]
      dsimp only [rwgt, Y]
      split_ifs with hle
      · have : 0 < a + ‖position z - x0‖ := by linarith [hYnn z]
        exact Real.rpow_nonneg this.le _
      · exact le_rfl
  have hstep1 : (∫⁻ z : Phase,
        ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j 0 Z z *
          ‖rieszKernel α (position z - ζ)‖) ∂μ) ≤
      ∫⁻ z : Phase, ENNReal.ofReal (rwgt z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ∂μ := by
    refine lintegral_mono fun z => ?_
    have hKnn := m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (u := 0)
      (Z := Z) (z := z) hN le_rfl
    rw [ENNReal.ofReal_mul hKnn]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hK_le z)) le_rfl
  -- the zero level set has measure zero
  have hzeroY : μ {z : Phase | Y z ≤ 0} = 0 := by
    have hset : {z : Phase | Y z ≤ 0} = {z : Phase | position z = x0} := by
      ext z
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h
        dsimp only [Y] at h
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
      · intro h
        dsimp only [Y]
        rw [h, sub_self, norm_zero]
    rw [hset]
    exact m7zz_oneParticleMeasure_position_eq_zero hf hs x0
  -- dyadic expansion of the radial weight
  let r : ℕ → ℝ := fun k => L * (1 / 2 : ℝ) ^ k
  let coef : ℕ → ℝ := fun k => (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(2 - d))
  let S : ℕ → Set Phase := fun k => {z : Phase | Y z ≤ r k}
  have hSmeas : ∀ k : ℕ, MeasurableSet (S k) := by
    intro k
    exact measurableSet_le hYmeas measurable_const
  have hKmeas : Measurable (fun z : Phase =>
      ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) := by
    have hpos : Measurable (fun z : Phase => position z - ζ) :=
      measurable_fst.sub measurable_const
    exact ENNReal.measurable_ofReal.comp
      (((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm)
  have hae : ∀ᵐ z ∂μ, ENNReal.ofReal (rwgt z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ≤
      ∑' k : ℕ, ENNReal.ofReal (coef k) *
        (S k).indicator (fun x : Phase => ENNReal.ofReal ‖rieszKernel α (position x - ζ)‖) z := by
    have hzero_ae : ∀ᵐ z ∂μ, z ∉ {z' : Phase | Y z' ≤ 0} :=
      measure_eq_zero_iff_ae_notMem.mp hzeroY
    filter_upwards [hzero_ae] with z hz0
    have hYpos : 0 < Y z := by
      by_contra h
      have hle : Y z ≤ 0 := le_of_not_gt h
      exact hz0 hle
    by_cases hYL : Y z ≤ L
    · have hrw : rwgt z = (a + Y z) ^ (-(2 - d)) := by
        dsimp only [rwgt]; rw [if_pos hYL]
      rw [hrw]
      have hbase := ofReal_rpow_le_tsum_indicator (a := a) (L := L) (β := 2 - d)
        hapos hLpos hβpos hYpos hYL
      have hmul :
          ENNReal.ofReal ((a + Y z) ^ (-(2 - d))) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ≤
            (∑' k : ℕ, ENNReal.ofReal (coef k) *
              {u : ℝ | u ≤ L * (1 / 2 : ℝ) ^ k}.indicator (fun _ => (1 : ENNReal)) (Y z)) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ := by
        exact mul_le_mul' hbase le_rfl
      refine hmul.trans (le_of_eq ?_)
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro k
      by_cases hzk : Y z ≤ r k
      · have hmem : z ∈ S k := hzk
        have hmemY : Y z ∈ {u : ℝ | u ≤ L * (1 / 2 : ℝ) ^ k} := hzk
        rw [Set.indicator_of_mem hmemY, Set.indicator_of_mem hmem, mul_one]
      · have hnot : z ∉ S k := hzk
        have hnotY : Y z ∉ {u : ℝ | u ≤ L * (1 / 2 : ℝ) ^ k} := hzk
        rw [Set.indicator_of_notMem hnotY, Set.indicator_of_notMem hnot]
        simp
    · have hrw : rwgt z = 0 := by
        dsimp only [rwgt]; rw [if_neg hYL]
      rw [hrw, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  have hstep2 : (∫⁻ z : Phase, ENNReal.ofReal (rwgt z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ∂μ) ≤
      ∑' k : ℕ, ENNReal.ofReal (coef k) *
        ∫⁻ z : Phase,
          (S k).indicator (fun x : Phase => ENNReal.ofReal ‖rieszKernel α (position x - ζ)‖) z ∂μ := by
    refine (lintegral_mono_ae hae).trans (le_of_eq ?_)
    rw [lintegral_tsum]
    · apply tsum_congr
      intro k
      have hm : Measurable ((S k).indicator
          (fun x : Phase => ENNReal.ofReal ‖rieszKernel α (position x - ζ)‖)) :=
        hKmeas.indicator (hSmeas k)
      exact lintegral_const_mul (ENNReal.ofReal (coef k)) hm
    · intro k
      exact (measurable_const.mul (hKmeas.indicator (hSmeas k))).aemeasurable
  -- bound each shell integral by the kernel-ball estimate
  have hball_term : ∀ k : ℕ,
      (∫⁻ z : Phase,
        (S k).indicator (fun x : Phase => ENNReal.ofReal ‖rieszKernel α (position x - ζ)‖) z ∂μ) ≤
      ENNReal.ofReal
        ((10 * Mρ * (1 + spatialShellConstant d)) * (r k) ^ (1 + d)) := by
    intro k
    have hrk0 : 0 < r k := by dsimp only [r]; positivity
    have hrk1 : r k < 1 := by
      dsimp only [r]
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hle : L * (1 / 2 : ℝ) ^ k ≤ L := by
        simpa using mul_le_mul_of_nonneg_left hpow hLpos.le
      linarith
    have hS_eq : S k = {z : Phase | ‖position z - x0‖ ≤ r k} := rfl
    have hlin := lintegral_ball_kernel_le (hf := hf) (row := row) (hrow := hrow)
      (hs := hs) (hα := hα) (hαd := by rw [← hd]; exact hαd) (hMρ0 := hMρ0) (hMρ := hMρ)
      (x0 := x0) (ζ := ζ) hrk0 hrk1
    have hEq : (∫⁻ z : Phase,
          (S k).indicator (fun x : Phase => ENNReal.ofReal ‖rieszKernel α (position x - ζ)‖) z ∂μ) =
        ∫⁻ z : Phase,
          ENNReal.ofReal (Set.indicator {z : Phase | ‖position z - x0‖ ≤ r k}
            (fun z => ‖rieszKernel α (position z - ζ)‖) z) ∂(oneParticleMeasure (f s)) := by
      rw [show μ = oneParticleMeasure (f s) from rfl]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ S k
      · have hz' : z ∈ {z : Phase | ‖position z - x0‖ ≤ r k} := by
          simpa [S, Y] using hz
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : z ∉ {z : Phase | ‖position z - x0‖ ≤ r k} := by
          simpa [S, Y] using hz
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', ENNReal.ofReal_zero]
    rw [hEq]
    simpa [d] using hlin
  have hCψ_nn : 0 ≤ 10 * Mρ * (1 + spatialShellConstant d) := by
    have h1 : 0 ≤ spatialShellConstant d := spatialShellConstant_nonneg hd0 hd1
    positivity
  have hsumm_seq : Summable (fun k : ℕ => coef k * (r k) ^ (1 + d)) := by
    have h := summable_dyadic_rpow_mul_rpow (a := a) (L := L) (d := d)
      hapos hLpos hd0 hd1
    simpa only [coef, r] using h
  have htsum_le :
      (∑' k : ℕ, ENNReal.ofReal (coef k) *
        ∫⁻ z : Phase,
          (S k).indicator (fun x : Phase => ENNReal.ofReal ‖rieszKernel α (position x - ζ)‖) z ∂μ) ≤
      ENNReal.ofReal ((10 * Mρ * (1 + spatialShellConstant d)) *
        (∑' k : ℕ, coef k * (r k) ^ (1 + d))) := by
    let Cψ : ℝ := 10 * Mρ * (1 + spatialShellConstant d)
    have hCψ_nn' : 0 ≤ Cψ := hCψ_nn
    have hcoef_nn : ∀ k : ℕ, 0 ≤ coef k := by
      intro k
      dsimp only [coef]
      refine Real.rpow_nonneg ?_ _
      have h1 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_nonneg (by norm_num) _
      have h2 := mul_nonneg hLpos.le h1
      linarith [hapos]
    have hr_nn : ∀ k : ℕ, 0 ≤ (r k) ^ (1 + d) := by
      intro k
      dsimp only [r]
      exact Real.rpow_nonneg (mul_nonneg hLpos.le (pow_nonneg (by norm_num) k)) _
    have hsumm_seq' : Summable (fun k : ℕ => coef k * (r k) ^ (1 + d)) := hsumm_seq
    calc (∑' k : ℕ, ENNReal.ofReal (coef k) *
          ∫⁻ z : Phase,
            (S k).indicator (fun x : Phase => ENNReal.ofReal ‖rieszKernel α (position x - ζ)‖) z ∂μ)
        ≤ ∑' k : ℕ, ENNReal.ofReal (coef k) *
            ENNReal.ofReal (Cψ * (r k) ^ (1 + d)) := by
          refine tsum_le_tsum (fun k => ?_)
          exact mul_le_mul' le_rfl (by simpa [Cψ] using hball_term k)
      _ = ENNReal.ofReal (Cψ * (∑' k : ℕ, coef k * (r k) ^ (1 + d))) := by
          calc (∑' k : ℕ, ENNReal.ofReal (coef k) *
                ENNReal.ofReal (Cψ * (r k) ^ (1 + d)))
              = ∑' k : ℕ, ENNReal.ofReal Cψ *
                  ENNReal.ofReal (coef k * (r k) ^ (1 + d)) := by
                apply tsum_congr
                intro k
                rw [← ENNReal.ofReal_mul (hcoef_nn k), ← ENNReal.ofReal_mul hCψ_nn']
                congr 1
                ring
            _ = ENNReal.ofReal Cψ *
                  ∑' k : ℕ, ENNReal.ofReal (coef k * (r k) ^ (1 + d)) := by
                rw [ENNReal.tsum_mul_left]
            _ = ENNReal.ofReal Cψ *
                  ENNReal.ofReal (∑' k : ℕ, coef k * (r k) ^ (1 + d)) := by
                rw [ENNReal.ofReal_tsum_of_nonneg
                  (fun k => mul_nonneg (hcoef_nn k) (hr_nn k)) hsumm_seq']
            _ = ENNReal.ofReal (Cψ * (∑' k : ℕ, coef k * (r k) ^ (1 + d))) := by
                rw [← ENNReal.ofReal_mul hCψ_nn']
  have hdyad := tsum_dyadic_rpow_mul_rpow_le (a := a) (L := L) (d := d)
    hapos hLpos hd0 hd1
  have hdyad' : (∑' k : ℕ, coef k * (r k) ^ (1 + d)) ≤
      zeroDyadicConst d * a ^ (-1 + 2 * d) := by
    simpa only [coef, r] using hdyad
  have hmid :
      (∫⁻ z : Phase, ENNReal.ofReal (rwgt z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ∂μ) ≤
      ENNReal.ofReal ((10 * Mρ * (1 + spatialShellConstant d)) *
        (zeroDyadicConst d * a ^ (-1 + 2 * d))) := by
    refine hstep2.trans (htsum_le.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left hdyad' hCψ_nn
  -- compare `a^(-1+2d)` with `R^d a^(-1+d)`
  have hpow_le : a ^ (-1 + 2 * d) ≤ R ^ d * a ^ (-1 + d) := by
    have h1 : a ^ (-1 + 2 * d) = a ^ d * a ^ (-1 + d) := by
      rw [← Real.rpow_add hapos]
      congr 1
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hapos.le haR hd0)
      (Real.rpow_nonneg hapos.le _)
  refine (hstep1.trans hmid).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hzd_nn : 0 ≤ zeroDyadicConst d := zeroDyadicConst_nonneg hd0 hd1
  have hCY_nn : 0 ≤ 10 * Mρ * (1 + spatialShellConstant d) * zeroDyadicConst d := by
    positivity
  calc (10 * Mρ * (1 + spatialShellConstant d)) *
        (zeroDyadicConst d * a ^ (-1 + 2 * d))
      = (10 * Mρ * (1 + spatialShellConstant d) * zeroDyadicConst d) *
          a ^ (-1 + 2 * d) := by ring
    _ ≤ (10 * Mρ * (1 + spatialShellConstant d) * zeroDyadicConst d) *
          (R ^ d * a ^ (-1 + d)) :=
        mul_le_mul_of_nonneg_left hpow_le hCY_nn
    _ = (10 * Mρ * (1 + spatialShellConstant d) * zeroDyadicConst d) *
          ((signRstar row N) ^ (row.d : ℝ) * (signA row N) ^ (-1 + (row.d : ℝ))) := by
        rw [hd, ha, hR]

lemma m7zz_eventually_signRstar_lt_half_local (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, signRstar row N < 1 / 2 := by
  have hRpos : 0 < (row.Rstar : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hcomp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(row.Rstar : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hRpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcomp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
  simpa [signRstar, lengthScale] using hN

/-- **Weighted `m1` fibre estimate at zero offset**, in the exact shape of
`FiberWeightedBoundZero`.  No `m7rf_S5FiberInput` is assumed: at `u = 0` the
`k_3` term vanishes and `m7rf_fiberGoodK` is bounded by the spatial radial weight. -/
theorem m7zz_fiber_weighted_zero_bound_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T →
        ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n s N i j 0 Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j 0 Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + 0) ^ (-1 + (row.d : ℝ))) := by
  classical
  obtain ⟨Mρ, hMρ0, hMρ⟩ :=
    densityPackage_spatialDensity_uniform_bound hf.toBaseProfile.toC2
  let C0 : ℝ :=
    10 * Mρ * (1 + spatialShellConstant (row.d : ℝ)) * zeroDyadicConst (row.d : ℝ)
  have hC0 : 0 ≤ C0 := by
    have hd0 : 0 ≤ (row.d : ℝ) := predictionRow_d_nonneg hrow
    have hd1 : (row.d : ℝ) < 1 / 2 := predictionRow_d_lt_half hrow
    have hCsp : 0 ≤ spatialShellConstant (row.d : ℝ) :=
      spatialShellConstant_nonneg hd0 hd1
    have hzd : 0 ≤ zeroDyadicConst (row.d : ℝ) := zeroDyadicConst_nonneg hd0 hd1
    dsimp only [C0]
    positivity
  intro η hη
  refine ⟨C0, hC0, ?_⟩
  filter_upwards [m7zz_eventually_signRstar_lt_half_local row hrow] with N hRlt
  intro flow n s i j hij hN hs Z ζ
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hMρ_s : ∀ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ≤ Mρ := by
    intro x
    have h := hMρ s hsprof x
    have hpos : 0 ≤ spatialDensity f s x :=
      (densityPackage_spatialDensity_pos hf.toBaseProfile.toC2 hsprof x).le
    rw [abs_of_nonneg hpos] at h
    simpa [spatialDensity] using h
  have hL1 : 2 * signRstar row N < 1 := by linarith
  have hlin := m7zz_lintegral_fiberGoodK_zero_mul_kernel_le (hf := hf) (χ := χ) (row := row)
    (hrow := hrow) (hα := hα) (hαd := hαd) (flow := flow) (n := n) (s := s) (N := N)
    (i := i) (j := j) (hMρ0 := hMρ0) (hMρ := hMρ_s)
    (hij := hij) (hN := hN) (hs := hs) (Z := Z) (ζ := ζ) (hL1 := hL1)
  let F : Phase → ℝ := fun z =>
    m7rf_fiberGoodK α χ row flow n s N i j 0 Z z * ‖rieszKernel α (position z - ζ)‖
  have hFnn : ∀ z : Phase, 0 ≤ F z := by
    intro z
    dsimp only [F]
    exact mul_nonneg (m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (u := 0) (Z := Z) (z := z) hN le_rfl) (norm_nonneg _)
  have hFmeas : Measurable F := by
    dsimp only [F]
    have hgoodK : Measurable (m7rf_fiberGoodK α χ row flow n s N i j 0 Z) :=
      m7zz_measurable_fiberGoodK_zero hij hsprof hN (oneRow_good_measurableSet 1 hα hf.toBaseProfile.toC2 hχ row hrow flow hs N) Z
    have hK : Measurable (fun z : Phase =>
        ‖rieszKernel α (position z - ζ)‖) := by
      have hpos : Measurable (fun z : Phase => position z - ζ) :=
        measurable_fst.sub measurable_const
      exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm
    exact hgoodK.mul hK
  have hNη1 : (1 : ℝ) ≤ (N : ℝ) ^ η := one_le_natCast_rpow hN hη
  have hRpow_nn : 0 ≤ (signRstar row N) ^ (row.d : ℝ) :=
    Real.rpow_nonneg (signRstar_pos row hN).le _
  have hAnonneg : 0 ≤ (signA row N + 0) ^ (-1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (by linarith [signA_pos row hN]) _
  have hfac_nn : 0 ≤
      (signRstar row N) ^ (row.d : ℝ) * (signA row N + 0) ^ (-1 + (row.d : ℝ)) :=
    mul_nonneg hRpow_nn hAnonneg
  have hbound_lin : (∫⁻ z : Phase, ENNReal.ofReal (F z) ∂(oneParticleMeasure (f s))) ≤
      ENNReal.ofReal (C0 * (N : ℝ) ^ η *
        ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + 0) ^ (-1 + (row.d : ℝ)))) := by
    have hLHS : (∫⁻ z : Phase, ENNReal.ofReal (F z) ∂(oneParticleMeasure (f s))) =
        ∫⁻ z : Phase,
          ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j 0 Z z *
            ‖rieszKernel α (position z - ζ)‖) ∂(oneParticleMeasure (f s)) := rfl
    rw [hLHS]
    refine hlin.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlin_eq : (10 * Mρ * (1 + spatialShellConstant (row.d : ℝ)) *
        zeroDyadicConst (row.d : ℝ)) *
          ((signRstar row N) ^ (row.d : ℝ) *
            (signA row N) ^ (-1 + (row.d : ℝ))) =
        C0 * ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + 0) ^ (-1 + (row.d : ℝ))) := by
      dsimp only [C0]
      simp only [add_zero]
    rw [hlin_eq]
    have := mul_le_mul_of_nonneg_left hNη1
      (mul_nonneg hC0 hfac_nn)
    calc C0 * ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + 0) ^ (-1 + (row.d : ℝ)))
        = C0 * ((signRstar row N) ^ (row.d : ℝ) *
            (signA row N + 0) ^ (-1 + (row.d : ℝ))) * 1 := by ring
      _ ≤ C0 * ((signRstar row N) ^ (row.d : ℝ) *
            (signA row N + 0) ^ (-1 + (row.d : ℝ))) * (N : ℝ) ^ η :=
          mul_le_mul_of_nonneg_left hNη1 (mul_nonneg hC0 hfac_nn)
      _ = C0 * (N : ℝ) ^ η * ((signRstar row N) ^ (row.d : ℝ) *
            (signA row N + 0) ^ (-1 + (row.d : ℝ))) := by ring
  have hFfin : HasFiniteIntegral F (oneParticleMeasure (f s)) := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hFnn)]
    exact lt_of_le_of_lt hbound_lin ENNReal.ofReal_lt_top
  have hFint : Integrable F (oneParticleMeasure (f s)) :=
    ⟨hFmeas.aestronglyMeasurable, hFfin⟩
  refine ⟨hFint, ?_⟩
  have hRHSnn : 0 ≤ C0 * (N : ℝ) ^ η *
      ((signRstar row N) ^ (row.d : ℝ) *
        (signA row N + 0) ^ (-1 + (row.d : ℝ))) := by
    have hNη_nn : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) η
    positivity
  have hof := ofReal_integral_eq_lintegral_ofReal hFint (Eventually.of_forall hFnn)
  have hreal : ENNReal.ofReal (∫ z : Phase, F z ∂(oneParticleMeasure (f s))) ≤
      ENNReal.ofReal (C0 * (N : ℝ) ^ η *
        ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + 0) ^ (-1 + (row.d : ℝ)))) := by
    rw [hof]
    exact hbound_lin
  exact (ENNReal.ofReal_le_ofReal_iff hRHSnn).mp hreal

end RieszChaos.ProofsB.S11.Adapters
