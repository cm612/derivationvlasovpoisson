module

public import RieszChaos.ProofsB.Cut.SourceRadial
public import RieszChaos.ProofsB.Cut.DiscardFastRows

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

theorem cut_source_kernel_meas (D : CutTrial) (N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (ha : Measurable (D.a N s)) : Measurable (Function.uncurry (cut_Q D N s)) := by
  have heq : Function.uncurry (cut_Q D N s) =
    (fun p : Phase × Phase => cut_discard_outer D N s p.1 p.2 -
      cut_discard_short D N s p.1 p.2 - cut_discard_slow D N s p.1 p.2) := by
    funext p
    exact cut_discard_cut_Q_eq D N s p.1 p.2
  rw [heq]
  exact ((cut_discard_kernel_meas D N s ha (signRstar_pos D.row hN)).sub
    (cut_discard_kernel_meas D N s ha (signA_pos D.row hN))).sub
    (cut_discard_slow_meas D N s hN ha)

set_option maxHeartbeats 650000 in
/-- The raw source second moment and the first projection bound follow
from a bounded phase symbol and an integrable velocity envelope. -/
theorem cut_source_bounded (D : CutTrial) (N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (hR₁ : 2 * signRstar D.row N ≤ 1)
    {W : Pos → ℝ≥0∞} (hW : Measurable W)
    (hd : ∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C)
    (ha : Measurable (D.a N s)) (hMa : ∀ z w, ‖D.a N s z - D.a N s w‖ ≤ M) :
    let μ := vlasovMeasure (D.F N) s
    let d := (D.row.d : ℝ)
    let Q := cut_Q D N s
    let J := fun z => ∫ w, Q z w ∂μ
    let A := M * Real.sqrt ((4 * Real.pi / (1 - 2*d)) * C)
    let B := M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C
    Measurable (Function.uncurry Q) ∧ (∀ z, Integrable (Q z) μ) ∧
    MemLp (Function.uncurry Q) 2 (μ.prod μ) ∧
    eLpNorm (Function.uncurry Q) 2 (μ.prod μ) ≤ ENNReal.ofReal (A * signA D.row N ^ (-1/2+d)) ∧
    MemLp J 2 μ ∧ eLpNorm J 2 μ ≤ ENNReal.ofReal (B * signRstar D.row N ^ (1+d)) := by
  intro μ d Q J A B
  let a := signA D.row N
  let R := signRstar D.row N
  let Rad := cut_tree_radial R d
  let E : Set Pos := {y | a < ‖y‖}
  let U := E.indicator Rad
  let a₂ := A * a ^ (-1/2+d)
  let b₁ := B * R^(1+d)
  have hap : 0 < a := signA_pos D.row hN
  have hRp : 0 < R := signRstar_pos D.row hN
  have hab : a < 2*R := (signA_le_signRstar D.hrow hN).trans_lt (by linarith)
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hd₁ : d < 1 / 2 := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_norm
  have hU : Measurable U := (cut_discard_radial_meas R d).indicator hE
  have hA : 0 ≤ a₂ := by unfold a₂ A; positivity
  have hB : 0 ≤ b₁ := by unfold b₁ B; positivity
  have hQ := cut_source_kernel_meas D N s hN ha
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hp (z w : Phase) : ENNReal.ofReal |Q z w| ≤ ENNReal.ofReal M * U (position z - position w) :=
    cut_source_kernel_radial D N s z w hN hR₁ (hMa z w)
  have hp₁ (z w : Phase) : ENNReal.ofReal |Q z w| ≤ ENNReal.ofReal M * Rad (position z - position w) := by
    refine (hp z w).trans (mul_le_mul' le_rfl ?_)
    by_cases h : position z - position w ∈ E
    · exact (indicator_of_mem h Rad).le
    · rw [show U (position z - position w) = 0 from indicator_of_notMem h Rad]
      exact zero_le
  have hrow₁ := cut_discard_bounded_row D N s hN hs hW hd hRp hM hC hWint hp₁
  have hrow (z : Phase) : Integrable (Q z) μ ∧ (∫ w, |Q z w| ∂μ) ≤ b₁ :=
    cut_discard_row_abs_integrable (hQ.comp (measurable_const.prodMk measurable_id)) hB (hrow₁ z)
  have hJ : Measurable J := hQ.stronglyMeasurable.integral_prod_right'.measurable
  have hJb : ∀ᵐ z ∂μ, ‖J z‖ ≤ b₁ := ae_of_all _ fun z => by
    rw [show J z = ∫ w, Q z w ∂μ from rfl]
    exact (norm_integral_le_integral_norm (Q z)).trans
      (by simpa only [Real.norm_eq_abs] using (hrow z).2)
  have hJ₂ : MemLp J 2 μ := MemLp.of_bound hJ.aestronglyMeasurable b₁ hJb
  have hJn : eLpNorm J 2 μ ≤ ENNReal.ofReal b₁ := by
    simpa using eLpNorm_le_of_ae_bound (p := 2) hJ.aestronglyMeasurable hJb
  have hsq (z w : Phase) : ENNReal.ofReal (Q z w ^ 2) ≤
      ENNReal.ofReal (M^2) * (U (position z - position w))^2 := by
    rw [← sq_abs (Q z w), ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow hM, ← mul_pow]
    gcongr
    exact hp z w
  have hrow₂ (z : Phase) : (∫⁻ w, ENNReal.ofReal (Q z w ^ 2) ∂μ) ≤ ENNReal.ofReal (a₂^2) := by
    refine (cut_discard_spatial_row (D.meas N hN s (profileTimeInterval_subset hs)) hW
      (hU.pow_const 2) hd z (hsq z)).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' (cut_source_radial_square hap hab hd₁) hWint)).trans_eq ?_
    have he : 0 < 1 - 2*d := by linarith
    have hcoef : 0 ≤ (4 * Real.pi / (1 - 2*d)) * C := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg M)]
    congr 1
    dsimp [a₂,A]
    rw [mul_pow, mul_pow, Real.sq_sqrt hcoef, ← Real.rpow_mul_natCast hap.le]
    norm_num
    rw [show (-(1/2)+d)*2 = -1+2*d by ring]
    ring
  have hprod : (∫⁻ p : Phase × Phase, ENNReal.ofReal (Q p.1 p.2 ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal (a₂^2) := calc
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Q z w ^ 2) ∂μ ∂μ :=
      lintegral_prod _ ((hQ.pow_const 2).ennreal_ofReal).aemeasurable
    _ ≤ ∫⁻ _ : Phase, ENNReal.ofReal (a₂^2) ∂μ := lintegral_mono hrow₂
    _ = _ := by simp
  have hI : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ) := by
    refine ⟨(hQ.pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have he (p : Phase × Phase) : ‖Q p.1 p.2 ^ 2‖ₑ = ENNReal.ofReal (Q p.1 p.2 ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [he]
    exact hprod.trans_lt ENNReal.ofReal_lt_top
  have hQ₂ : MemLp (Function.uncurry Q) 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).2 hI
  exact ⟨hQ, fun z => (hrow z).1, hQ₂,
    indc_eLpNorm_two_le _ _ hA hQ.aestronglyMeasurable hprod, hJ₂,hJn⟩

end RieszChaos.ProofsB
