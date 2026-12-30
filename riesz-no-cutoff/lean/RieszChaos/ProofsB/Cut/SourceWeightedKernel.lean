module

public import RieszChaos.ProofsB.Cut.SourceWeightedMoment
public import RieszChaos.ProofsB.Cut.SourceScore

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- A phase-weighted symbol bound yields the same source powers as a
bounded symbol when the sampling law absorbs the square of the weight. -/
theorem cut_source_weighted_kernel (D : CutTrial) (N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (hR₁ : 2 * signRstar D.row N ≤ 1)
    {g : Phase → ℝ} (hg : Measurable g) (hg₁ : ∀ z, 1 ≤ g z)
    {W : Pos → ℝ≥0∞} (hW : Measurable W)
    (hf₀ : ∀ z, 0 ≤ D.F N s z)
    (hd : ∀ z, ENNReal.ofReal (D.F N s z * g z ^ 2) ≤ W (velocity z))
    {M C G : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C)
    (ha : Measurable (D.a N s))
    (hMa : ∀ z w, ‖D.a N s z - D.a N s w‖ ≤ M * g z * g w)
    (hg₂ : MemLp g 2 (vlasovMeasure (D.F N) s))
    (hGn : eLpNorm g 2 (vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal G) :
    let μ := vlasovMeasure (D.F N) s
    let d := (D.row.d : ℝ)
    let Q := cut_Q D N s
    let J := fun z => ∫ w, Q z w ∂μ
    let A := M * Real.sqrt ((4 * Real.pi / (1 - 2*d)) * C)
    let B := M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C
    Measurable (Function.uncurry Q) ∧ (∀ z, Integrable (Q z) μ) ∧
    MemLp (Function.uncurry Q) 2 (μ.prod μ) ∧
    eLpNorm (Function.uncurry Q) 2 (μ.prod μ) ≤ ENNReal.ofReal ((A * signA D.row N ^ (-1/2+d)) * G) ∧
    MemLp J 2 μ ∧ eLpNorm J 2 μ ≤ ENNReal.ofReal ((B * signRstar D.row N ^ (1+d)) * G) := by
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
  have hRad : Measurable Rad := cut_discard_radial_meas R d
  have hU : Measurable U := hRad.indicator hE
  have hA : 0 ≤ a₂ := by unfold a₂ A; positivity
  have hB : 0 ≤ b₁ := by unfold b₁ B; positivity
  have hQ := cut_source_kernel_meas D N s hN ha
  have hf := D.meas N hN s (profileTimeInterval_subset hs)
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hgn (z : Phase) : 0 ≤ g z := zero_le_one.trans (hg₁ z)
  have hp (z w : Phase) : ENNReal.ofReal |Q z w| ≤
      ENNReal.ofReal (M * g z * g w) * U (position z - position w) :=
    cut_source_kernel_radial D N s z w hN hR₁ (hMa z w)
  have hdom (z : Phase) : ENNReal.ofReal (D.F N s z * g z) ≤ W (velocity z) := by
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hf₀ z))).trans (hd z)
    nlinarith [mul_nonneg (hgn z) (sub_nonneg.mpr (hg₁ z))]
  have hfun (z : Phase) (U' : Pos → ℝ≥0∞) (hmU : Measurable U')
      (g' : Phase → ℝ) (hmg' : Measurable g')
      (hd' : ∀ z, ENNReal.ofReal (D.F N s z * g' z) ≤ W (velocity z)) :
      (∫⁻ w, ENNReal.ofReal (g' w) * U' (position z - position w) ∂μ) ≤
        (∫⁻ x : Pos, U' x) * ENNReal.ofReal C := by
    have h := cut_source_weighted_row hf hf₀ hmg' hW hmU (V := fun _ => 1)
      measurable_const hd' z
    refine LE.le.trans ?_ (mul_le_mul' le_rfl hWint)
    simpa only [mul_one] using h
  have hfirst (z : Phase) : (∫⁻ w, ENNReal.ofReal |Q z w| ∂μ) ≤ ENNReal.ofReal (b₁ * g z) := by
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (M*g z) *
          (ENNReal.ofReal (g w) * Rad (position z-position w)) ∂μ := by
        apply lintegral_mono
        intro w
        change ENNReal.ofReal |Q z w| ≤ ENNReal.ofReal (M*g z) *
          (ENNReal.ofReal (g w) * Rad (position z-position w))
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hM (hgn z))]
        exact (hp z w).trans (mul_le_mul' le_rfl (by
          by_cases h : position z-position w ∈ E
          · exact (indicator_of_mem h Rad).le
          · rw [show U (position z-position w) = 0 from indicator_of_notMem h Rad]
            exact zero_le))
      _ = ENNReal.ofReal (M*g z) *
          (∫⁻ w, ENNReal.ofReal (g w) * Rad (position z-position w) ∂μ) :=
        lintegral_const_mul _ (hg.ennreal_ofReal.mul (hRad.comp (measurable_const.sub measurable_fst)))
      _ ≤ ENNReal.ofReal (M*g z) * ((∫⁻ x : Pos, Rad x) * ENNReal.ofReal C) :=
        mul_le_mul' le_rfl (hfun z Rad hRad g hg hdom)
      _ = _ := by
        change ENNReal.ofReal (M*g z) * ((∫⁻ x : Pos, cut_tree_radial R d x) * ENNReal.ofReal C) = _
        rw [cut_tree_radial_integral hRp hd₀, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg hM (hgn z))]
        congr 1
        dsimp [b₁,B]
        ring
  have hsecond (z : Phase) :
      (∫⁻ w, ENNReal.ofReal (Q z w ^ 2) ∂μ) ≤ ENNReal.ofReal (a₂^2 * g z ^ 2) := by
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal ((M*g z)^2) *
          (ENNReal.ofReal (g w ^ 2) * U (position z-position w)^2) ∂μ := by
        apply lintegral_mono
        intro w
        change ENNReal.ofReal (Q z w ^ 2) ≤ ENNReal.ofReal ((M*g z)^2) *
          (ENNReal.ofReal (g w ^ 2) * U (position z-position w)^2)
        rw [← sq_abs (Q z w), ENNReal.ofReal_pow (abs_nonneg _),
          ENNReal.ofReal_pow (mul_nonneg hM (hgn z)), ENNReal.ofReal_pow (hgn w),
          ← mul_assoc, ← mul_pow, ← mul_pow, ← ENNReal.ofReal_mul (mul_nonneg hM (hgn z))]
        exact pow_le_pow_left (hp z w) 2
      _ = ENNReal.ofReal ((M*g z)^2) *
          (∫⁻ w, ENNReal.ofReal (g w ^ 2) * U (position z-position w)^2 ∂μ) :=
        lintegral_const_mul _ ((hg.pow_const 2).ennreal_ofReal.mul
          ((hU.pow_const 2).comp (measurable_const.sub measurable_fst)))
      _ ≤ ENNReal.ofReal ((M*g z)^2) *
          (ENNReal.ofReal ((4 * Real.pi / (1 - 2*d)) * a ^ (-1+2*d)) * ENNReal.ofReal C) :=
        mul_le_mul' le_rfl ((hfun z _ (hU.pow_const 2) _ (hg.pow_const 2) hd).trans
          (mul_le_mul' (cut_source_radial_square hap hab hd₁) le_rfl))
      _ = _ := by
        have he : 0 < 1 - 2*d := by linarith
        have hcoef : 0 ≤ (4 * Real.pi / (1 - 2*d))*C := by positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        dsimp [a₂,A]
        simp only [mul_pow, Real.sq_sqrt hcoef]
        rw [← Real.rpow_mul_natCast hap.le]
        norm_num
        rw [show (-(1/2)+d)*2 = -1+2*d by ring]
        ring
  exact ⟨hQ, cut_source_weighted_moments hQ hg hgn hA hB hG hg₂ hGn hfirst hsecond⟩

end RieszChaos.ProofsB
