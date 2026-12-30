module

public import RieszChaos.ProofsB.Cut.DiscardField
public import RieszChaos.ProofsB.Cut.DiscardWeightedRows

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 650000 in
/-- The constant projection costs the square of the spatial cutoff for
any symbol with a polynomial envelope under the fixed Schwartz law. -/
theorem cut_discard_polynomial_mean (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {b : ℝ → Phase → Pos} (hb : UniformPolynomialSymbolBounds D.T b)
    (ha : ∀ N, D.a N = b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, 2*signRstar D.row N ≤ 1 →
      let μ := vlasovMeasure (D.F N) s
      |∫ z, (∫ w, cut_discard_outer D N s z w ∂μ) ∂μ| ≤ C * signRstar D.row N ^ 2 := by
  obtain ⟨L,hL,hLip⟩ := cut_discard_density_lip hf.toC2
  obtain ⟨k,M,hM,hMb⟩ := hb.bound 0
  obtain ⟨G,hG,hGi⟩ := cut_repeat_sym_mark_moment hf k
  obtain ⟨C,hC,hWeight⟩ := cut_chart_ordinary_weight D hf hF
  let W := cut_chart_weight C
  let Cw := (∫⁻ v : Pos, W v).toReal
  have hW : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hCw : 0 ≤ Cw := ENNReal.toReal_nonneg
  have hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal Cw := (ENNReal.ofReal_toReal hwf.ne).ge
  let S := L * (16 * Real.pi / (3-D.α))
  have hS : 0 ≤ S := by
    have hp : 0 < 3-D.α := by linarith [D.hα.2]
    unfold S
    positivity
  refine ⟨2*(S*M*G),by positivity,?_⟩
  intro N hN s hs hR₁ μ
  let R := signRstar D.row N
  let K := cut_discard_force D.α D.χ R
  let H := fun z w : Phase => ⟪D.a N s z, K (position z-position w)⟫_ℝ
  let g := fun z : Phase => japaneseBracket z ^ k
  let d := (D.row.d : ℝ)
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hα₂ : D.α ≤ 2 := by dsimp [d] at hd₀; linarith [D.hd]
  have hs' := profileTimeInterval_subset hs
  have hR := signRstar_pos D.row hN
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hg₀ (z : Phase) : 0 ≤ g z := pow_nonneg (japaneseBracket_pos z).le _
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hgi : Integrable g μ := by
    unfold μ
    rw [hF]
    exact cut_repeat_sym_mark_integrable hf hs' k
  have hgn : (∫ z, g z ∂μ) ≤ G := by
    unfold μ
    rw [hF]
    exact hGi s hs'
  have hbnd (z : Phase) : ‖D.a N s z‖ ≤ M * g z := by
    rw [ha]
    simpa only [g,norm_iteratedFDeriv_zero] using hMb s hs' z
  have ham : Measurable (D.a N s) := by rw [ha]; exact (hb.smooth s hs').continuous.measurable
  have hKm : Measurable K := cut_discard_force_meas D.hχ D.α hR
  have hHm : Measurable (Function.uncurry H) :=
    (ham.comp measurable_fst).inner (hKm.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hfield (x : Pos) : Integrable (fun w : Phase => K (x-position w)) μ ∧
      ‖∫ w : Phase, K (x-position w) ∂μ‖ ≤ S*R^2 := by
    unfold μ
    rw [hF]
    exact cut_discard_field hf.toC2 D.hα hα₂ hs' D.hχ hR hR₁ hL (hLip s hs') x
  have hrad (z w : Phase) : ENNReal.ofReal |H z w| ≤ ENNReal.ofReal (M*g z) *
      cut_tree_radial R d (position z-position w) := by
    let y := position z-position w
    by_cases hy : y ∈ Metric.ball (0 : Pos) (2*R)
    · have hn : ‖y‖ < 2*R := by simpa only [Metric.mem_ball,dist_zero_right] using hy
      have hk : ‖rieszKernel D.α y‖ ≤ ‖y‖^(-2+d) := by
        by_cases hz : y = 0
        · simp only [hz,rieszKernel_zero,norm_zero]
          exact Real.rpow_nonneg le_rfl _
        · rw [norm_rieszKernel D.α hz]
          exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz)
            (hn.le.trans hR₁) (by dsimp [d]; linarith [D.hd])
      have hχz := div_nonneg (norm_nonneg y) hR.le
      have hk' : ‖K y‖ ≤ ‖y‖^(-2+d) := calc
        _ = ‖D.χ (‖y‖/R)‖ * ‖rieszKernel D.α y‖ := norm_smul _ _
        _ ≤ ‖rieszKernel D.α y‖ := by
          rw [Real.norm_of_nonneg (D.hχ.nonneg hχz)]
          exact mul_le_of_le_one_left (norm_nonneg _) (D.hχ.le_one hχz)
        _ ≤ _ := hk
      unfold cut_tree_radial
      rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (mul_nonneg hM (hg₀ z))]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hbnd z) hk' (norm_nonneg _) (mul_nonneg hM (hg₀ z))))
    · have hn : 2*R ≤ ‖y‖ := le_of_not_gt (by simpa only [Metric.mem_ball,dist_zero_right] using hy)
      have hz : K y = 0 := by
        unfold K cut_discard_force
        rw [D.hχ.eq_zero _ ((le_div_iff₀ hR).2 hn), zero_smul]
      change ENNReal.ofReal |⟪D.a N s z, K y⟫_ℝ| ≤ _
      simp [hz]
  let B := M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * Cw * R^(1+d)
  have hB : 0 ≤ B := by unfold B; positivity
  have hrow (z : Phase) : (∫⁻ w, ENNReal.ofReal |H z w| ∂μ) ≤ ENNReal.ofReal (B * g z) := by
    refine (cut_discard_spatial_row (D.meas N hN s hs') hW (cut_discard_radial_meas R d)
      (hWeight N s hs) z (hrad z)).trans ?_
    rw [cut_tree_radial_integral hR hd₀]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWint)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hM (hg₀ z))]
    congr 1
    dsimp [B]
    ring
  have hGl : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ ENNReal.ofReal G := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg₀)]
    exact ENNReal.ofReal_le_ofReal hgn
  have hp : (∫⁻ p : Phase × Phase, ENNReal.ofReal |H p.1 p.2| ∂(μ.prod μ)) ≤ ENNReal.ofReal (B*G) := calc
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal |H z w| ∂μ ∂μ :=
      lintegral_prod _ hHm.abs.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (B*g z) ∂μ := lintegral_mono hrow
    _ = ENNReal.ofReal B * ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
      simp_rw [ENNReal.ofReal_mul hB]
      exact lintegral_const_mul _ hg.ennreal_ofReal
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hB]
      exact mul_le_mul' le_rfl hGl
  have hHp : Integrable (Function.uncurry H) (μ.prod μ) := by
    refine ⟨hHm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_eq_ofReal_abs,Function.uncurry]
    exact hp.trans_lt ENNReal.ofReal_lt_top
  have hHswap : Integrable (fun p : Phase × Phase => H p.2 p.1) (μ.prod μ) := hHp.swap
  have he (z w : Phase) : cut_discard_outer D N s z w = H z w + H w z := by
    dsimp [H]
    rw [show position w-position z = -(position z-position w) by abel,
      show ∀ y, K (-y) = -K y from cut_discard_force_odd _ _ _, inner_neg_right,
      ← sub_eq_add_neg, ← inner_sub_left]
    unfold cut_discard_outer symbolKernel K cut_discard_force
    rw [real_inner_smul_right]
  have hEq : (∫ z, ∫ w, cut_discard_outer D N s z w ∂μ ∂μ) =
      2 * ∫ z, ∫ w, H z w ∂μ ∂μ := by
    have hprod : Integrable (fun p : Phase × Phase => cut_discard_outer D N s p.1 p.2) (μ.prod μ) := by
      simp_rw [he]
      exact hHp.add hHswap
    rw [← integral_prod _ hprod]
    simp_rw [he]
    have hsum : (∫ p : Phase × Phase, H p.1 p.2 + H p.2 p.1 ∂(μ.prod μ)) =
        (∫ p : Phase × Phase, H p.1 p.2 ∂(μ.prod μ)) +
        ∫ p : Phase × Phase, H p.2 p.1 ∂(μ.prod μ) := integral_add hHp hHswap
    have hl : (∫ p : Phase × Phase, H p.1 p.2 ∂(μ.prod μ)) =
        ∫ z, ∫ w, H z w ∂μ ∂μ := integral_prod _ hHp
    have hr : (∫ p : Phase × Phase, H p.2 p.1 ∂(μ.prod μ)) =
        ∫ z, ∫ w, H z w ∂μ ∂μ := integral_prod_symm _ hHswap
    rw [hsum,hl,hr,two_mul]
  have hHb (z : Phase) : ‖∫ w, H z w ∂μ‖ ≤ S*M*R^2*g z := by
    unfold H
    rw [integral_inner (hfield (position z)).1]
    calc
      _ ≤ ‖D.a N s z‖ * ‖∫ w, K (position z - position w) ∂μ‖ := abs_real_inner_le_norm _ _
      _ ≤ (M*g z) * (S*R^2) :=
        mul_le_mul (hbnd z) (hfield (position z)).2 (norm_nonneg _) (mul_nonneg hM (hg₀ z))
      _ = _ := by ring
  have hHI : Integrable (fun z => ∫ w, H z w ∂μ) μ := hHswap.integral_prod_right
  rw [hEq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∫ z, ‖∫ w, H z w ∂μ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, S*M*R^2*g z ∂μ := integral_mono hHI.norm (hgi.const_mul _) hHb
    _ = S*M*R^2 * ∫ z, g z ∂μ := integral_const_mul _ _
    _ ≤ S*M*R^2*G := mul_le_mul_of_nonneg_left hgn (by positivity)
    _ = _ := by ring

end RieszChaos.ProofsB
