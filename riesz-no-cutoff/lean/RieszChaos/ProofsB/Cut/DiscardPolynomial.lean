module

public import RieszChaos.ProofsB.Cut.DiscardAssembly
public import RieszChaos.ProofsB.Cut.DiscardSymbolWeight
public import RieszChaos.ProofsB.Cut.DiscardWeightedRadial
public import RieszChaos.ProofsB.Cut.DiscardPolynomialMean

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped ENNReal Topology

set_option maxHeartbeats 650000 in
/-- The polynomial-symbol regime supplies the discard bounds by
integrating the polynomial weights against the fixed Schwartz law. -/
theorem cut_discard_polynomial (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {b : ℝ → Phase → Pos}
    (hb : UniformPolynomialSymbolBounds D.T b) (ha : ∀ N, D.a N = b) :
    cut_discard_at D := by
  apply cut_discard_at_of_inputs
  intro η hη
  obtain ⟨k,M,S,hM,hS,hSymbol⟩ := cut_discard_symbol_weight hb
  obtain ⟨C,hC,hweight⟩ := cut_source_polynomial_weight hf k
  obtain ⟨G₂,hG₂,hGi⟩ := cut_repeat_sym_mark_moment hf (2*k)
  obtain ⟨E,hE,hMean⟩ := cut_discard_polynomial_mean D hf hF hb ha
  let g := fun z => japaneseBracket z ^ k
  let W := cut_chart_weight C
  let c := (∫⁻ v : Pos, W v).toReal
  let G := Real.sqrt G₂
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hg₀ (z : Phase) : 0 ≤ g z := pow_nonneg (japaneseBracket_pos z).le _
  have hgEq (z : Phase) : g z ^ 2 = japaneseBracket z ^ (2*k) := by
    dsimp [g]
    rw [← pow_mul, mul_comm k]
  have hW : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := (ENNReal.ofReal_toReal hwf.ne).ge
  let d := (D.row.d : ℝ)
  let A := 2*M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * c
  let B := 4*S * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C * (32 * Real.pi / 3)
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hrw : (D.row.w : ℝ) ≤ (D.row.Rstar : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  let D₀ := 2*A*G+B*G+E
  refine ⟨D₀,by unfold D₀; positivity,?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with N hR hN
  intro s hs
  let μ := vlasovMeasure (D.F N) s
  let R := signRstar D.row N
  let a := signA D.row N
  let w := signW D.row N
  let K := D₀ * (N : ℝ)^η
  let P := cut_discard_outer D N s
  let Q := cut_discard_short D N s
  let V := cut_discard_slow D N s
  let J := fun z => ∫ v, P z v ∂μ
  let m := ∫ z, J z ∂μ
  let J₀ := fun z => J z - m
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hDK : D₀ ≤ K := le_mul_of_one_le_right hD₀ (Real.one_le_rpow hN' hη.le)
  have hAG : 0 ≤ A*G := mul_nonneg hA hG
  have hBG : 0 ≤ B*G := mul_nonneg hB hG
  have hAK : 2*A*G ≤ K := by dsimp [D₀] at hDK; linarith
  have hBK : B*G ≤ K := by dsimp [D₀] at hDK; linarith
  have hEK : E ≤ K := by dsimp [D₀] at hDK; linarith
  have hAₖ : A*G ≤ K := by linarith
  have hmeas : Measurable (D.a N s) := by rw [ha]; exact (hb.smooth s hs').continuous.measurable
  have hMa (z v : Phase) : ‖D.a N s z - D.a N s v‖ ≤ 2*M*g z*g v := by
    rw [ha]
    exact (hSymbol s hs' z v).2.1
  have hLip (z v : Phase) : ‖D.a N s z - D.a N s v‖ ≤ S*g z*g v *
      (‖position z-position v‖ + ‖velocity z-velocity v‖) := by
    rw [ha]
    exact (hSymbol s hs' z v).2.2
  have hf₀ (z : Phase) : 0 ≤ D.F N s z := by rw [hF]; exact (hf.positive s hs' z).le
  have hd (z : Phase) : ENNReal.ofReal (D.F N s z * g z) ≤ W (velocity z) := by
    rw [hF]
    exact hweight s hs' z
  have hgi : Integrable (fun z => g z ^ 2) μ := by
    unfold μ
    simp_rw [hF,hgEq]
    exact cut_repeat_sym_mark_integrable hf hs' (2*k)
  have hg₂ : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hgi
  have hGn : eLpNorm g 2 μ ≤ ENNReal.ofReal G := by
    refine indc_eLpNorm_two_le μ g hG hg.aestronglyMeasurable ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold μ G
    simp_rw [hF,hgEq]
    rw [Real.sq_sqrt hG₂]
    exact hGi s hs'
  have h2R : 2*R ≤ 1 := by linarith [show R ≤ 1/2 from hR]
  have h2a : 2*a ≤ 1 :=
    (mul_le_mul_of_nonneg_left (signA_le_signRstar D.hrow hN) (by norm_num)).trans h2R
  have hRw : R ≤ w := by
    change (N : ℝ)^(-(D.row.Rstar:ℝ)) ≤ (N : ℝ)^(-(D.row.w:ℝ))
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have ha₀ := (signA_pos D.row hN).le
  have hR₀ := (signRstar_pos D.row hN).le
  have hw₀ : 0 ≤ w := (lengthScale_pos _ hN).le
  have hQ : Measurable (Function.uncurry Q) := cut_discard_kernel_meas D N s hmeas (signA_pos D.row hN)
  have hP : Measurable (Function.uncurry P) := cut_discard_kernel_meas D N s hmeas (signRstar_pos D.row hN)
  have hV : Measurable (Function.uncurry V) := cut_discard_slow_meas D N s hN hmeas
  have hQr (z : Phase) : (∫⁻ v, ENNReal.ofReal |Q z v| ∂μ) ≤ ENNReal.ofReal ((A*a^(1+d))*g z) :=
    cut_discard_short_weighted_row D N s hN hs hg hW (signA_pos D.row hN) h2a hf₀ hd
      (show 0 ≤ 2*M by positivity) hc hg₀ hci hMa z
  have hPr (z : Phase) : (∫⁻ v, ENNReal.ofReal |P z v| ∂μ) ≤ ENNReal.ofReal ((A*R^(1+d))*g z) :=
    cut_discard_short_weighted_row D N s hN hs hg hW (signRstar_pos D.row hN) h2R hf₀ hd
      (show 0 ≤ 2*M by positivity) hc hg₀ hci hMa z
  have hVr (z : Phase) : (∫⁻ v, ENNReal.ofReal |V z v| ∂μ) ≤ ENNReal.ofReal ((B*R^(1+d)*w^4)*g z) :=
    cut_discard_slow_weighted_row D N s hN hs hg hW h2R hRw hf₀ hd hS hC hg₀
      (cut_chart_weight_bound hC) hLip z
  obtain ⟨hQI,hQB,_,_,_,_⟩ := cut_discard_weighted_first hQ hg₀ (by positivity) hG hg₂ hGn hQr
  obtain ⟨hVI,hVB,_,_,_,_⟩ := cut_discard_weighted_first hV hg₀ (by positivity) hG hg₂ hGn hVr
  obtain ⟨_,_,hJm,hJ₂,hJz,hJb⟩ := cut_discard_weighted_first hP hg₀ (by positivity) hG hg₂ hGn hPr
  refine ⟨hJm,hJ₂,hJz, ?_, ?_, hQ,hQI, ?_, hV,hVI, ?_⟩
  · refine hJb.trans ?_
    change (2*(A*R^(1+d)*G))^2 ≤ (K*R^(1+d))^2
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = 2*A*G * R^(1+d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAK (Real.rpow_nonneg hR₀ _)
  · exact (hMean N hN s hs h2R).trans (mul_le_mul_of_nonneg_right hEK (sq_nonneg _))
  · refine hQB.trans ?_
    change A*a^(1+d)*G ≤ K*a^(1+d)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hAₖ (Real.rpow_nonneg ha₀ _)
  · refine hVB.trans ?_
    change B*R^(1+d)*w^4*G ≤ K*R^(1+d)*w^4
    calc
      _ = (B*G)*R^(1+d)*w^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBK (Real.rpow_nonneg hR₀ _)) (by positivity)

end RieszChaos.ProofsB
