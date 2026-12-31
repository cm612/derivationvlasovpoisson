module

public import RieszChaos.ProofsB.Cut.SourceWeightedKernel

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped ENNReal Topology

set_option maxHeartbeats 650000 in
/-- The polynomial-symbol regime also has the source norm required by E8source. -/
theorem cut_source_polynomial (D : CutTrial) (hb : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {b : ℝ → Phase → Pos}
    (hbpoly : UniformPolynomialSymbolBounds D.T b) (haeq : ∀ N, D.a N = b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      let Q := pairKernelAverage (N := N) (cut_Q D N s)
      MemLp Q 2 (productLaw (D.F N) s N) ∧
      eLpNorm Q 2 (productLaw (D.F N) s N) ≤ ENNReal.ofReal (C * (N : ℝ)^((49:ℝ)/100)) := by
  obtain ⟨k,L,hL,hLb⟩ := hbpoly.bound 0
  obtain ⟨C,hC,hweight⟩ := cut_source_polynomial_weight hb (2*k)
  obtain ⟨G₂,hG₂,hGi⟩ := cut_repeat_sym_mark_moment hb (2*k)
  let g := fun z => japaneseBracket z ^ k
  let W := cut_chart_weight C
  let c := (∫⁻ v : Pos, W v).toReal
  let G := Real.sqrt G₂
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hg₁ (z : Phase) : 1 ≤ g z := one_le_pow₀ (pr_jb_one_le z)
  have hg₀ (z : Phase) : 0 ≤ g z := zero_le_one.trans (hg₁ z)
  have hgEq (z : Phase) : g z ^ 2 = japaneseBracket z ^ (2*k) := by
    dsimp [g]
    rw [← pow_mul, mul_comm k]
  have hw : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := (ENNReal.ofReal_toReal hwf.ne).ge
  let d := (D.row.d : ℝ)
  let A := 2*L * Real.sqrt ((4 * Real.pi / (1 - 2*d)) * c)
  let B := 2*L * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * c
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨A*G+7*B*G, by positivity, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with N hR hN
  intro s hs Q
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hs' := profileTimeInterval_subset hs
  have ha : Measurable (D.a N s) := by
    rw [haeq]
    exact (hbpoly.smooth s hs').continuous.measurable
  have hMa (z w : Phase) : ‖D.a N s z - D.a N s w‖ ≤ (2*L) * g z * g w := by
    rw [haeq]
    have hLz := hLb s hs' z
    have hLw := hLb s hs' w
    rw [norm_iteratedFDeriv_zero] at hLz hLw
    refine (norm_sub_le _ _).trans ((add_le_add hLz hLw).trans ?_)
    change L * g z + L * g w ≤ _
    have hz : g z ≤ g z * g w := le_mul_of_one_le_right (hg₀ z) (hg₁ w)
    have hw : g w ≤ g z * g w := le_mul_of_one_le_left (hg₀ w) (hg₁ z)
    calc
      _ ≤ L * (g z * g w) + L * (g z * g w) :=
        add_le_add (mul_le_mul_of_nonneg_left hz hL) (mul_le_mul_of_nonneg_left hw hL)
      _ = _ := by ring
  have h2R : 2 * signRstar D.row N ≤ 1 := by linarith [show signRstar D.row N ≤ 1/2 from hR]
  have hdens (z : Phase) : 0 ≤ D.F N s z := by rw [hF]; exact (hb.positive s hs' z).le
  have hd (z : Phase) : ENNReal.ofReal (D.F N s z * g z ^ 2) ≤ W (velocity z) := by
    rw [hF, hgEq]
    exact hweight s hs' z
  have hgi : Integrable (fun z => g z ^ 2) μ := by
    unfold μ
    simp_rw [hF, hgEq]
    exact cut_repeat_sym_mark_integrable hb hs' (2*k)
  have hg₂ : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hgi
  have hGn : eLpNorm g 2 μ ≤ ENNReal.ofReal G := by
    refine indc_eLpNorm_two_le μ g hG hg.aestronglyMeasurable ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold μ G
    simp_rw [hF, hgEq]
    rw [Real.sq_sqrt hG₂]
    exact hGi s hs'
  obtain ⟨hQ,hrow,hQ₂,hQA,hJ₂,hJB⟩ := cut_source_weighted_kernel D N s hN hs h2R hg hg₁ hw
    hdens hd (show 0 ≤ 2*L by positivity) hc hG hci ha hMa hg₂ hGn
  have hA₁ : 0 ≤ A * signA D.row N ^ (-1/2+d) * G :=
    mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (signA_pos D.row hN).le _)) hG
  have hB₁ : 0 ≤ B * signRstar D.row N ^ (1+d) * G :=
    mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (signRstar_pos D.row hN).le _)) hG
  obtain ⟨hM₂,hM₂b⟩ := cut_source_pair_of_raw_norms (μ := μ) (cut_source_kernel_symm D N s)
    hQ hrow hQ₂ hA₁ hB₁ hQA hJ₂ hJB hN
  rw [productLaw_eq_pi]
  refine ⟨hM₂,hM₂b.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  obtain ⟨hR₁,ha₁⟩ := cut_source_scale D.row D.hrow hN
  have hR₂ := mul_le_mul_of_nonneg_left hR₁ (show 0 ≤ 7*B*G by positivity)
  have ha₂ := mul_le_mul_of_nonneg_left ha₁ (mul_nonneg hA hG)
  change A * signA D.row N ^ (-1/2+d) * G + 7 * (N : ℝ) *
    (B * signRstar D.row N ^ (1+d) * G) ≤ _
  linarith [hR₂,ha₂]

end RieszChaos.ProofsB
