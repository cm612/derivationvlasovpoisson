module

public import RieszChaos.ProofsB.Cut.SourceBounded

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem cut_source_pair_of_raw_norms {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} (hS : ∀ z w, Q z w = Q w z)
    (hQ : Measurable (Function.uncurry Q)) (hrow : ∀ z, Integrable (Q z) μ)
    (hQ₂ : MemLp (Function.uncurry Q) 2 (μ.prod μ))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hQA : eLpNorm (Function.uncurry Q) 2 (μ.prod μ) ≤ ENNReal.ofReal A)
    (hJ₂ : MemLp (fun z => ∫ w, Q z w ∂μ) 2 μ)
    (hJB : eLpNorm (fun z => ∫ w, Q z w ∂μ) 2 μ ≤ ENNReal.ofReal B)
    {N : ℕ} (hN : 1 ≤ N) :
    MemLp (pairKernelAverage (N := N) Q) 2 (Measure.pi fun _ : Fin N => μ) ∧
    eLpNorm (pairKernelAverage (N := N) Q) 2 (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (A + 7 * (N : ℝ) * B) := by
  let J := fun z => ∫ w, Q z w ∂μ
  let m := ∫ z, J z ∂μ
  let q := separatelyCentredKernel μ Q
  have hm : |m| ≤ B := cut_source_mean_bound hJ₂ hB hJB
  obtain ⟨hq,hq₂,hqR,hqL,hqn⟩ := cut_source_center hS hQ hrow hQ₂ hJ₂
  have hqA : eLpNorm (Function.uncurry q) 2 (μ.prod μ) ≤ ENNReal.ofReal (A+3*B) := calc
    _ ≤ _ := hqn
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B :=
      add_le_add (add_le_add (add_le_add hQA hJB) hJB) (ENNReal.ofReal_le_ofReal hm)
    _ = _ := by
      rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (by positivity) hB,
        ← ENNReal.ofReal_add (by positivity) hB]
      congr 1
      ring
  have hJ₀ : eLpNorm (fun z => J z - m) 2 μ ≤ ENNReal.ofReal (2*B) := calc
    _ ≤ eLpNorm J 2 μ + eLpNorm (fun _ : Phase => m) 2 μ := eLpNorm_sub_le (by norm_num)
    _ = eLpNorm J 2 μ + ENNReal.ofReal |m| := by
      rw [eLpNorm_const m (by norm_num) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
        Real.eNorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add hJB (ENNReal.ofReal_le_ofReal hm)
    _ = _ := by rw [← ENNReal.ofReal_add hB hB, two_mul]
  obtain ⟨hMem,hNorm⟩ :=
    cut_source_pair_L2 (N := N) hS hN (show 0 ≤ A+3*B by positivity)
      (show 0 ≤ 2*B by positivity) hq
      ((memLp_two_iff_integrable_sq hq₂.aestronglyMeasurable).1 hq₂) hqL hqR
      (cut_source_square_bound hq₂ (by positivity) hqA)
      ⟨hJ₂.sub (memLp_const m), hJ₀, hm.trans (by linarith)⟩
  refine ⟨hMem,hNorm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNB : B ≤ (N : ℝ) * B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN₁ hB
  linarith

/-- The ordinary score satisfies the source estimate with constants
independent of the number and time of the sampled marks. -/
theorem cut_source_score (D : CutTrial) (hD : cut_is_score D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      let Q := pairKernelAverage (N := N) (cut_Q D N s)
      MemLp Q 2 (productLaw (D.F N) s N) ∧
      eLpNorm Q 2 (productLaw (D.F N) s N) ≤ ENNReal.ofReal (C * (N : ℝ)^((49:ℝ)/100)) := by
  have hbase := hD.1.toBaseProfile
  obtain ⟨L,hL,hLb⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨C,hC,hweight⟩ := cut_chart_ordinary_weight D hbase hD.2.1
  let W := cut_chart_weight C
  let c := (∫⁻ v : Pos, W v).toReal
  have hw : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := by
    rw [show ENNReal.ofReal c = ∫⁻ v : Pos, W v from ENNReal.ofReal_toReal hwf.ne]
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
  refine ⟨A+7*B, by positivity, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with N hR hN
  intro s hs Q
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hs' := profileTimeInterval_subset hs
  have ha : Measurable (D.a N s) := by
    have hh := (cut_triple_symbol_continuous D N hN).comp
      ((continuous_const : Continuous (fun _ : Phase => s)).prodMk continuous_id)
    change Continuous (D.a N (flowClamp D.T s)) at hh
    rw [flowClamp_eq_of_mem hs'] at hh
    exact hh.measurable
  have hM (z w : Phase) : ‖D.a N s z - D.a N s w‖ ≤ 2*L := by
    rw [hD.2.2 N]
    exact (norm_sub_le _ _).trans (by linarith [hLb s hs' z, hLb s hs' w])
  have h2R : 2 * signRstar D.row N ≤ 1 := by linarith [show signRstar D.row N ≤ 1/2 from hR]
  obtain ⟨hQ,hrow,hQ₂,hQA,hJ₂,hJB⟩ := cut_source_bounded D N s hN hs h2R hw
    (hweight N s hs) (show 0 ≤ 2*L by positivity) hc hci ha hM
  have hA₁ : 0 ≤ A * signA D.row N ^ (-1/2+d) :=
    mul_nonneg hA (Real.rpow_nonneg (signA_pos D.row hN).le _)
  have hB₁ : 0 ≤ B * signRstar D.row N ^ (1+d) :=
    mul_nonneg hB (Real.rpow_nonneg (signRstar_pos D.row hN).le _)
  obtain ⟨hM₂,hM₂b⟩ := cut_source_pair_of_raw_norms (μ := μ) (cut_source_kernel_symm D N s)
    hQ hrow hQ₂ hA₁ hB₁ hQA hJ₂ hJB hN
  rw [productLaw_eq_pi]
  refine ⟨hM₂,hM₂b.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  obtain ⟨hR₁,ha₁⟩ := cut_source_scale D.row D.hrow hN
  have hR₂ := mul_le_mul_of_nonneg_left hR₁ (show 0 ≤ 7*B by positivity)
  have ha₂ := mul_le_mul_of_nonneg_left ha₁ hA
  change A * signA D.row N ^ (-1/2+d) + 7 * (N : ℝ) *
    (B * signRstar D.row N ^ (1+d)) ≤ _
  linarith [hR₂,ha₂]

end RieszChaos.ProofsB
