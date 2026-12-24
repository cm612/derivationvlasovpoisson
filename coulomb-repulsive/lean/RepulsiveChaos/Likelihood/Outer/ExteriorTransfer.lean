module
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Pointwise likelihood-slice transfer, without a first-hitting restriction. -/
theorem outer_likelihood_slice_transfer {δ σ T pad C c H : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : Set (Config N)) (hA : MeasurableSet A) :
    productLaw f 0 N {Z | likelihood δ σ f t Z ≤ H ∧ particleFlow δ σ t Z ∈ A}
      ≤ ENNReal.ofReal (Real.exp H) * productLaw f t N A := by
  have hF := particleFlow_facts (δ:=δ) hN hσ hσ'
  have hD := particleLaw_density (δ:=δ) hN hσ hσ' hf
  have hFm : Measurable (particleFlow (N:=N) δ σ t) :=
    hF.1.comp (measurable_const.prodMk measurable_id)
  have hfpos : ∀ z, 0 < f t z := hf.positive t (stop_padded hf ht)
  have hfm : Measurable (f t) := (reference_slice_smooth hf (stop_padded hf ht)).continuous.measurable
  let A' : Set (Config N) := A ∩ {Z | ENNReal.ofReal (particleDensity δ σ f t Z) ≤
      ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Z i))}
  have hAm : MeasurableSet A' := by
    refine hA.inter (measurableSet_le (ENNReal.measurable_ofReal.comp
      (hD.1.comp (measurable_const.prodMk measurable_id))) ?_)
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
  have hsub : {Z | likelihood δ σ f t Z ≤ H ∧ particleFlow δ σ t Z ∈ A} ⊆
      (particleFlow δ σ t) ⁻¹' A' := by
    intro Z hZ
    refine ⟨hZ.2,?_⟩
    let Y := particleFlow δ σ t Z
    have hfp : 0 < referenceDensity f t Y := Finset.prod_pos fun i _ => hfpos _
    change ENNReal.ofReal (particleDensity δ σ f t Y) ≤
      ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hfpos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    change particleDensity δ σ f t Y ≤ Real.exp H * referenceDensity f t Y
    by_cases hz : Z ∈ goodInitial δ σ
    · have hfd : 0 < particleDensity δ σ f t Y := by
        rw [hD.2.2.2 t Z hz]; exact Finset.prod_pos fun i _ =>
          hf.positive 0 (stop_padded hf ⟨le_rfl,hf.T_pos.le⟩) _
      have hl := hZ.1
      simp only [likelihood,hz,ite_true] at hl
      change Real.log (particleDensity δ σ f t Y) - Real.log (referenceDensity f t Y) ≤ H at hl
      apply (Real.log_le_log_iff hfd (mul_pos (Real.exp_pos _) hfp)).1
      rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne',Real.log_exp]
      linarith
    · have hy : Y ∉ goodInitial δ σ := fun hy => hz ((hF.2.2.2.2.1 t Z).mp hy)
      simp only [particleDensity,hy,ite_false]
      exact (mul_pos (Real.exp_pos _) hfp).le
  have hprod : productLaw f t N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hfm
  calc _ ≤ productLaw f 0 N ((particleFlow δ σ t) ⁻¹' A') := measure_mono hsub
    _ ≤ (particleLaw δ σ f t) A' := Measure.le_map_apply hFm.aemeasurable A'
    _ = ∫⁻ Y in A', ENNReal.ofReal (particleDensity δ σ f t Y) := by
      rw [hD.2.2.1 t,withDensity_apply _ hAm]
    _ ≤ ∫⁻ Y in A, ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i)) := by
      refine (setLIntegral_mono ?_ (fun Y (hY : Y ∈ A') => hY.2)).trans
        (lintegral_mono_set inter_subset_left)
      exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
        ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hprod,withDensity_apply _ hA]



/-- Fubini and Markov for a measurable exceptional subset of deterministic time
and the launch configurations. No hitting-time change of measure is used. -/
theorem outer_exception_length {N : ℕ} (μ : Measure (Config N))
    [IsProbabilityMeasure μ] {T p : ℝ} (hT : 0 ≤ T)
    (D : Set (ℝ × Config N)) (hD : MeasurableSet D)
    (hsub : D ⊆ Icc 0 T ×ˢ (Set.univ : Set (Config N)))
    (hprob : ∀ t ∈ Icc 0 T, μ (Prod.mk t ⁻¹' D) ≤
      ENNReal.ofReal (Real.exp (-2*p))) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      μ Gᶜ ≤ ENNReal.ofReal (T*Real.exp (-p)) ∧
      ∀ Z ∈ G, volume ((fun t => (t,Z)) ⁻¹' D) ≤ ENNReal.ofReal (Real.exp (-p)) := by
  let len := fun Z : Config N => volume ((fun t => (t,Z)) ⁻¹' D)
  have hlen : Measurable len := measurable_measure_prodMk_right hD
  have hlenint : ∫⁻ Z, len Z ∂μ ≤ ENNReal.ofReal (T * Real.exp (-2*p)) := by
    rw [← Measure.prod_apply_symm hD,Measure.prod_apply hD]
    have hb (t : ℝ) : μ (Prod.mk t ⁻¹' D) ≤ (Icc (0:ℝ) T).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-2*p))) t := by
      by_cases ht : t ∈ Icc 0 T
      · rw [indicator_of_mem ht]; exact hprob t ht
      · rw [indicator_of_notMem ht,show Prod.mk t ⁻¹' D = ∅ by
          ext Z; exact iff_false_intro (fun h => ht (hsub h).1), measure_empty]
    refine (lintegral_mono hb).trans_eq ?_
    rw [lintegral_indicator isClosed_Icc.measurableSet,lintegral_const,Measure.restrict_apply_univ,
      Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]
  let F := {Z | ENNReal.ofReal (Real.exp (-p)) < len Z}
  have hF : MeasurableSet F := measurableSet_lt measurable_const hlen
  have hbad : μ F ≤ ENNReal.ofReal (T*Real.exp (-p)) := by
    have he0 : ENNReal.ofReal (Real.exp (-p)) ≠ 0 := by positivity
    calc _ ≤ μ {Z | ENNReal.ofReal (Real.exp (-p)) ≤ len Z} :=
        measure_mono (fun Z hz => (show ENNReal.ofReal (Real.exp (-p)) ≤ len Z from le_of_lt hz))
      _ ≤ (∫⁻ Z, len Z ∂μ) / ENNReal.ofReal (Real.exp (-p)) :=
        meas_ge_le_lintegral_div hlen.aemeasurable he0 ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (T * Real.exp (-2*p)) / ENNReal.ofReal (Real.exp (-p)) :=
        ENNReal.div_le_div_right hlenint _
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _),mul_div_assoc,
          ← Real.exp_sub,show -2*p - -p = -p by ring]
  refine ⟨Fᶜ,hF.compl,by simpa using hbad,?_⟩
  intro Z hZ
  exact le_of_not_gt hZ

end RepulsiveChaos
