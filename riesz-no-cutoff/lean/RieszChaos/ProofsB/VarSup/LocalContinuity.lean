module

public import RieszChaos.ProofsB.VarSup.LocalFar
public import RieszChaos.ProofsB.VarSup.LocalBounds
public import RieszChaos.ProofsB.VarSup.LocalSpatial

/-! # Norm continuity for the pulled-back generator on a local profile -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal NNReal

set_option maxHeartbeats 200000 in
theorem varSup_near_norm_le {α T L H E S : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : VarSupLocal α T L H E S f) (hα : 2 < α ∧ α < 3) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    {Kc : ENNReal} (hKc : Kc ≠ ⊤) (hcst : ∀ t ∈ profileTimeInterval T, ∀ G : Pos → ENNReal,
      Measurable G → ∫⁻ w, G w.1 ∂(vlasovMeasure f t) ≤ Kc * ∫⁻ y, G y ∂(volume : Measure Pos))
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pulledBackKernel α f Φ t) (Tfam t))
    {TA : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hTA : ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pr_farK α f Φ χ R t) (TA t))
    (hN : pr_tailN α R ≠ ⊤) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ‖Tfam t - TA t‖ ≤ (ENNReal.ofReal B * Kc * pr_tailN α R).toReal := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := hbase.prob
  have hαR : IsRieszExponent α := ⟨by linarith [hα.1], hα.2⟩
  have hfin : ENNReal.ofReal B * Kc * pr_tailN α R ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc) hN
  have he : ∀ x : ℝ, ‖x‖ₑ = ENNReal.ofReal ‖x‖ := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  have hKmP := varSup_pulled_meas hbase hframe ht
  obtain ⟨CR, hCR, hrowCR, hcolCR⟩ := varSup_pulled_bounds hbase hα hframe ht
  have hrowP : ∀ᵐ x ∂(vlasovMeasure f 0), ∫⁻ y, ‖pulledBackKernel α f Φ t x y‖ₑ ∂(vlasovMeasure f 0)
      ≤ ((CR.toNNReal : NNReal) : ENNReal) :=
    ae_of_all _ fun z => (hrowCR z).trans (ENNReal.coe_toNNReal hCR.ne).ge
  have hcolP : ∀ᵐ y ∂(vlasovMeasure f 0), ∫⁻ x, ‖pulledBackKernel α f Φ t x y‖ₑ ∂(vlasovMeasure f 0)
      ≤ ((CR.toNNReal : NNReal) : ENNReal) :=
    ae_of_all _ fun z' => (hcolCR z').trans (ENNReal.coe_toNNReal hCR.ne).ge
  obtain ⟨M, hM0, hM⟩ := varSup_farK_bound hbase hαR hχ hR
  have hintP : ∀ g : Lp ℝ 2 (vlasovMeasure f 0), ∀ᵐ x ∂(vlasovMeasure f 0),
      Integrable (fun y => pulledBackKernel α f Φ t x y * (g : Phase → ℝ) y) (vlasovMeasure f 0) :=
    fun g => pr_schur_integrable_ae hKmP hrowP hcolP g
  have hintF : ∀ g : Lp ℝ 2 (vlasovMeasure f 0), ∀ᵐ x ∂(vlasovMeasure f 0),
      Integrable (fun y => pr_farK α f Φ χ R t x y * (g : Phase → ℝ) y) (vlasovMeasure f 0) :=
    fun g => varSup_farK_integrable hbase hαR hframe hχ hR ht (hM t ht) g
  have hsub := pr_represent_sub (hrep t ht) (hTA t ht) hintP hintF
  have hKmF : Measurable (Function.uncurry (pr_farK α f Φ χ R t)) :=
    (varSup_farK_continuous hbase hαR hframe hχ hR ht).measurable
  have hKmD : Measurable (Function.uncurry (fun x y =>
      pulledBackKernel α f Φ t x y - pr_farK α f Φ χ R t x y)) := hKmP.sub hKmF
  have hrowD : ∀ᵐ x ∂(vlasovMeasure f 0), ∫⁻ y, ‖pulledBackKernel α f Φ t x y -
      pr_farK α f Φ χ R t x y‖ₑ ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal (ENNReal.ofReal B * Kc * pr_tailN α R).toReal :=
    ae_of_all _ fun x => by
      rw [ENNReal.ofReal_toReal hfin]
      simp only [he]
      exact (pr_near_row_col hαR hframe hχ hR hB0 hB hcst ht).1 x
  have hcolD : ∀ᵐ y ∂(vlasovMeasure f 0), ∫⁻ x, ‖pulledBackKernel α f Φ t x y -
      pr_farK α f Φ χ R t x y‖ₑ ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal (ENNReal.ofReal B * Kc * pr_tailN α R).toReal :=
    ae_of_all _ fun y => by
      rw [ENNReal.ofReal_toReal hfin]
      simp only [he]
      exact (pr_near_row_col hαR hframe hχ hR hB0 hB hcst ht).2 y
  exact (pr_norm_of_rep hKmD hsub ENNReal.toReal_nonneg ENNReal.toReal_nonneg hrowD hcolD).trans
    (le_of_eq (Real.sqrt_mul_self ENNReal.toReal_nonneg))

set_option maxHeartbeats 200000 in
/-- The pulled-back operator is norm continuous on the local profile interval. -/
theorem varSup_pulled_continuous {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : VarSupLocal α T L H E S f)
    (hmeas : ∀ t ∈ profileTimeInterval T, Measurable (f t)) (hα : 2 < α ∧ α < 3)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam) :
    ContinuousOn Tfam (profileTimeInterval T) := by
  obtain ⟨χ, hχ⟩ := pr_cutoff_exists
  have hαR : IsRieszExponent α := ⟨by linarith [hα.1], hα.2⟩
  let B := max S 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB (t : ℝ) (ht : t ∈ profileTimeInterval T) (z : Phase) : ‖velocityScore f t z‖ ≤ B :=
    (hbase.score t ht z).trans (le_max_left _ _)
  obtain ⟨Kc, hKcT, hcst⟩ := varSup_phase_spatial hbase hmeas
  have hKc : Kc ≠ ⊤ := hKcT.ne
  intro t0 ht0
  show Tendsto Tfam (𝓝[profileTimeInterval T] t0) (𝓝 (Tfam t0))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hNlim : Tendsto (pr_tailN α) (𝓝[>] 0) (𝓝 0) := pr_tail_tendsto hαR
  have hK0 : Tendsto (fun R => ENNReal.ofReal B * Kc * pr_tailN α R) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal B * Kc * 0)) :=
    ENNReal.Tendsto.const_mul hNlim (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc))
  have hT0 : Tendsto (fun R => (ENNReal.ofReal B * Kc * pr_tailN α R).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hne : ENNReal.ofReal B * Kc * 0 ≠ ⊤ := by simp
    have hz : (ENNReal.ofReal B * Kc * 0).toReal = 0 := by simp
    have h := (ENNReal.tendsto_toReal hne).comp hK0
    rw [hz] at h
    exact h
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R ∧ pr_tailN α R ≠ ⊤ ∧
      (ENNReal.ofReal B * Kc * pr_tailN α R).toReal < ε / 3 := by
    have h1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), pr_tailN α R < 1 :=
      hNlim.eventually (Iio_mem_nhds (by norm_num))
    have h2 := hT0.eventually (Iio_mem_nhds hε3)
    filter_upwards [self_mem_nhdsWithin, h1, h2] with R hR hR1 hR2
    exact ⟨hR, ne_top_of_lt hR1, hR2⟩
  obtain ⟨R, hR0, hRN, hRsmall⟩ := hev.exists
  obtain ⟨TA, hTA⟩ := varSup_farT_exists hbase hαR hframe hχ hR0
  obtain ⟨M, hM0, hM⟩ := varSup_farK_bound hbase hαR hχ hR0
  have hTAt := varSup_farT_tendsto hbase hαR hframe hχ hR0 hTA ht0 hM0 hM
  rw [Metric.tendsto_nhds] at hTAt
  filter_upwards [hTAt (ε / 3) hε3, self_mem_nhdsWithin] with s hs1 hs2
  have hn1 := varSup_near_norm_le hbase hα hframe hχ hR0 hB0 hB hKc hcst hrep hTA hRN hs2
  have hn2 := varSup_near_norm_le hbase hα hframe hχ hR0 hB0 hB hKc hcst hrep hTA hRN ht0
  rw [dist_eq_norm] at hs1 ⊢
  have htri : ‖Tfam s - Tfam t0‖ ≤ ‖Tfam s - TA s‖ + ‖TA s - TA t0‖ + ‖TA t0 - Tfam t0‖ := by
    have e : Tfam s - Tfam t0 = (Tfam s - TA s) + (TA s - TA t0) + (TA t0 - Tfam t0) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  rw [norm_sub_rev (TA t0) (Tfam t0)] at htri
  linarith

end RieszChaos.ProofsB
