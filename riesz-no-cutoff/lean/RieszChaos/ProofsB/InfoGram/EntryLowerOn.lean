module

public import RieszChaos.Proofs.TbGrid3

/-! # Pass a stable local crossing estimate to a whole cube entry -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- The cube-entry step of the tube theorem needs only the actual kernel
lower bound and separation on the two bump supports, not fixed crossing
velocities. This allows the oscillatory velocity slices to vary. -/
theorem infoGram_entry_lower_on (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    {t : ℝ} (ht0 : 0 < t) (htT : t∈profileTimeInterval T)
    {Cψ CE : ℝ} (hCψ0 : 0≤Cψ) (hCE0 : 0≤CE)
    (hCψ : ∀ s∈profileTimeInterval T,∀ z,‖velocityScore f s z‖≤Cψ)
    (hCE : ∀ s∈profileTimeInterval T,∀ x,‖rieszField 2 f s x‖≤CE)
    (hJm : AEStronglyMeasurable (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
    {σ r gain : ℝ} (hr0 : 0 < r)
    {m : ℕ} (hm : 1 ≤ m) {a b : Phase}
    (hGood : ∀ z z' : Phase, dist z a < 1 / (2 * (m : ℝ)) → dist z' b < 1 / (2 * (m : ℝ)) →
      gain ≤ J_kernel (pulledBackKernel 2 f D.Φ) t z z' ∧
      ∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(D.Φ s 0 z).1 - (D.Φ s 0 z').1‖) :
    gain * (∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) * (∫ z, bumpAt m b z ∂(vlasovMeasure f 0))
      ≤ tbEntry D m t a b := by
  have hm0' : 0 < m := hm
  -- the bump region and the bound on the kernel integral there
  set S : Set (Phase × Phase) := ball a (1 / (2 * (m : ℝ))) ×ˢ ball b (1 / (2 * (m : ℝ))) with hS
  set Bnd : ℝ := 2 * Cψ * (16 / r ^ 2) + 2 * Cψ * CE with hBnd
  have hBnd0 : 0 ≤ Bnd :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCψ0) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCψ0) hCE0)
  set M : ℝ := (m : ℝ) ^ 3 * (m : ℝ) ^ 3 * (t * Bnd) with hMdef
  have hJb : ∀ z z' : Phase, dist z a < 1 / (2 * (m : ℝ)) → dist z' b < 1 / (2 * (m : ℝ)) →
      |J_kernel (pulledBackKernel 2 f D.Φ) t z z'| ≤ t * Bnd := by
    intro z z' hz hz'
    obtain ⟨-, hY⟩ := hGood z z' hz hz'
    have hbd : ∀ s ∈ Set.uIoc 0 t, ‖bKernel (pulledBackKernel 2 f D.Φ) s z z'‖ ≤ Bnd := by
      intro s hs
      rw [Set.uIoc_of_le ht0.le] at hs
      have hsI : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
      have hsP : s ∈ profileTimeInterval T := ⟨hsI.1, hsI.2.trans htT.2⟩
      have hYs := hY s hsI
      have hYr : r / 4 ≤ ‖(D.Φ s 0 z).1 - (D.Φ s 0 z').1‖ := by
        have : 0 ≤ |s - σ| := abs_nonneg _
        linarith
      rw [Real.norm_eq_abs]
      exact tb_bKernel_abs_le D.Φ Cψ CE hCψ0 hCE0 s z z' hr0
        ⟨hCψ s hsP _, hCψ s hsP _⟩ ⟨hCE s hsP _, hCE s hsP _⟩ hYr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have h2 : |t - 0| = t := by rw [sub_zero, abs_of_pos ht0]
    rw [h2, Real.norm_eq_abs, mul_comm] at h
    unfold J_kernel
    exact h
  have hAint : Integrable (fun z => bumpAt m a z) (vlasovMeasure f 0) := bumpAt_integrable m a
  have hBint : Integrable (fun z => bumpAt m b z) (vlasovMeasure f 0) := bumpAt_integrable m b
  have hgint : Integrable (fun p : Phase × Phase => gain * (bumpAt m a p.1 * bumpAt m b p.2))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (Integrable.mul_prod hAint hBint).const_mul _
  have hcont : ∀ c : Phase, Continuous (bumpAt m c) :=
    fun c => (bumpAt_isSmoothBounded m c).contDiff.continuous
  have hJa := hJm
  have hmeas : AEStronglyMeasurable
      (fun p : Phase × Phase => bumpAt m a p.1 * bumpAt m b p.2 *
        J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (((hcont a).measurable.comp measurable_fst).mul
      ((hcont b).measurable.comp measurable_snd)).aestronglyMeasurable.mul hJa
  have hSm : MeasurableSet S := measurableSet_ball.prod measurableSet_ball
  have hMint : Integrable (S.indicator (fun _ => M))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (integrable_const M).indicator hSm
  have hint : Integrable (fun p : Phase × Phase => bumpAt m a p.1 * bumpAt m b p.2 *
      J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine Integrable.mono' hMint hmeas (ae_of_all _ fun p => ?_)
    by_cases hpS : p ∈ S
    · rw [Set.indicator_of_mem hpS]
      obtain ⟨hp1, hp2⟩ := hpS
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bumpAt_nonneg m a p.1),
        abs_of_nonneg (bumpAt_nonneg m b p.2)]
      have hJ := hJb p.1 p.2 hp1 hp2
      exact mul_le_mul (mul_le_mul (bumpAt_le m a p.1) (bumpAt_le m b p.2)
        (bumpAt_nonneg m b p.2) (by positivity)) hJ (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hpS]
      have hz : bumpAt m a p.1 = 0 ∨ bumpAt m b p.2 = 0 := by
        by_contra hc
        push Not at hc
        exact hpS ⟨tb_mem_ball_of_ne hm0' hc.1, tb_mem_ball_of_ne hm0' hc.2⟩
      rcases hz with h0 | h0 <;> simp [h0]
  have hpt : ∀ p : Phase × Phase, gain * (bumpAt m a p.1 * bumpAt m b p.2) ≤
      bumpAt m a p.1 * bumpAt m b p.2 * J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 := by
    intro p
    by_cases hz : bumpAt m a p.1 * bumpAt m b p.2 = 0
    · simp [hz]
    · have ha0 : bumpAt m a p.1 ≠ 0 := left_ne_zero_of_mul hz
      have hb0 : bumpAt m b p.2 ≠ 0 := right_ne_zero_of_mul hz
      have hJ := (hGood p.1 p.2 (tb_mem_ball_of_ne hm0' ha0) (tb_mem_ball_of_ne hm0' hb0)).1
      have hnn : 0 ≤ bumpAt m a p.1 * bumpAt m b p.2 :=
        mul_nonneg (bumpAt_nonneg _ _ _) (bumpAt_nonneg _ _ _)
      calc gain * (bumpAt m a p.1 * bumpAt m b p.2)
          = (bumpAt m a p.1 * bumpAt m b p.2) * (gain) := by ring
        _ ≤ (bumpAt m a p.1 * bumpAt m b p.2) * J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 :=
            mul_le_mul_of_nonneg_left hJ hnn
        _ = _ := by ring
  have hmain := integral_mono hgint hint hpt
  have hcm : ∫ p : Phase × Phase, gain * (bumpAt m a p.1 * bumpAt m b p.2)
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      gain * ∫ p : Phase × Phase, bumpAt m a p.1 * bumpAt m b p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := integral_const_mul _ _
  have hprod : ∫ p : Phase × Phase, bumpAt m a p.1 * bumpAt m b p.2
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      (∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) * (∫ z, bumpAt m b z ∂(vlasovMeasure f 0)) :=
    integral_prod_mul _ _
  rw [hcm, hprod] at hmain
  have hassoc : gain * (∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) *
      (∫ z, bumpAt m b z ∂(vlasovMeasure f 0)) =
      gain * ((∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) *
        (∫ z, bumpAt m b z ∂(vlasovMeasure f 0))) := by ring
  unfold tbEntry
  rw [hassoc]
  exact hmain

end RieszChaos
