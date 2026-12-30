module

public import RieszChaos.Proofs.BackwardPairing
public import RieszChaos.Main.ProcessData

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs

/-- Terminal-time Lipschitz control of the regularised backward kernel
gives Lipschitz control of its trace-log correction. -/
theorem varSup_reg_trace {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R)
    (hL : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ u ∈ profileTimeInterval T, ∀ x y : Phase, |D.Pkernel s t x y - D.Pkernel s u x y| ≤ L * |t-u|) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : processTimeInterval T,
      |RieszChaos.m (A_t_R D.UR t) - RieszChaos.m (A_t_R D.UR s)| ≤ L * dist s t := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨L, hL₀, hL⟩ := hL
  obtain ⟨C, hC₀, hC⟩ := D.bounded
  obtain ⟨M, hM₀, hM⟩ := rb_regPulled_bound hα hf hχ hR D.base.Φ
  obtain ⟨hint, htrace⟩ := lemma_backward_traceLog_proof hα hf hχ hR D
  let μ := vlasovMeasure f 0
  let Q := regularisedPulledBackKernel α χ R f D.base.Φ
  let F (r t : ℝ) (p : Phase × Phase) := D.Pkernel r t p.1 p.2 * Q r p.1 p.2
  let A (r t : ℝ) := kernelPairing μ (D.Pkernel r t) (Q r)
  have hprod {r t : ℝ} (hr : r ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
      (∫ p, F r t p ∂μ.prod μ) = A r t :=
    integral_prod (F r t) (hint r hr t ht).1
  have hval {r t : ℝ} (hr : r ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
      ‖A r t‖ ≤ C * M := by
    rw [← hprod hr ht]
    have hb (p : Phase × Phase) : ‖F r t p‖ ≤ C * M := by
      rw [Real.norm_eq_abs, show F r t p = D.Pkernel r t p.1 p.2 * Q r p.1 p.2 from rfl, abs_mul]
      exact mul_le_mul (hC r hr t ht p.1 p.2) (hM r hr p.1 p.2) (abs_nonneg _) hC₀
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ.prod μ) (ae_of_all _ hb)
  have hdiff {r t s : ℝ} (hr : r ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
      (hs : s ∈ profileTimeInterval T) : ‖A r t - A r s‖ ≤ L * |t-s| * M := by
    have hit : Integrable (F r t) (μ.prod μ) := (hint r hr t ht).1
    have his : Integrable (F r s) (μ.prod μ) := (hint r hr s hs).1
    rw [← hprod hr ht, ← hprod hr hs, ← integral_sub hit his]
    have hb (p : Phase × Phase) : ‖F r t p - F r s p‖ ≤ L * |t-s| * M := by
      simp only [F, ← sub_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hL r hr t ht s hs p.1 p.2) (hM r hr p.1 p.2) (abs_nonneg _)
        (mul_nonneg hL₀ (abs_nonneg _))
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ.prod μ) (ae_of_all _ hb)
  refine ⟨L*M*T + C*M,
    add_nonneg (mul_nonneg (mul_nonneg hL₀ hM₀) hf.hT.le) (mul_nonneg hC₀ hM₀), ?_⟩
  have hordered (s t : processTimeInterval T) (hst : s ≤ t) :
      |RieszChaos.m (A_t_R D.UR t) - RieszChaos.m (A_t_R D.UR s)| ≤
        (L*M*T + C*M) * dist s t := by
    have hst' : (s : ℝ) ≤ t := hst
    have hs := mem_profileTimeInterval_of_mem_processTimeInterval s.2
    have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
    have heq (u : processTimeInterval T) :
        (∫ r in (0 : ℝ)..(u : ℝ), A r u) = RieszChaos.m (A_t_R D.UR u) := (htrace u u.2).2
    have hi (u : processTimeInterval T) : IntervalIntegrable (fun r => A r u) volume 0 u :=
      (htrace u u.2).1
    have hpre : IntervalIntegrable (fun r => A r t) volume 0 s :=
      (hi t).mono_set' (by
        rw [uIoc_of_le s.2.1, uIoc_of_le t.2.1]
        exact Ioc_subset_Ioc le_rfl hst')
    have hpost : IntervalIntegrable (fun r => A r t) volume s t :=
      (hi t).mono_set' (by
        rw [uIoc_of_le hst', uIoc_of_le t.2.1]
        exact Ioc_subset_Ioc s.2.1 le_rfl)
    have hsplit :
        (∫ r in (0 : ℝ)..(t : ℝ), A r t) - (∫ r in (0 : ℝ)..(s : ℝ), A r s) =
          (∫ r in (0 : ℝ)..(s : ℝ), A r t - A r s) + ∫ r in (s : ℝ)..(t : ℝ), A r t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hpre hpost,
        intervalIntegral.integral_sub hpre (hi s)]
      ring
    have hb₁ :
        ‖∫ r in (0 : ℝ)..(s : ℝ), A r t - A r s‖ ≤ L * |(t : ℝ)-s| * M * (s : ℝ) := by
      have H := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (s : ℝ)) (f := fun r => A r t - A r s)
        (C := L * |(t : ℝ)-s| * M) (fun r hr => by
          rw [uIoc_of_le s.2.1] at hr
          exact hdiff ⟨hr.1.le, hr.2.trans hs.2⟩ ht hs)
      simpa only [sub_zero, abs_of_nonneg s.2.1] using H
    have hb₂ : ‖∫ r in (s : ℝ)..(t : ℝ), A r t‖ ≤ C * M * |(t : ℝ)-s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => by
        rw [uIoc_of_le hst'] at hr
        exact hval ⟨s.2.1.trans hr.1.le, hr.2.trans ht.2⟩ ht)
    rw [← heq t, ← heq s, hsplit, ← Real.norm_eq_abs]
    change _ ≤ (L*M*T + C*M) * dist (s : ℝ) (t : ℝ)
    rw [dist_comm (s : ℝ) (t : ℝ), Real.dist_eq]
    calc
      _ ≤ L * |(t : ℝ)-s| * M * (s : ℝ) + C * M * |(t : ℝ)-s| :=
        (norm_add_le _ _).trans (add_le_add hb₁ hb₂)
      _ ≤ L * |(t : ℝ)-s| * M * T + C * M * |(t : ℝ)-s| :=
        add_le_add (mul_le_mul_of_nonneg_left s.2.2
          (mul_nonneg (mul_nonneg hL₀ (abs_nonneg ((t : ℝ)-s))) hM₀)) le_rfl
      _ = _ := by ring
  intro s t
  rcases le_total s t with hst | hts
  · exact hordered s t hst
  · rw [abs_sub_comm, dist_comm]
    exact hordered t s hts

end RieszChaos.ProofsB
