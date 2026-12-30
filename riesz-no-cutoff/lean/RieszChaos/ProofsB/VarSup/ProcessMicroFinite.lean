module

public import RieszChaos.ProofsB.VarSup.ProcessMicroL2
public import RieszChaos.ProofsB.VarSup.ProcessMicroB
public import RieszChaos.ProofsB.VarSup.ProcessMicroZero
public import RieszChaos.Proofs.VlasovFrame

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology

/-- In the finite-variance range the zero correction gives the subcritical
microscopic estimate. -/
theorem varSup_micro_finite {α T : ℝ} {f : ℝ → Phase → ℝ} (h1 : 1 < α) (ha : α < 3 / 2)
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) :
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  have hα : IsRieszExponent α := ⟨h1, by linarith⟩
  obtain ⟨Φ, hΦ⟩ := exists_vlasovFrame_proof hf.toC2 hα
  obtain ⟨β, hab, hb⟩ := exists_between ha
  obtain ⟨C, hC, hL2⟩ := varSup_process_micro_l2 hf hα hab hb hχ hΦ
  let P : (N : ℕ) → ℝ → ConfigObservable N := fun _ _ _ _ => 0
  have htime : Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    Icc_subset_Icc le_rfl (by linarith)
  have hest (N : ℕ) (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      MicroIntegrable T f (S N) (P N R)
        (fun r z z' => bKernel (linearisedKernel α f) r z z' -
          bKernel (regularisedLinearisedKernel α χ R f) r z z') s ∧
      ENNReal.ofReal (microSubcriticalError α T f χ (S N) (P N R) R s) ≤
        ENNReal.ofReal (C * (2 * R) ^ (β - α)) := by
    let : IsProbabilityMeasure (vlasovMeasure f s) :=
      hf.isProbabilityMeasure_vlasovMeasure hΦ (htime hs)
    obtain ⟨hm, hc⟩ := varSup_process_micro_b hf hα hχ hΦ hR (htime hs)
    obtain ⟨hlp, hbnd⟩ := hL2 R hR s (htime hs)
    exact varSup_micro_zero_estimate (S N)
      (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) ⟨hm, hc, hlp, hbnd⟩
  refine ⟨P, fun N _ _ => zero_smoothSymmetricCorrection T (S N),
    fun N R s hR hs => (hest N R hR s hs).1, ?_⟩
  have hsup (R : ℝ) (hR : 0 < R) (N : ℕ) :
      microSubcriticalSupremum α T f χ S P N R ≤ ENNReal.ofReal (C * (2 * R) ^ (β - α)) := by
    unfold microSubcriticalSupremum
    apply sSup_le
    rintro _ ⟨s, rfl⟩
    exact (hest N R hR s.1 s.2).2
  have hpow : Continuous (fun R : ℝ => (2 * R) ^ (β - α)) :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hab.le)).comp (continuous_const.mul continuous_id)
  have hc : Continuous (fun R : ℝ => C * (2 * R) ^ (β - α)) := continuous_const.mul hpow
  have ht : Tendsto (fun R : ℝ => C * (2 * R) ^ (β - α)) (𝓝[>] 0) (𝓝 0) := by
    have hc' := (hc.tendsto 0).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa [Real.zero_rpow (sub_ne_zero.mpr hab.ne')] using hc'
  have hlim := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [self_mem_nhdsWithin] with R hR
    exact Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (hsup R hR))

end RieszChaos.ProofsB
