module

public import RieszChaos.ProofsB.VarSup.CylinderApprox

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Almost-sure limits preserve approximability by continuous cylinders. -/
theorem varSup_approx_limit {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : ι → Ω → ℝ} (hf : ∀ i, Measurable (F i))
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hx : ∀ n, VarSupApprox μ F (X n))
    (h : ∀ᵐ z ∂μ, Tendsto (fun n => X n z) atTop (𝓝 (Y z))) :
    VarSupApprox μ F Y := by
  classical
  choose U hU hlim using hx
  let a (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n
  have ha (n : ℕ) : 0 < a n := ENNReal.pow_pos (by simp) _
  have hprob (n : ℕ) : TendstoInMeasure μ (U n) atTop (X n) :=
    tendstoInMeasure_of_tendsto_ae
      (fun k => (varSup_cylinder_meas (hU n k) hf).aestronglyMeasurable) (hlim n)
  have hex (n : ℕ) :
      ∃ k, μ {z | a n ≤ edist (U n k z) (X n z)} ≤ a n := by
    obtain ⟨k, hk⟩ := ((hprob n (a n) (ha n)).eventually_lt_const (ha n)).exists
    exact ⟨k, hk.le⟩
  choose k hk using hex
  let B (n : ℕ) : Set Ω := {z | a n ≤ edist (U n (k n) z) (X n z)}
  have hsum : (∑' n, a n) ≠ ∞ := by
    simpa only [a, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      (ENNReal.ofNat_ne_top (n := 2))
  have hB : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, z ∉ B n :=
    ae_eventually_notMem (ne_top_of_le_ne_top hsum (tsum_le_tsum hk))
  refine ⟨fun n => U n (k n), fun n => hU n (k n), ?_⟩
  filter_upwards [hB, h] with z hz hzX
  have he : Tendsto (fun n => U n (k n) z - X n z) atTop (𝓝 0) := by
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
    filter_upwards [hz, eventually_ge_atTop N] with n hn hnN
    have hd : edist (U n (k n) z) (X n z) < a n := lt_of_not_ge hn
    have hsmall : a n ≤ a N := pow_le_pow_right_of_le_one (by norm_num) hnN
    simpa only [eDist_eq_eNorm_sub, sub_zero] using hd.trans_le (hsmall.trans hN.le)
  simpa only [sub_add_cancel, zero_add] using he.add hzX

end RieszChaos.ProofsB
