module

public import VPFPChaos.Tracking.X2.MartingaleAdapted

/-!
# X2: adaptedness of interval integrals with one pathwise discontinuity

The stopped coefficient in the cutoff argument is continuous in time except at the
exit time, where it is switched off.  The left Riemann sums still converge to the
interval integral, and each sum is measurable with respect to the terminal past
filtration.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- A pointwise limit of functions measurable for a fixed σ-algebra is measurable. -/
private lemma trkX2_measurable_of_tendsto_filt {Ω : Type*} {m : MeasurableSpace Ω}
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, Measurable[m] (F n))
    (hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (G ω))) :
    Measurable[m] G := by
  have hlim' : Tendsto F atTop (𝓝 G) := tendsto_pi_nhds.mpr hlim
  exact @measurable_of_tendsto_metrizable Ω ℝ m _ _ _ _ F G hF hlim'

/-- An interval integral of an adapted bounded measurable integrand with at most one
pathwise discontinuity is strongly measurable for the terminal past filtration. -/
theorem trkX2_adapted_intervalIntegral
    {U : Type*} [MeasurableSpace U] {N : ℕ} {t : ℝ≥0}
    {F : ℝ → Samp U N → ℝ}
    (hFad : ∀ s : ℝ≥0, StronglyMeasurable[filt (U := U) (N := N) s]
      (fun p => F (s : ℝ) p))
    (hFmeas : Measurable fun q : ℝ × Samp U N => F q.1 q.2)
    (hB : ∃ B, ∀ u p, |F u p| ≤ B)
    (u0 : Samp U N → ℝ)
    (hcont : ∀ p, ∀ u : ℝ, u ≠ u0 p → ContinuousAt (fun s : ℝ => F s p) u) :
    StronglyMeasurable[filt (U := U) (N := N) t]
      (fun p => ∫ u in (0 : ℝ)..((t : ℝ≥0) : ℝ), F u p) := by
  let R : ℕ → Samp U N → ℝ := fun n p =>
    ∑ m ∈ Finset.range n, (((t : ℝ) / (n : ℝ)) *
      F ((VPFPChaos.Dynkin.mesh 0 t n m : ℝ≥0) : ℝ) p)
  have hRmeas : ∀ n, Measurable[filt (U := U) (N := N) t] (R n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hzero : R 0 = fun _ => (0 : ℝ) := by
        funext p; simp [R]
      rw [hzero]
      exact measurable_const
    · refine Finset.measurable_sum _ fun m hm => ?_
      have hmn : m < n := Finset.mem_range.mp hm
      have hle : VPFPChaos.Dynkin.mesh 0 t n m ≤ t := by
        have hmono := VPFPChaos.Dynkin.mesh_mono (s := (0 : ℝ≥0)) (t := t)
          (by positivity) (n := n) (m := m) (m' := n) (by omega)
        have hlast := VPFPChaos.Dynkin.mesh_last (s := (0 : ℝ≥0)) (t := t)
          (n := n) (Nat.pos_of_ne_zero hn) (by positivity)
        simpa [hlast, VPFPChaos.Dynkin.mesh_zero] using hmono
      have hterm : StronglyMeasurable[filt (U := U) (N := N) t]
          (fun p => F ((VPFPChaos.Dynkin.mesh 0 t n m : ℝ≥0) : ℝ) p) :=
        (hFad (VPFPChaos.Dynkin.mesh 0 t n m)).mono
          (VPFPChaos.Dynkin.filt_mono hle)
      exact (hterm.measurable).const_mul _
  have hconv : ∀ p, Tendsto (fun n => R n p) atTop
      (𝓝 (∫ u in (0 : ℝ)..((t : ℝ≥0) : ℝ), F u p)) := by
    intro p
    obtain ⟨B, hB'⟩ := hB
    have hmeas_u : Measurable fun u : ℝ => F u p :=
      hFmeas.comp (measurable_id.prodMk measurable_const)
    have hlim := VPFPChaos.Dynkin.tendsto_riemann_mesh (s := (0 : ℝ≥0)) (t := t)
      (by positivity : (0 : ℝ≥0) ≤ t) (fun u : ℝ => F u p) hmeas_u (B := B) (fun u => hB' u p) (u0 p)
      (fun u hu => hcont p u hu)
    have hsum : ∀ n, R n p = ∑ m ∈ Finset.range n,
        (((t - 0 : ℝ≥0) / n : ℝ)) *
          F ((VPFPChaos.Dynkin.mesh 0 t n m : ℝ≥0) : ℝ) p := by
      intro n
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [R, NNReal.coe_sub zero_le, NNReal.coe_zero, sub_zero]
    refine hlim.congr' ?_
    filter_upwards with n
    exact (hsum n).symm
  exact (trkX2_measurable_of_tendsto_filt hRmeas hconv).stronglyMeasurable

end VPFPChaos.Tracking.X2
