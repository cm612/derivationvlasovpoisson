module

public import RieszChaos.ProofsB.Cut.OuterFinish
public import RieszChaos.ProofsB.Cut.OuterPower
public import RieszChaos.ProofsB.Cut.AnnulusSource
public import RieszChaos.ProofsB.Cut.CoulMixtureKernel

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

/-- A single annulus bound with no N loss at a fixed outer radius.
This includes the last increment with its actual, possibly fractional, ratio. -/
def cut_outer_mix_window (D : CutTrial) : Prop :=
  ∃ R₀ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
    ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ R₀ → (N:ℝ)^(-(17/100:ℝ)) ≤ r →
    let Q := bKernel (cut_annulus_pair D.α D.χ a r (D.F N))
    ∃ P : ConfigObservable N, SmoothSymmetricCorrection D.T (D.S N) P ∧
    ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N) P Q s ∧
      cut_sub_stage_error D N P Q s ≤ C*r^cut_outer_power

theorem cut_outer_mix_window_close (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (h : cut_outer_mix_window D) : cut_sub_independent_input D := by
  obtain ⟨R,hR,C,hC,H⟩ := h
  have hstep : ∀ᶠ N : ℕ in atTop,
      ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ R → (N:ℝ)^(-(17/100:ℝ)) ≤ r →
      cut_outer_step D N a r (C*r^cut_outer_power) := by
    filter_upwards [H] with N hN a r ha har hr hrR hNr
    obtain ⟨P,hP,HP⟩ := hN a r ha har hr hrR hNr
    refine ⟨P,hP,fun s hs => ?_⟩
    have he := cut_annulus_source D N ha har
      (cut_coul_mix_spatial_integrable D hm N s (profileTimeInterval_subset hs))
    have hd := HP s hs
    unfold MicroIntegrable cut_sub_stage_error at hd ⊢
    rw [he] at hd
    exact hd
  apply cut_outer_finish D
  · refine ⟨R,hR,C,hC,?_⟩
    filter_upwards [hstep,eventually_ge_atTop (1:ℕ)] with N HN hn r hl hu
    have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
    have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
    exact HN (r/2) r (by positivity) (by linarith) (by linarith) hu hl
  · have hp : 0 < cut_outer_power := by unfold cut_outer_power; norm_num
    have ht : Tendsto (fun r : ℝ => r^cut_outer_power) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hp.le).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0)
      simpa only [ContinuousWithinAt,Real.zero_rpow hp.ne'] using hc
    refine ⟨fun r => C*r^cut_outer_power,by simpa only [mul_zero] using ht.const_mul C,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hrR
    have hr₀ : 0 < r := hr
    have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(-(17/100:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 17/100)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hstep,hlim.eventually (gt_mem_nhds hr₀)] with N HN hNr a ha har
    exact HN a r (by linarith only [hr₀,har]) ha har.le hrR.le hNr.le

end RieszChaos.ProofsB
