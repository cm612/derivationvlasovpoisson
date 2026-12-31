module

public import RieszChaos.ProofsB.Cut.OuterPower
public import RieszChaos.ProofsB.Cut.AnnulusSource
public import RieszChaos.ProofsB.Cut.TrialTransfer
public import RieszChaos.ProofsB.IndGClos
public import RieszChaos.ProofsB.MicTruncLambda
public import RieszChaos.ProofsB.MshKernel

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology

/-- The independent annulus estimate before the numerical choice of
radius loss. All bounds are uniform in the annulus ratio. -/
def cut_outer_annulus_window (D : CutTrial) : Prop :=
  ∃ R₀ > 0, R₀ ≤ 1 ∧ ∃ C ≥ 0, ∀ (N : ℕ), 2 ≤ N →
    ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ R₀ → (N:ℝ)^(-(17/100:ℝ)) ≤ r →
    let Q := bKernel (cut_annulus_pair D.α D.χ a r D.g)
    let P := micTruncObs micLambda (r^((1/10:ℝ)/2))
      (mshPClamp (N := N) D.T (r^midSubXi) Q D.flow.Φ)
    SmoothSymmetricCorrection D.T (D.S N) P ∧
    ∀ s ∈ Icc 0 D.T,
      MicroIntegrable D.T D.g (D.S N) P Q s ∧
      configL1Norm D.g s (fun Z => particleTransportDerivative D.T (D.S N) P s Z +
        pairKernelAverage (Q s) Z) ≤
          C*(r^((73/1000:ℝ)-midSubXi/2)+(N:ℝ)^(-(1/1000:ℝ))+r)

set_option maxHeartbeats 540000 in
/-- The full-annulus window implies the required last-annulus bound at
each fixed outer radius and all sufficiently large particle numbers. -/
theorem cut_outer_annulus_last (D : CutTrial) (hD : cut_is_score D)
    (hA : cut_outer_annulus_window D) : cut_outer_last_at D := by
  obtain ⟨R₀,hR₀,hR₁,C,hC,H⟩ := hA
  let B (r : ℝ) := (2+3*C)*r^cut_outer_power
  have hp : 0 < cut_outer_power := by unfold cut_outer_power; norm_num
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r^cut_outer_power) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hp.le).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0)
      simpa only [ContinuousWithinAt,Real.zero_rpow hp.ne'] using hc
    simpa only [B,mul_zero] using ht.const_mul (2+3*C)
  refine ⟨B,hB,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR₀)]
    with r hr hrR
  have hr₀ : 0 < r := hr
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(-(17/100:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 17/100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),hlim.eventually (gt_mem_nhds hr₀)] with N hN hNr
  intro a ha har
  have ha₀ : 0 < a := by linarith only [hr₀,har]
  have hn : 1 ≤ N := by omega
  let Q := bKernel (cut_annulus_pair D.α D.χ a r D.g)
  let P := micTruncObs micLambda (r^((1/10:ℝ)/2))
    (mshPClamp (N := N) D.T (r^midSubXi) Q D.flow.Φ)
  obtain ⟨hP,HP⟩ := H N hN a r ha₀ ha har.le hrR.le hNr.le
  refine ⟨P,hP,?_⟩
  intro s hs
  have hs' := profileTimeInterval_subset hs
  have hρ := pr_spatialDensity_integrable hD.1.toBaseProfile.toC2 hs'
  have hQ : Q s = cut_outer_kernel D N a r s := by
    have hq := cut_annulus_source D N ha₀ ha (s := s) (by rw [hD.2.1 N]; exact hρ)
    simpa only [Q,hD.2.1 N] using hq
  obtain ⟨hMi,hErr⟩ := HP s hs
  constructor
  · rw [hD.2.1 N]
    exact indg_microIntegrable_congr (fun z w => congrFun (congrFun hQ z) w) hMi
  · unfold cut_sub_stage_error
    rw [hD.2.1 N,← hQ]
    have hSup : configSupNorm (P s) ≤ 2*r^((1/10:ℝ)/2) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨Z,rfl⟩
      exact micTrunc_abs_le micLambda_abs_le_two (Real.rpow_pos_of_pos hr₀ _) _
    exact (add_le_add hSup hErr).trans (cut_outer_rate hn hNr.le (hrR.le.trans hR₁) hC)

end RieszChaos.ProofsB
