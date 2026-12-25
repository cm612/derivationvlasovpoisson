module

public import RieszChaos.ProofsB.Mid.MidUniformPTail

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Filter Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

/-- Actual shell source second norm on a compact family. Here the
radial shell estimate allows the fixed maximal d=2−α, so the
uniform estimate needs not even an arbitrary N^η loss. -/
theorem mid_uniform_B_norm {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα1 : 1<α) (hα2 : α ≤ 2)
    (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Set.Icc (0:ℝ) T,
      eLpNorm (fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X) 2
        (productLaw f s N) ≤ ENNReal.ofReal (C*midSourceB (sc z) N) := by
  obtain ⟨C,hC,HC⟩ := indc_var_thm hα1 hα2 (le_refl (2-α)) hχ hbase hframe
  obtain ⟨Ch,hCh,Hh⟩ := h.h_little
  have Hlim : Tendsto (fun N : ℕ=>Ch*(N:ℝ)^(-h.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop h.delta_pos).comp tendsto_natCast_atTop_atTop))
  have He : ∀ᶠ N : ℕ in atTop,Ch*(N:ℝ)^(-h.delta) ≤ 1 :=
    (Hlim.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h=>h.le)
  refine ⟨C,hC,?_⟩
  filter_upwards [Hh,He,h.r_le_h,h.positive_lengths] with N hh he hrh hp z hz s hs
  have hr := (hp z hz).1
  have hr1 : (sc z).r N ≤ 1 := (hrh z hz).trans ((hh z hz).trans (by simpa using he))
  have hsub : s∈profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  refine (HC N _ hr hr1 s hsub).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
  unfold midSourceB
  exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [hdα z hz])

end RieszChaos.ProofsB
