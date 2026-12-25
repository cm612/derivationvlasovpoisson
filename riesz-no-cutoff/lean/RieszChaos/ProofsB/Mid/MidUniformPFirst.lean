module

public import RieszChaos.ProofsB.Mid.MidPFirst

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Exact uniform star first norm of the actual triangular P_r, even
when d depends discontinuously on z. -/
theorem mid_uniform_P_first {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα1 : 1<α) (hα2 : α  ≤  2)
    (hdα : ∀ z∈K,(sc z).d  ≤  2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) :
    UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (mshPClamp T ((sc z).h N)
        (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s : Config N→ℝ))
      (fun z N=>Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
  intro η hη
  obtain ⟨d₀,hd0,hdhalf,hdα0,Hd⟩ := mid_uniform_exponent_loss h hα2 hdα hη
  obtain ⟨h₀,hh₀,C,hC,HC⟩ := mid_P_first_fixed hα1 hα2 hd0 hdα0 hdhalf hbase hframe hχ
  obtain ⟨Ch,hCh,Hh⟩ := h.h_little
  have Hlim : Tendsto (fun N : ℕ=>Ch*(N:ℝ)^(-h.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop h.delta_pos).comp tendsto_natCast_atTop_atTop))
  have He : ∀ᶠ N : ℕ in atTop,Ch*(N:ℝ)^(-h.delta) ≤ h₀ :=
    (Hlim.eventually (gt_mem_nhds hh₀)).mono (fun _ h=>h.le)
  refine ⟨C,hC,?_⟩
  filter_upwards [Hd,Hh,He,h.r_le_h,h.positive_lengths] with N hd hh he hrh hp z hz s hs
  obtain ⟨hr,hhs,hc,hB,hL,hE,hν⟩ := hp z hz
  have hhsmall : (sc z).h N ≤ h₀ := (hh z hz).trans (by simpa using he)
  have H := HC _ _ hr (hrh z hz) hhsmall s hs N
  have hnonneg : 0 ≤ configL1Norm f s (mshPClamp T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s : Config N→ℝ) := integral_nonneg (fun _=>abs_nonneg _)
  simp only [Real.norm_eq_abs,abs_of_nonneg hnonneg,abs_of_nonneg (show 0≤Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d by positivity)]
  exact H.trans ((mul_le_mul_of_nonneg_left (hd z hz) (by positivity : 0 ≤ C*Real.sqrt ((sc z).h N))).trans_eq (by ring))

end RieszChaos.ProofsB
