module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetMoments
public import RieszChaos.ProofsB.M3.MarkUniform

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped Topology

/-- Combine the fixed-cutoff primitive hypothesis with the uniform envelope
estimates and the eventual scale inequalities. -/
theorem cut_mix_mark_uniform (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) (hd : ∀ z ∈ K, (sc z).d ≤ 2-D.α)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
    (hp : ∀ ε > (0:ℝ), ∃ C ≥ 0, ∀ N ≥ 2, ∀ r h s, 0 < r → r ≤ h → h ≤ 1 →
      s ∈ Icc 0 D.T →
        mthree_primitive_jets (cut_mix_p D h r N s)
          (mthree_moment_envelope D.α (C*(N:ℝ)^ε) r h D.flow.Φ s) (2*(h/r)))
    {η : ℝ} (hη : 0 < η) :
    ∃ Q ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc (0 : ℝ) D.T,
      let a := sc z
      let r := a.r N
      let h := a.h N
      let p := cut_mix_p D h r N s
      0 < r ∧ r ≤ h ∧
      ∃ E : Phase → Phase → ℝ,
        mthree_primitive_jets p E (2 * (h/r)) ∧
        mthree_moment_bounds (vlasovMeasure (D.F N) s) D.α E a N (Q * (N : ℝ)^η) := by
  obtain ⟨C,hC,hprim⟩ := hp (η/2) (half_pos hη)
  obtain ⟨Q, hQ, hrows⟩ := cut_mix_moment_rows D scData hm hα2 hpush hd hC hη
  obtain ⟨Ch, _, hh⟩ := scData.h_little
  have hlim : Tendsto (fun N : ℕ => Ch * (N : ℝ) ^ (-scData.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop scData.delta_pos).comp tendsto_natCast_atTop_atTop))
  have he : ∀ᶠ N : ℕ in atTop, Ch * (N : ℝ) ^ (-scData.delta) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [hrows, hh, he, scData.positive_lengths, scData.r_le_h, eventually_ge_atTop (2:ℕ)] with
    N hNrows hNh hNe hNp hNrh hN
  intro z hz s hs
  have hr := (hNp z hz).1
  have hrh := hNrh z hz
  exact ⟨hr, hrh, _, hprim N hN _ _ _ hr hrh ((by simpa using hNh z hz : (sc z).h N ≤ Ch * (N : ℝ) ^ (-scData.delta)).trans hNe.le) hs, hNrows z hz s hs⟩

end RieszChaos.ProofsB
