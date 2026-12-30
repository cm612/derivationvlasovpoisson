module

public import RieszChaos.ProofsB.M3.MarkHyp
public import RieszChaos.ProofsB.M3.MomentRows
public import RieszChaos.ProofsB.ShlDefs

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

/-- Combine the fixed-cutoff primitive hypothesis with the uniform envelope
estimates and the eventual scale inequalities. -/
theorem mthree_mark_uniform_conditional {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hp : ∃ C ≥ 0, ∀ r h s, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 T →
      mthree_primitive_jets (shlP T h α χ r f Φ s)
        (mthree_moment_envelope α C r h Φ s) (2 * (h/r)))
    {η : ℝ} (hη : 0 < η) :
    ∃ Q ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc (0 : ℝ) T,
      let a := sc z
      let r := a.r N
      let h := a.h N
      let p := shlP T h α χ r f Φ s
      0 < r ∧ r ≤ h ∧
      ∃ E : Phase → Phase → ℝ,
        mthree_primitive_jets p E (2 * (h/r)) ∧
        mthree_moment_bounds (vlasovMeasure f s) α E a N (Q * (N : ℝ)^η) := by
  obtain ⟨C, hC, hp⟩ := hp
  obtain ⟨Q, hQ, hrows⟩ := mthree_moment_rows scData hf hα hα2 hd hχ hΦ hC hη
  obtain ⟨Ch, _, hh⟩ := scData.h_little
  have hlim : Tendsto (fun N : ℕ => Ch * (N : ℝ) ^ (-scData.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop scData.delta_pos).comp tendsto_natCast_atTop_atTop))
  have he : ∀ᶠ N : ℕ in atTop, Ch * (N : ℝ) ^ (-scData.delta) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [hrows, hh, he, scData.positive_lengths, scData.r_le_h] with
    N hNrows hNh hNe hNp hNrh
  intro z hz s hs
  have hr := (hNp z hz).1
  have hrh := hNrh z hz
  exact ⟨hr, hrh, _, hp _ _ _ hr hrh ((by simpa using hNh z hz : (sc z).h N ≤ Ch * (N : ℝ) ^ (-scData.delta)).trans hNe.le) hs, hNrows z hz s hs⟩

end RieszChaos.ProofsB
