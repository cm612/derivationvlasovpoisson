module

public import RieszChaos.ProofsB.VarSup.EncounterWindow
public import RieszChaos.ProofsB.VarSup.EncounterSeparated
public import RieszChaos.ProofsB.VarSup.EncounterUnion
public import RieszChaos.ProofsB.VarSup.EncounterCount

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Set

set_option maxHeartbeats 100000 in
/-- The mass of the time-separated crossings gives a lower bound on the number of
cube pairs meeting a crossing. -/
theorem varSup_crossing_many {d : VarSupDirections} {α t E S B c F : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (H : VarSupWindow d α t E S B c F f Φ)
    {r : ℝ} (hr : r ∈ Ioc 0 1) {m : ℕ} (hm : 1 ≤ m) {C : Finset Phase}
    (hC : ∀ a ∈ C, a ∈ closedBall (0 : Phase) (2 * 10 + 4))
    (hcov : ∀ p : Phase, ‖p‖ ≤ 10 → ∃ a ∈ C, dist p a ≤ 1 / (m : ℝ)) :
    ∃ U : Set (Phase × Phase),
      c ^ 2 * d.δ ^ 9 * varSupW ^ 4 * t / 40 * r ^ 2 ≤
        ((varSupCountSet C U m).card : ℝ) * (F ^ 2 * varSupW ^ 4) * (1 / (m : ℝ)) ^ 12 ∧
      ∀ p ∈ U, ∃ σ ∈ Icc (t / 4) (3 * t / 4),
        p ∈ varSupCrossing (fun s => Φ s 0) d.v d.v' d.e d.δ r σ := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := H.prob 0 ⟨le_rfl, H.ht.1.le⟩
  have hd : d.δ ∈ Icc 0 1 := ⟨d.hδ.le, d.hδ1⟩
  have hθ : d.θ ≤ 1 / 100 := d.hsmall.trans (by norm_num)
  have hdisj := varSup_crossing_disjoint (X := fun s => Φ s 0) H.deriv H.hE H.field
    d.hθ hθ d.hδ d.hd hr.1 H.hEt d.v d.v' d.e d.w d.hdiff d.hw
  obtain ⟨U, hUm, hmass, hcross⟩ := varSup_crossing_union H.ht.1 H.prob H.push H.meas
    H.hc.le H.low d.hv d.hv' d.he hd hr hdisj
  have hnorm : ∀ p ∈ U, ‖p.1‖ ≤ 10 ∧ ‖p.2‖ ≤ 10 := by
    intro p hp
    obtain ⟨σ, hσ, hpσ⟩ := hcross p hp
    have hσ' : σ ∈ Icc 0 t := ⟨by linarith [hσ.1, H.ht.1], by linarith [hσ.2, H.ht.1]⟩
    have hbox : (Φ σ 0 p.1, Φ σ 0 p.2) ∈ varSupBoxPair d.v d.v' d.e d.δ r := hpσ
    obtain ⟨h₁, h₂⟩ := varSup_box_norm_le d.hv d.hv' d.he hd ⟨hr.1.le, hr.2⟩ hbox
    exact ⟨H.back hσ' p.1 h₁, H.back hσ' p.2 h₂⟩
  exact ⟨U, varSup_count hm (by norm_num) hC hcov hUm hnorm H.hF.le (fun q _ => H.high q) hmass,
    hcross⟩

end RieszChaos.ProofsB
