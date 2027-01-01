module

public import VPFPChaos.Tracking.H1Time.LimitAll

/-!
# H1: the static-drift theorem as a corollary of the time-dependent theorem

The original interface `trkH1All` follows from `trkH1AllTime` by taking the constant
family `b u = b`. This verifies that repair P2 preserves the old theorem.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Function
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1Time

open VPFPChaos.Tracking.H1 VPFPChaos.Tracking.Interface

/-- The original static-drift H1 theorem is a corollary of the time-dependent one. -/
theorem trkH1_all_of_time (hAll : trkH1AllTime) : trkH1All := by
  classical
  intro k σ hσ q hq T hT b Lb hb hbx Wf S hWm hW0 hWb hSm hS0 hSb J hJm hJp g hgm hg0
    hgb hgs w hw hw0 hHI s t hs hst htT
  have hbm : Measurable (fun p : ℝ × (Fin k → Phase) => b p.2) :=
    hb.continuous.measurable.comp measurable_snd
  have hbc : ∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b z‖ ≤ Mb := by
    intro K hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hb.continuous.continuousOn
    exact ⟨max M 0, fun u hu z hz => (hM z hz).trans (le_max_left _ _)⟩
  have hHIt : trkH1WeakTime k σ T (fun _ => b) Wf S J g := by
    intro ψ hψ hψs hψ0 s' t' hs' hst' htT'
    exact hHI ψ hψ hψs hψ0 s' t' hs' hst' htT'
  have h := hAll k σ hσ q hq T hT (fun _ => b) Lb (fun _ => hb)
    (fun u z z' hz => hbx z z' hz) hbm hbc Wf S hWm hW0 hWb hSm hS0 hSb J hJm hJp
    g hgm hg0 hgb hgs w hw hw0 hHIt s t hs hst htT
  simpa only using h

end VPFPChaos.Tracking.H1Time
