module

public import RieszChaos.ProofsB.Cut.PathField
public import RieszChaos.ProofsB.Cut.PathTrial

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- On a unit offset window, the kinetic drift and bounded clamped force
give linear growth in the full initial phase. -/
theorem cut_path_flow_growth (D : CutTrial) :
    let F := CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)
    ∃ A ≥ 0, (∀ t z, ‖F t z‖ ≤ A*(1+‖z‖)) ∧
      (∀ s, ∀ u ∈ Icc 0 1, ∀ z, ‖D.flow.Φ (s+u) s z‖ ≤ A*(1+‖z‖)) := by
  intro F
  obtain ⟨M,hM,HM⟩ := (cut_path_trial D).field_boundedLipschitz.bounded
  have hF (t : ℝ) (z : Phase) : ‖F t z‖ ≤ ‖z‖+M := by
    change max ‖velocity z‖ ‖rieszField D.α D.g (flowClamp D.T t) (position z)‖ ≤ _
    exact max_le ((norm_snd_le z).trans (le_add_of_nonneg_right hM))
      ((HM _ (flowClamp_mem D.hT t) z).trans (le_add_of_nonneg_left (norm_nonneg _)))
  let A := (1+M)*Real.exp 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hexp : 1 ≤ Real.exp (1:ℝ) := by simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨A,hA,fun t z => (hF t z).trans ?_,fun s u hu z => ?_⟩
  · have hh : ‖z‖+M ≤ (1+M)*(1+‖z‖) := by nlinarith [norm_nonneg z]
    exact hh.trans (by
      unfold A
      gcongr
      exact le_mul_of_one_le_right (by positivity) hexp)
  · have hcont : ContinuousOn (fun r => D.flow.Φ r s z) (Icc s (s+u)) :=
      fun r _ => (D.clamped.deriv s z r).continuousAt.continuousWithinAt
    have hder : ∀ r ∈ Ico s (s+u), HasDerivWithinAt (fun r => D.flow.Φ r s z)
        (F r (D.flow.Φ r s z)) (Ici r) r := fun r _ => (D.clamped.deriv s z r).hasDerivWithinAt
    have hstart : ‖D.flow.Φ s s z‖ ≤ ‖z‖ := by rw [D.clamped.self]
    have hbound : ∀ r ∈ Ico s (s+u), ‖F r (D.flow.Φ r s z)‖ ≤
        1 * ‖D.flow.Φ r s z‖ + M := fun r _ => by simpa using hF r (D.flow.Φ r s z)
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder hstart hbound
      (s+u) ⟨by linarith [hu.1],le_rfl⟩
    have heq : gronwallBound ‖z‖ 1 M (s+u-s) =
        ‖z‖ * Real.exp u + M * (Real.exp u - 1) := by simp [gronwallBound]
    rw [heq] at hG
    have he := Real.exp_le_exp.mpr hu.2
    have hh : ‖z‖+M ≤ (1+M)*(1+‖z‖) := by nlinarith [norm_nonneg z]
    refine hG.trans ?_
    calc
      _ ≤ (‖z‖+M)*Real.exp u := by nlinarith
      _ ≤ ((1+M)*(1+‖z‖))*Real.exp 1 :=
        mul_le_mul hh he (Real.exp_pos _).le (by positivity)
      _ = A*(1+‖z‖) := by unfold A; ring

end RieszChaos.ProofsB
