module

public import RieszChaos.ProofsB.IndDDefs
public import RieszChaos.ProofsB.ShlM2

/-! # A single majorant for the shell gradient (TeX 860–878) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

noncomputable def varSupGradBound (α C r : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) (u : ℝ) : ℝ :=
  C * (r+u) * (r ^ (-1-α) *
    ({z : Phase | ‖position (Φ (s+u) s x) - position (Φ (s+u) s z)‖ ≤ 2*r} :
      Set Phase).indicator (fun _ => (1:ℝ)) y + r ^ (2-α))

def VarSupGradEstimate (α T : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) T →
    ∀ x y : Phase, shlGrad T h α χ r f Φ s x y ≤
      ∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s x y u

theorem varSup_grad_nonneg {α C r u : ℝ} (hc : 0 ≤ C) (hr : 0 < r)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) (hu : 0 ≤ u) :
    0 ≤ varSupGradBound α C r Φ s x y u := by
  unfold varSupGradBound
  apply mul_nonneg (by positivity)
  exact add_nonneg (mul_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity)

end RieszChaos.ProofsB
