module

public import ChaosF.Gen.PotScoreB

/-! # Potential data, part C: the chaos corollary and monotonicity of the constants (prefix `pts_`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set

/-- Monotonicity of base data in the constant `C` (the rate `c` is kept). -/
theorem pts_base_mono {T pad C C' c : ℝ} {f : ℝ → Phase → ℝ} (h : BaseData T pad C c f) (hC : C ≤ C') :
    BaseData T pad C' c f where
  toDensData :=
    { T_pos := h.T_pos, pad_pos := h.pad_pos, C_pos := h.C_pos.trans_le hC, c_pos := h.c_pos, smooth4 := h.smooth4,
      positive := h.positive, probability := h.probability,
      density_derivatives := fun t ht z j hj =>
        (h.density_derivatives t ht z j hj).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) }
  smooth := h.smooth
  equation := h.equation
  field_derivatives := fun t ht z j hj => (h.field_derivatives t ht z j hj).trans hC
  score_derivatives := fun t ht z j h1 hj => (h.score_derivatives t ht z j h1 hj).trans hC

/-- Monotonicity of potential data in the constant. -/
theorem pts_pot_mono {T pad C C' : ℝ} {h : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos} (hp : PotData T pad C h s)
    (hC : C ≤ C') : PotData T pad C' h s :=
  { toVelData := hp.toVelData.mono hC
    grad := hp.grad
    smooth := hp.smooth
    time := hp.time
    free := fun t ht x v => (hp.free t ht x v).trans hC }

/-- Potential data of chaos data (`gamma = 0`): `h = -log f`, `s = score f`. -/
theorem pts_pot_of_chaos {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) :
    PotData T pad (pts_C C C) (fun t z => -Real.log (f t z)) (score f) := by
  have e1 : (fun (t : ℝ) (z : Phase) => score f t z - (0 : ℝ) • z.2) = score f :=
    funext fun t => funext fun z => by simp
  have e2 : (fun (t : ℝ) (z : Phase) => -Real.log (f t z) - (0 : ℝ) / 2 * ‖z.2‖ ^ 2) =
      fun t z => -Real.log (f t z) :=
    funext fun t => funext fun z => by simp
  have hv : VelData T pad C (fun t z => score f t z - (0 : ℝ) • z.2) := by
    rw [e1]; exact VelData.of_chaos hf
  have hp := pts_pot_of_base (γ := 0) hf.toBaseData hv
  rw [e1, e2] at hp
  exact hp

end ChaosF
