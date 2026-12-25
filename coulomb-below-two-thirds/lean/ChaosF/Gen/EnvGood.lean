module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Gen.PotScoreC

/-! # Part F, C1a: an `Env.Good` with the default velocity field `s = score f` from `ChaosData`.

`Good` has one constant for the data, the cutoff and the potential; `envPotC C0` is large enough for data of constant `C0`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The constant which the potential `-log f` of data with constant `C` needs. -/
noncomputable def envPotC (C : ℝ) : ℝ := max C (pts_C C C)

theorem le_envPotC (C : ℝ) : C ≤ envPotC C := le_max_left _ _

theorem env_chaos_mono {T pad C C' c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) (hC : C ≤ C') :
    ChaosData T pad C' c f :=
  { h with
    C_pos := h.C_pos.trans_le hC
    density_derivatives := fun t ht z j hj =>
      (h.density_derivatives t ht z j hj).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
    field_score_derivatives := fun t ht z j hj => (h.field_score_derivatives t ht z j hj).trans hC }

theorem env_good_of_chaos {T pad C0 C cf β : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {ζ : ℝ → ℝ}
    (hf : ChaosData T pad C0 cf f) (hC : envPotC C0 ≤ C) (flow : ReferenceFlow T pad f φ) (cut : Cutoff ζ)
    (beta : BetaRange β) (core : CutoffBound C ζ) :
    ({ f := f, φ := φ, ζ := ζ, β := β, T := T } : Env).Good pad C cf :=
  { data := env_chaos_mono hf ((le_envPotC _).trans hC)
    flow := flow
    cut := cut
    beta := beta
    core := core
    pot := pts_pot_mono (pts_pot_of_chaos hf) ((le_max_right _ _).trans hC) }

end ChaosF
