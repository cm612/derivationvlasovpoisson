module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Gen.PotScoreC

/-! # Part F, C1a: an `Env.Good` with the default velocity field `s = score f` from `ChaosData`.

`Good` has one constant for the data, the cutoff and the potential; `envPotC C0` is large enough for data of constant `C0`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The constant which the potential `-log f` of data with constant `C` needs. -/
noncomputable def envPotC (T pad C c : ℝ) : ℝ :=
  max C (max (pts_C C C) (Classical.choose (ChaosData.logLipX T pad C c)))

theorem le_envPotC (T pad C c : ℝ) : C ≤ envPotC T pad C c := le_max_left _ _

theorem env_chaos_mono {T pad C C' c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) (hC : C ≤ C') :
    ChaosData T pad C' c f :=
  { h with
    C_pos := h.C_pos.trans_le hC
    density_derivatives := fun t ht z j hj =>
      (h.density_derivatives t ht z j hj).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
    field_score_derivatives := fun t ht z j hj => (h.field_score_derivatives t ht z j hj).trans hC }

theorem env_good_of_chaos {T pad C0 C cf β : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {ζ : ℝ → ℝ}
    (hf : ChaosData T pad C0 cf f) (hC : envPotC T pad C0 cf ≤ C) (flow : ReferenceFlow T pad f φ) (cut : Cutoff ζ)
    (beta : BetaRange β) (core : CutoffBound C ζ) :
    ({ f := f, φ := φ, ζ := ζ, β := β, T := T } : Env).Good pad C cf :=
  { data := (env_chaos_mono hf ((le_envPotC _ _ _ _).trans hC)).toBaseData
    flow := flow
    cut := cut
    beta := beta
    core := core
    pot := pts_pot_mono (pts_pot_of_chaos hf) (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
    logx := ((Classical.choose_spec (ChaosData.logLipX T pad C0 cf)).2 f hf).mono
      (((le_max_right _ _).trans (le_max_right _ _)).trans hC) }

theorem env_base_mono {T pad C C' c : ℝ} {f : ℝ → Phase → ℝ} (h : BaseData T pad C c f) (hC : C ≤ C') :
    BaseData T pad C' c f :=
  { h with
    C_pos := h.C_pos.trans_le hC
    density_derivatives := fun t ht z j hj =>
      (h.density_derivatives t ht z j hj).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
    field_derivatives := fun t ht z j hj => (h.field_derivatives t ht z j hj).trans hC
    score_derivatives := fun t ht z j h1 hj => (h.score_derivatives t ht z j h1 hj).trans hC }

end ChaosF
