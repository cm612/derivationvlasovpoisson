module

public import ChaosF.Final.Proofs.GwkA
public import ChaosF.Gen.EnvGood

/-! # The work bounds of the frame for a potential velocity field (prefix `gwk_`)

`near_work` and `outer_work` are stated for an environment with an arbitrary velocity field `E.s` satisfying `PotData`.
Here they are put in the form `gwk_Near`, `gwk_Outer`, for the relation "`f` belongs to a class of base data, `s` has a potential". -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The environment with the velocity field `s` and its potential `g` is good. -/
theorem gwk_env_good {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {pad C₀ c₀ Cs Cb C₁ : ℝ} (hCb : CutoffBound Cb ζ) {E : Env}
    {s : ℝ → Phase → Pos} {g : ℝ → Phase → ℝ} (hf : BaseData E.T pad C₀ c₀ E.f) (hl : LogLipX E.T C₁ E.f) (hg : PotData E.T pad Cs g s)
    (hφ : ReferenceFlow E.T pad E.f E.φ) (hβ : BetaRange E.β) (hEζ : E.ζ = ζ) :
    ({ E with s := s, h := g } : Env).Good pad (max (max (max C₀ C₁) Cs) Cb) c₀ :=
  { data := env_base_mono hf (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    flow := hφ
    cut := by change Cutoff E.ζ; rw [hEζ]; exact hζ
    beta := hβ
    core := by change CutoffBound _ E.ζ; rw [hEζ]; exact hCb.mono (le_max_right _ _)
    pot := pts_pot_mono hg ((le_max_right _ _).trans (le_max_left _ _))
    logx := hl.mono (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) }

/-- `near_work` in the form `gwk_Near`. -/
theorem gwk_near_of_frame {ζ χ : ℝ → ℝ} (hζ : Cutoff ζ) {T pad C₀ c₀ C₁ Cs : ℝ}
    {Cls : (ℝ → Phase → ℝ) → Prop} (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f ∧ LogLipX T C₁ f)
    (h : ∀ Cf cf a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Tested (N := N) E a mt (fun Z te =>
        |∫ u in (0 : ℝ)..te, scoreSumS E.s E.f (nearK E χ N) u (Z u)| ≤ (N : ℝ) ^ (-c) * likelihoodScale N)) :
    gwk_Near ζ χ T pad (fun f s => Cls f ∧ ∃ h, PotData T pad Cs h s) := by
  intro a ha
  obtain ⟨Cb, _, hCb⟩ := hζ.exists_bound
  obtain ⟨c, hc, mt, N₀, H⟩ := h (max (max (max C₀ C₁) Cs) Cb) c₀ a ha
  refine ⟨c, hc, mt, N₀, ?_⟩
  rintro E s ⟨hf, g, hg⟩ hφ hβ hEζ rfl N hN hN2
  exact H _ (gwk_env_good hζ hCb (hCls _ hf).1 (hCls _ hf).2 hg hφ hβ hEζ) hEζ rfl N hN hN2

/-- `outer_work` in the form `gwk_Outer`. -/
theorem gwk_outer_of_frame {ζ χ : ℝ → ℝ} (hζ : Cutoff ζ) {T pad C₀ c₀ C₁ Cs : ℝ}
    {Cls : (ℝ → Phase → ℝ) → Prop} (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f ∧ LogLipX T C₁ f)
    (h : ∀ Cf cf : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw E.f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (E.K N) E.f T (B * likelihoodScale N) Z₀),
          (N : ℝ) ^ (-c) * likelihoodScale N + C * (∫ u in (0 : ℝ)..t, (likelihoodScale N + max 0 (likelihood E.ζ E.β E.f u Z₀))) <
            |∫ u in (0 : ℝ)..t, scoreSumS E.s E.f (fun x => E.K N x - nearK E χ N x) u (particleFlow E.ζ E.β u Z₀)|} ≤
        ENNReal.ofReal (Real.exp (-c * likelihoodScale N))) :
    gwk_Outer ζ χ T pad (fun f s => Cls f ∧ ∃ h, PotData T pad Cs h s) := by
  obtain ⟨Cb, _, hCb⟩ := hζ.exists_bound
  obtain ⟨C, hC, H⟩ := h (max (max (max C₀ C₁) Cs) Cb) c₀
  refine ⟨C, hC, fun B hB => ?_⟩
  obtain ⟨c, hc, N₀, H'⟩ := H B hB
  refine ⟨c, hc, N₀, ?_⟩
  rintro E s ⟨hf, g, hg⟩ hφ hβ hEζ rfl N hN hN2
  exact H' _ (gwk_env_good hζ hCb (hCls _ hf).1 (hCls _ hf).2 hg hφ hβ hEζ) rfl N hN hN2

end ChaosF
