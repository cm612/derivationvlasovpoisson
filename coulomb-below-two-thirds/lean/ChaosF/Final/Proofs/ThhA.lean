module

public import ChaosF.Final.Proofs.ThgE
public import ChaosF.Final.Proofs.TrjNear
public import ChaosF.Final.Proofs.ThdK
public import ChaosF.Final.Proofs.GwkF

/-! # Part F, `I:thermal`: the four inputs of `thg_all_inputs` from the nodes of Section 4 (prefix `thh_`)

Thermal data are base data (`ThermalData.toBaseData`), `log f` is Lipschitz in the position (`ThermalData.logLipX'`) and
`score f - gamma v` has a potential (`pts_pot_of_thermal`).  Hence every thermal datum belongs to a good environment. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos
open ChaosF

theorem thh_cls (γ T pad C₀ c₀ : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
    BaseData T pad (C₀ + |γ|) c₀ f ∧ LogLipX T C₁ f := by
  obtain ⟨C₁, hC₁, h⟩ := ThermalData.logLipX' γ T pad C₀ c₀
  exact ⟨C₁, hC₁, fun f hf => ⟨hf.toBaseData, h f hf⟩⟩

/-- A thermal datum belongs to a good environment, with a constant depending only on `ζ, γ, T, pad, C₀, c₀`. -/
theorem thh_env (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ) :
    ∃ Cf : ℝ, ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∃ (φ : ℝ → ℝ → Phase → Phase) (s : ℝ → Phase → Pos) (h : ℝ → Phase → ℝ),
        ({ f := f, φ := φ, ζ := ζ, β := β, T := T, s := s, h := h } : Env).Good pad Cf c₀ := by
  obtain ⟨Cb, _, hCb⟩ := hζ.exists_bound
  obtain ⟨C₁, _, hcls⟩ := thh_cls γ T pad C₀ c₀
  refine ⟨max (max (max (C₀ + |γ|) C₁) (pts_C (C₀ + |γ|) C₀)) Cb, fun f hf => ?_⟩
  obtain ⟨φ, hφ, _⟩ := dns_referenceFlow_exists_proof (hcls f hf).1
  exact ⟨φ, _, _, gwk_env_good (E := { f := f, φ := φ, ζ := ζ, β := β, T := T }) hζ hCb (hcls f hf).1 (hcls f hf).2
    (pts_pot_of_thermal hf) hφ hβ rfl⟩

theorem thh_near (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (h : ∀ Cf cf a : ℝ, 0 < a → TrjNearStmtZ ζ T pad Cf cf a) (a : ℝ) (ha : 0 < a) :
    gcl_NearStmt ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) a := by
  obtain ⟨Cf, hG⟩ := thh_env ζ hζ β hβ γ T pad C₀ c₀
  obtain ⟨C, hC, mt, N₀, H⟩ := h Cf c₀ a ha
  refine ⟨C, hC, mt, N₀, ?_⟩
  rintro ⟨f, φ', ζ', β', T', s', h'⟩ hf hz hb hT N hN hN2
  obtain ⟨φ, s, g, hE⟩ := hG f hf
  dsimp only at hz hb hT
  subst hz hb hT
  exact H _ hE rfl rfl N hN hN2

theorem thh_small (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (h : ∀ Cf cf a : ℝ, 0 < a → TrjSmallStmt ζ T pad Cf cf a) (a : ℝ) (ha : 0 < a) :
    gcl_SmallStmt ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) a := by
  obtain ⟨Cf, hG⟩ := thh_env ζ hζ β hβ γ T pad C₀ c₀
  obtain ⟨C, hC, mt, N₀, H⟩ := h Cf c₀ a ha
  refine ⟨C, hC, mt, N₀, ?_⟩
  rintro ⟨f, φ', ζ', β', T', s', h'⟩ hf hz hb hT N hN hN2
  obtain ⟨φ, s, g, hE⟩ := hG f hf
  dsimp only at hz hb hT
  subst hz hb hT
  exact H _ hE rfl rfl N hN hN2

end ChaosF.Proofs
