module

public import ChaosF.Final.Proofs.WeaSplit
public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.FinMain
public import ChaosF.Section4.Proofs.TestedProb

/-! # Job W: `wea_main`, the weak observable from the work bound (prefix `wea_`)

`wea_mainG` is the conclusion of `main_weak` for every datum of a class `Cls` of `BaseData`, from `WeakWorkStmtG`;
`wea_main` is the same statement for `ChaosData` (`Extras.lean`, verbatim), from `WeakWorkStmt`. The steps are:
* `wea_det` (`WeaSplit.lean`): deterministic identity on the collision-free good set;
* `wea_null`: the product law of the datum charges the complement of `goodInitial` by `0` (paper L394-408; proved as
  in `TrjTransfer.lean`, from `bf_flow_general` and absolute continuity of the product law). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The time slice of a base datum is continuous (copy of `lk_sp_slice_cont` for `BaseData`). -/
theorem wea_slice_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hc : Continuous (fun z : Phase => ((t, z) : ℝ × Phase)) := continuous_const.prodMk continuous_id
  exact h.comp_continuous hc (fun z => ⟨ht, mem_univ z⟩)

/-- The product law charges the complement of the good set by `0`. Source: `TrjTransfer.lean` (`hμ hflow.2.1`,
from `bf_flow_general` and absolute continuity). The import conflict is gone: `Setting/General` no longer imports
`Final/Extras`. -/
theorem wea_null (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : BaseData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) :
    productLaw f 0 N {Z : Config N | Z ∉ goodInitial ζ β} = 0 := by
  classical
  let E : Env := { f := f, φ := fun _ _ z => z, ζ := ζ, β := β, T := T }
  have hn : 1 ≤ N := by omega
  have hnr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hK : General.FlowKernel (E.K N) := ChaosF.Proofs.tested_core_flowKernel ζ hζ (Real.rpow_pos_of_pos hnr _)
  have hflow := ChaosF.BarrierProofs.bf_flow_general (E.K N) hK N hn
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hm0 : Measurable (f 0) := (wea_slice_cont hf hmem0).measurable
  have hμ : productLaw f 0 N ≪ (volume : Measure (Config N)) := by
    rw [show productLaw f 0 N = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f 0 (Z i)))
      from CoulombCutoff.initialLaw_eq_withDensity hm0]
    exact withDensity_absolutelyContinuous _ _
  have hnull : productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ = 0 := hμ hflow.2.1
  exact hnull

/-- **`wea_mainG`**: the conclusion of `main_weak` for every datum of a class `Cls` (from `WeakWorkStmtG`). -/
theorem wea_mainG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hT : 0 < T) (hpad : 0 < pad) (hK : 0 < K)
    (hW : WeakWorkStmtG ζ β T pad K Cls) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨Cw, C₁, c₁, hCw, hC₁, hc₁, hW'⟩ := hW
  obtain ⟨C0, hC0, hdet⟩ := wea_det ζ hζ β hβ T pad C₀ c₀ K hT hpad hK
  have hCm : 0 < C₁ + (Cw + C0) := by linarith
  refine ⟨C₁ + (Cw + C0), c₁, hCm, hc₁, ?_⟩
  intro f hf φ hφ N hN
  have hsub : {Z₀ : Config N | ¬ WeakGood ζ β T (C₁ + (Cw + C0)) f φ Z₀} ⊆
      {Z₀ : Config N | ¬ WeakWorkGood ζ β T Cw f φ Z₀} ∪ {Z : Config N | Z ∉ goodInitial ζ β} := by
    intro Z hZ
    by_cases hg : Z ∈ goodInitial ζ β
    · left
      intro hw
      apply hZ
      intro t ht
      have hG := hdet f (hCls f hf) φ hφ N hN Cw Z hg hw t ht
      refine le_trans hG ?_
      have hp : 0 ≤ likelihoodScale N := by
        unfold likelihoodScale
        exact Real.rpow_nonneg (by positivity) _
      have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      have hle : (Cw + C0) * likelihoodScale N / N ≤ (C₁ + (Cw + C0)) * likelihoodScale N / N := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hp
      exact hle
    · right
      exact hg
  have hnull := wea_null ζ hζ β T pad C₀ c₀ f (hCls f hf) N hN
  calc (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T (C₁ + (Cw + C0)) f φ Z₀}
      ≤ (productLaw f 0 N) ({Z₀ : Config N | ¬ WeakWorkGood ζ β T Cw f φ Z₀} ∪
          {Z : Config N | Z ∉ goodInitial ζ β}) := measure_mono hsub
    _ ≤ (productLaw f 0 N) {Z₀ : Config N | ¬ WeakWorkGood ζ β T Cw f φ Z₀} +
          (productLaw f 0 N) {Z : Config N | Z ∉ goodInitial ζ β} := measure_union_le _ _
    _ = (productLaw f 0 N) {Z₀ : Config N | ¬ WeakWorkGood ζ β T Cw f φ Z₀} := by rw [hnull, add_zero]
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * likelihoodScale N)) := hW' f hf φ hφ N hN
    _ ≤ ENNReal.ofReal ((C₁ + (Cw + C0)) * Real.exp (-c₁ * likelihoodScale N)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- **`wea_main`**: the conclusion of `main_weak`, from the work bound `WeakWorkStmt` (the open input). -/
theorem wea_main (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK : 0 < K)
    (hW : WeakWorkStmt ζ β T pad C₀ c₀ K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) :=
  wea_mainG ζ hζ β hβ T pad C₀ c₀ K (fun f => ChaosData T pad C₀ c₀ f) (fun f h => h.toBaseData)
    hT hpad hK hW

end ChaosF
