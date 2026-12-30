module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.FinMain
public import ChaosF.Section4.Proofs.TestedProb
public import ChaosF.Gen.EnvGood

/-! # Part F, `main_trajectories`: the transfer `T0` (prefix `trt_`).

From `fin_stop_prop` (the stop of the likelihood at the level `(C+1) p`) and `tested_prob_proof`, a `Tested` event at the
final time `T` has product-law failure probability `≤ 2 e^{-c p}`, and the initial data outside `goodInitial` form a null set. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter
open scoped ENNReal
open ChaosF.BarrierProofs

/-- The density bounds of `ChaosData` are monotone in the constant `C`. -/
theorem trt_chaosData_mono {T pad C C' c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) (hC : C ≤ C') :
    ChaosData T pad C' c f where
  T_pos := h.T_pos
  pad_pos := h.pad_pos
  C_pos := lt_of_lt_of_le h.C_pos hC
  c_pos := h.c_pos
  smooth := h.smooth
  positive := h.positive
  probability := h.probability
  equation := h.equation
  density_derivatives := fun t ht z j hj =>
    (h.density_derivatives t ht z j hj).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  field_score_derivatives := fun t ht z j hj => (h.field_score_derivatives t ht z j hj).trans hC

/-- `T` belongs to the observation mesh (the mesh point `⌈T N^{10}⌉ N^{-10}` is `≥ T`). -/
theorem trt_T_mem_obsMesh (T : ℝ) (N : ℕ) (hN : 1 ≤ N) : T ∈ obsMesh T N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨⌈T * (N : ℝ) ^ 10⌉₊, ?_⟩
  have hinv : (N : ℝ) ^ (-10 : ℝ) = ((N : ℝ) ^ 10)⁻¹ := by
    rw [Real.rpow_neg hNpos.le]
    norm_num
  have hpow : 0 < (N : ℝ) ^ 10 := pow_pos hNpos 10
  have hle : T ≤ ((⌈T * (N : ℝ) ^ 10⌉₊ : ℕ) : ℝ) * ((N : ℝ) ^ 10)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpow]
    exact Nat.le_ceil _
  rw [hinv]
  exact (min_eq_left hle).symm

/-- **T0** (transfer): at the confidence `A`, a `Tested` event at the final time has failure probability `≤ 2 e^{-cp}`,
and the complement of `goodInitial` is null. The constants depend on `ζ, β, T, pad, Cf, cf` only. -/
theorem trt_transfer (hstop : fin_stop_prop) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β)
    (T pad Cf cf : ℝ) (hT : 0 < T) (hpad : 0 < pad) (hCb : CutoffBound Cf ζ) :
    ∃ A C c : ℝ, 0 < A ∧ 0 < C ∧ 0 < c ∧ ∀ mt : ℕ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
      ChaosData T pad Cf cf f → ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Q : (ℝ → Config N) → ℝ → Prop, Tested (N := N) ({ f := f, φ := φ, ζ := ζ, β := β, T := T } : Env) A mt Q →
        productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ = 0 ∧
        productLaw f 0 N {Z | ¬ Q (fun t => particleFlow ζ β t Z) T} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  classical
  obtain ⟨Cs, cs, hCs, hcs, N₁, hN₁⟩ := hstop ζ hζ β hβ T pad Cf cf hT hpad
  have hB : (0 : ℝ) < Cs + 1 := by linarith
  refine ⟨Cs + 1 + 2, 2, min cs 1, by linarith, by norm_num, lt_min hcs zero_lt_one, fun mt => ?_⟩
  obtain ⟨N₂, hN₂⟩ := tested_prob_proof pad (envPotC T pad Cf cf) cf (Cs + 1) (Cs + 1 + 2) hB (by linarith) mt
  refine ⟨max N₁ N₂, fun f φ hf hφ N hNa hN2 Q hQ => ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hNa
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans hNa
  have hn : 1 ≤ N := by omega
  have hnr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_pos_of_pos hnr _
  let E : Env := { f := f, φ := φ, ζ := ζ, β := β, T := T }
  have hE : E.Good pad (envPotC T pad Cf cf) cf := env_good_of_chaos hf le_rfl hφ hζ hβ (hCb.mono (le_envPotC _ _ _ _))
  have hS0 := hN₂ E hE N hNN₂ hN2 Q hQ
  have hLbad := hN₁ f hf N hNN₁ hN2
  have hK : General.FlowKernel (E.K N) := tested_core_flowKernel ζ hζ (Real.rpow_pos_of_pos hnr _)
  -- the initial data outside `goodInitial` form a null set (as in `tested_prob_proof`)
  have hflow := bf_flow_general (E.K N) hK N hn
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hm0 : Measurable (f 0) := (lk_sp_slice_cont hf hmem0).measurable
  have hμ : productLaw f 0 N ≪ (volume : Measure (Config N)) := by
    rw [show productLaw f 0 N = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f 0 (Z i)))
      from CoulombCutoff.initialLaw_eq_withDensity hm0]
    exact withDensity_absolutelyContinuous _ _
  have hnull : productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ = 0 := hμ hflow.2.1
  refine ⟨hnull, ?_⟩
  -- the stop at the level `(C+1) p` is the final time off the likelihood bad set
  have hstopT : ∀ Z : Config N, Z ∉ likelihoodBad ζ β T Cs f →
      General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z = T := by
    intro Z hZ
    have hHpos : 0 < (Cs + 1) * likelihoodScale N := mul_pos hB hp
    obtain ⟨_, hmemI, _, hlev⟩ := stopTime_facts hK hHpos hf hn
    have hmem := hmemI Z
    by_contra hne
    have hlt : General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z < T :=
      lt_of_le_of_ne hmem.2 hne
    have hval := hlev Z hlt
    apply hZ
    refine ⟨General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z, hmem, ?_⟩
    have hlk : likelihood ζ β f (General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z) Z =
        General.likelihood (E.K N) f (General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z) Z := rfl
    rw [hlk, hval, abs_of_pos hHpos]
    nlinarith
  have hcover : {Z : Config N | ¬ Q (fun t => particleFlow ζ β t Z) T} ⊆
      ({Z₀ : Config N | ∃ te ∈ obsMesh T N, te ≤ General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow ζ β t Z₀) te} ∪ likelihoodBad ζ β T Cs f) ∪ (ChaosF.goodInitial ζ β)ᶜ := by
    intro Z hZ
    by_cases hg : Z ∈ ChaosF.goodInitial ζ β
    · by_cases hb : Z ∈ likelihoodBad ζ β T Cs f
      · exact Or.inl (Or.inr hb)
      · refine Or.inl (Or.inl ⟨T, trt_T_mem_obsMesh T N hn, le_of_eq (hstopT Z hb).symm, hZ⟩)
    · exact Or.inr hg
  have hexp1 : -((Cs + 1 + 2) - (Cs + 1) - 1 / 2) * likelihoodScale N ≤ -(min cs 1) * likelihoodScale N := by
    have hmin1 : min cs 1 ≤ 1 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hmin1 hp.le]
  have hexp2 : -cs * likelihoodScale N ≤ -(min cs 1) * likelihoodScale N := by
    have hmincs : min cs 1 ≤ cs := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hmincs hp.le]
  have e1 := Real.exp_le_exp.2 hexp1
  have e2 := Real.exp_le_exp.2 hexp2
  calc productLaw f 0 N {Z : Config N | ¬ Q (fun t => particleFlow ζ β t Z) T}
      ≤ productLaw f 0 N ((({Z₀ : Config N | ∃ te ∈ obsMesh T N, te ≤ General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow ζ β t Z₀) te} ∪ likelihoodBad ζ β T Cs f) ∪ (ChaosF.goodInitial ζ β)ᶜ)) :=
        measure_mono hcover
    _ ≤ productLaw f 0 N ({Z₀ : Config N | ∃ te ∈ obsMesh T N, te ≤ General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow ζ β t Z₀) te} ∪ likelihoodBad ζ β T Cs f) + productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ :=
        measure_union_le _ _
    _ = productLaw f 0 N ({Z₀ : Config N | ∃ te ∈ obsMesh T N, te ≤ General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow ζ β t Z₀) te} ∪ likelihoodBad ζ β T Cs f) := by
        rw [hnull, add_zero]
    _ ≤ productLaw f 0 N {Z₀ : Config N | ∃ te ∈ obsMesh T N, te ≤ General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow ζ β t Z₀) te} + productLaw f 0 N (likelihoodBad ζ β T Cs f) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(Cs + 1 + 2 - (Cs + 1) - 1 / 2) * likelihoodScale N)) +
          ENNReal.ofReal (Real.exp (-cs * likelihoodScale N)) := add_le_add hS0 hLbad
    _ = ENNReal.ofReal (Real.exp (-(Cs + 1 + 2 - (Cs + 1) - 1 / 2) * likelihoodScale N) +
          Real.exp (-cs * likelihoodScale N)) := (ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(min cs 1) * likelihoodScale N)) :=
        ENNReal.ofReal_le_ofReal (by linarith)

end ChaosF.Proofs
