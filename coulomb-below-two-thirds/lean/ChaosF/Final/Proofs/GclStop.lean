module
public import ChaosF.Final.Proofs.GclTested

/-! # GCL part (3): the general transfer `gcl_transfer` (general form of `trt_transfer`).

`gcl_StopProp ζ T Cls` is the likelihood stop for a class `Cls` of densities (in place of `fin_stop_prop`, which is the case
`Cls = ChaosData`, uniform in `β`).  Given the stop for `Cls` and `BaseData` for every `f` in `Cls`, a `Tested` event at the
final time has product-law failure probability `≤ 2 e^{-cp}`.  The proof is that of `trt_transfer`, with `gcl_tested_prob`
and `gcl_stop_facts` in place of `tested_prob_proof` and `stopTime_facts`; the reference flow `φ` is not used (it stays in the
quantifier of the conclusion). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal
open ChaosF.BarrierProofs

/-- The likelihood stop for a class `Cls` of densities: the bad set `likelihoodBad` has product-law probability at most
`e^{-cp}` for all `N` large, uniformly in `β` and in `f ∈ Cls`. -/
def gcl_StopProp (ζ : ℝ → ℝ) (T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw f 0 N (likelihoodBad ζ β T C f) ≤ ENNReal.ofReal (Real.exp (-c * likelihoodScale N))

/-- The final time is an observation time (the mesh point `⌈T N^{10}⌉ N^{-10}` is `≥ T`). -/
theorem gcl_T_mem_obsMesh (T : ℝ) (N : ℕ) (hN : 1 ≤ N) : T ∈ obsMesh T N := by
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

/-- **gcl_transfer**: the general form of `trt_transfer`. -/
theorem gcl_transfer (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad Cf cf f)
    (hstop : gcl_StopProp ζ T Cls) :
    ∃ A C c : ℝ, 0 < A ∧ 0 < C ∧ 0 < c ∧ ∀ mt : ℕ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
      Cls f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Q : (ℝ → Config N) → ℝ → Prop, Tested (N := N) ({ f := f, φ := φ, ζ := ζ, β := β, T := T } : Env) A mt Q →
        productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ = 0 ∧
        productLaw f 0 N {Z | ¬ Q (fun t => particleFlow ζ β t Z) T} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  classical
  obtain ⟨Cs, cs, hCs, hcs, N₁, hN₁⟩ := hstop
  have hB : (0 : ℝ) < Cs + 1 := by linarith
  refine ⟨Cs + 1 + 2, 2, min cs 1, by linarith, by norm_num, lt_min hcs zero_lt_one, fun mt => ?_⟩
  obtain ⟨N₂, hN₂⟩ := gcl_tested_prob pad Cf cf (Cs + 1) (Cs + 1 + 2) hB (by linarith) mt
  refine ⟨max N₁ N₂, fun f φ hf N hNa hN2 Q hQ => ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hNa
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans hNa
  have hn : 1 ≤ N := by omega
  have hnr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_pos_of_pos hnr _
  let E : Env := { f := f, φ := φ, ζ := ζ, β := β, T := T }
  have hD : BaseData T pad Cf cf f := hCls f hf
  have hS0 := hN₂ E hD hζ hβ N hNN₂ hN2 Q hQ
  have hLbad := hN₁ β hβ f hf N hNN₁ hN2
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hnr _
  have hK : General.FlowKernel (E.K N) := tested_core_flowKernel ζ hζ hε
  -- the initial data outside `goodInitial` form a null set (as in `tested_prob_proof`)
  have hflow := bf_flow_general (E.K N) hK N hn
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hD.pad_pos], by linarith [hD.pad_pos, hD.T_pos]⟩
  have hm0 : Measurable (f 0) := (gcl_tr_slice_cont hD hmem0).measurable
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
    obtain ⟨_, hmemI, _, hlev⟩ := gcl_stop_facts hD hζ hε hHpos hn
    have hmem := hmemI Z
    by_contra hne
    have hlt : General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z < T :=
      lt_of_le_of_ne hmem.2 hne
    have hval := hlev Z hlt
    apply hZ
    refine ⟨General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z, hmem, ?_⟩
    have hlk : likelihood ζ β f (General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z) Z =
        General.likelihood (coreForce ζ (E.ε N)) f
          (General.stopTime (coreForce ζ (E.ε N)) f T ((Cs + 1) * likelihoodScale N) Z) Z := rfl
    rw [hlk, hval, abs_of_pos hHpos]
    nlinarith
  have hcover : {Z : Config N | ¬ Q (fun t => particleFlow ζ β t Z) T} ⊆
      ({Z₀ : Config N | ∃ te ∈ obsMesh T N, te ≤ General.stopTime (E.K N) f T ((Cs + 1) * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow ζ β t Z₀) te} ∪ likelihoodBad ζ β T Cs f) ∪ (ChaosF.goodInitial ζ β)ᶜ := by
    intro Z hZ
    by_cases hg : Z ∈ ChaosF.goodInitial ζ β
    · by_cases hb : Z ∈ likelihoodBad ζ β T Cs f
      · exact Or.inl (Or.inr hb)
      · refine Or.inl (Or.inl ⟨T, gcl_T_mem_obsMesh T N hn, le_of_eq (hstopT Z hb).symm, hZ⟩)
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
