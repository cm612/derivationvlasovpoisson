module

public import VPFPChaos.Tracking.F3.SurvivalMarkov
public import VPFPChaos.Tracking.F3.SurvBound
public import VPFPChaos.Tracking.F3.SurvMarkovClosed
public import VPFPChaos.Tracking.F3.ChiMeasRef
public import VPFPChaos.Tracking.F3.MeasurabilityRef
public import VPFPChaos.Tracking.F3.ContinuityRef
public import VPFPChaos.Tracking.RefData

/-!
# Block F3: survival Markov bound under `RefData`

We supply the a.e. measurability of `c_i(t)` and `χ_t` along a.e. solutions from the
canonical solution and the rational characterization of `t < τ` for `trkP3_RefData` plus
an explicit uniform `1/4`-Hölder time modulus of `E`, and then instantiate
`trkF3_survBad_markov`.  This yields the two survival conjuncts of `trkF3All` under
`RefData` from the `C_r` bound.

Main declarations: `trkF3_c_aemeasurable_ref`,
`trkF3_survBad_markov_closed_ref`, `trkF3_survival_bound_of_Cr_ref`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A.e. measurability of `c_i(t)` along an a.e. solution under the F3 range assumptions. -/
lemma trkF3_c_aemeasurable_ref
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (i : Fin n) :
    AEMeasurable (fun ω : Config n × Noise n =>
      trkF1_c φ (trkF1_a N) N E (Z ω) t i) (sampleLaw n fIn W) := by
  have hslice := trkF3_Z_slice_aemeasurable_ref hT hN hL0 hIn hnlow hData hZ ht
  have hapos : 0 < trkF1_a N := VPFPChaos.Tracking.F2.trkF2_a_pos N hN
  have hKacont : Continuous (trkF1_Ka φ (trkF1_a N)) :=
    trkF3_Ka_continuous φ hφ hapos
  have hEcont : Continuous (fun x : Pos => E t x) :=
    trkF3_E_continuous_space_of_refdata hData ht
  let F : Config n → Pos := fun z =>
    (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((z i).1 - (z j).1)
      - E t (z i).1
  have hFcont : Continuous F := by
    have hzi : Continuous (fun z : Config n => (z i).1) :=
      continuous_fst.comp (continuous_apply i)
    have hsum : Continuous (fun z : Config n =>
        ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((z i).1 - (z j).1)) := by
      refine trkF3_continuous_finset_sum (s := Finset.univ) fun j _ => ?_
      exact hKacont.comp (hzi.sub (continuous_fst.comp (continuous_apply j)))
    have hE : Continuous (fun z : Config n => E t (z i).1) := hEcont.comp hzi
    exact (hsum.const_smul (N : ℝ)⁻¹).sub hE
  have hcomp := hFcont.measurable.comp_aemeasurable hslice
  refine hcomp.congr ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  unfold F trkF1_c trkF1_D
  rfl

/-- The survival Markov bound with the measurability hypothesis discharged for a.e.
solutions under the F3 range assumptions. -/
theorem trkF3_survBad_markov_closed_ref
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (sampleLaw n fIn W)
        {ω : Config n × Noise n | trkF3_survBad φ m N b M0 T E (Z ω) t} ≤
      (N : ℝ≥0∞) *
        (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
            ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  have hχ : AEMeasurable (fun ω : Config n × Noise n =>
      trkF1_chi φ m N b M0 T E (Z ω) t) P :=
    trkF3_chi_aemeasurable_ref hφ hT hm hκ hN hL0 hIn hnlow hData CS hCS hTime hZ (b := b) (M0 := M0) t ht
  have hc : ∀ i : Fin n, AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖) P := by
    intro i
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((trkF3_c_aemeasurable_ref hφ hT hN hL0 hIn hnlow hData hZ ht i).norm)
  have hvec : AEMeasurable (fun ω : Config n × Noise n => fun i : Fin n =>
      ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖) P :=
    AEMeasurable.of_eval hc
  have hell : AEMeasurable (fun ω : Config n × Noise n =>
      trkF3_ellNorm N (trkF3_r N) (fun i : Fin n =>
        ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)) P :=
    (trkF3_measurable_ellNorm N n (trkF3_r N)).aemeasurable.comp_aemeasurable hvec
  have hofRealχ : AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hχ
  have hprod : AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
        trkF3_ellNorm N (trkF3_r N) (fun i : Fin n =>
          ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)) P :=
    hofRealχ.mul hell
  have hmeas : AEMeasurable (fun ω : Config n × Noise n =>
      (ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
        trkF3_ellNorm N (trkF3_r N) (fun i : Fin n =>
          ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)) ^
          (trkF3_r N)) P :=
    hprod.pow_const (trkF3_r N)
  exact trkF3_survBad_markov φ m N b M0 T E Z t hN hb hmeas


/-- Both survival conjuncts of `trkF3All` from an iterated `C_r` bound: for any constants
`C, CT > 0` there is `b > 0` such that the Markov bound and its `N^{-10}` consequence hold
at every `t ∈ [0,T]`. -/
theorem trkF3_survival_bound_of_Cr_ref
    (C CT : ℝ) (hC : 0 < C) (hCT : 0 < CT) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
        {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ)
        {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
        {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
        (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
        (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
        (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
        (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
        (CS : ℝ) (hCS : 0 ≤ CS)
        (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
          ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
        {Z : Config n × Noise n → ℝ → Config n}
        (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
        {M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
        trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
          ENNReal.ofReal (C * trkF1_a N * trkF1_L N *
            Real.cosh (CT * Real.sqrt (trkF3_r N))) →
        (sampleLaw n fIn W)
            {ω : Config n × Noise n | trkF3_survBad φ m N b M0 T E (Z ω) t} ≤
          (N : ℝ≥0∞) *
            (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
                ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) ∧
          (N : ℝ≥0∞) *
            (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
                ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) ≤
            ENNReal.ofReal ((N : ℝ) ^ (-10 : ℝ)) := by
  obtain ⟨b, hbpos, hb⟩ := trkF3_surv_bound_of_Cr hC hCT
  refine ⟨b, hbpos, ?_⟩
  intro T C0 m κ ν L0 C₀' N n φ hφ fIn W E γ hT hm hκ hN hL0 hIn hnlow hData CS hCS hTime Z hZ
    M0 t ht hCr
  have hmarkov := trkF3_survBad_markov_closed_ref hφ hT hm hκ hN hL0 hIn hnlow hData CS hCS hTime hZ
    (b := b) (M0 := M0) hbpos ht
  exact ⟨hmarkov, hb N hN (trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) hCr⟩

end VPFPChaos.Tracking.F3
