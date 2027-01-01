module

public import VPFPChaos.Tracking.F3.SurvivalRef
public import VPFPChaos.Tracking.F3.RefDataCr
public import VPFPChaos.Tracking.Interface.F3

/-!
# Block F3: survival conjuncts from the Volterra inequality under `RefData`

Combines the `RefData` cosh iteration (`trkF3_Cr_iterate_cosh_of_volterra_ref`) with the
`RefData` survival Markov bound (`trkF3_survival_bound_of_Cr_ref`) to obtain, from the
Volterra inequality alone, the two survival conjuncts of `trkF3All` with an explicit
`b > 0` depending only on `C` and `CT`.

Main declaration: `trkF3_survival_of_volterra_ref`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The two survival conjuncts of `trkF3All` follow from the iterated Volterra bound
under `RefData` plus a uniform `1/4`-Hölder time modulus of `E`. -/
theorem trkF3_survival_of_volterra_ref
    (C CT : ℝ) (hC : 0 < C) (hCT : 0 < CT) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
        {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ)
        {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
        {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
        (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
        (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
        (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
        (hnN : (n : ℝ) ≤ (N : ℝ))
        (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
        (CS : ℝ) (hCS : 0 ≤ CS)
        (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
          ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
        {M0 : ℝ} {Z : Config n × Noise n → ℝ → Config n}
        (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
        (hCTge : Real.sqrt C * T ≤ CT)
        (hvol : ∀ t ∈ Icc (0 : ℝ) T,
          trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
            ENNReal.ofReal (C * trkF1_a N * trkF1_L N) +
              ENNReal.ofReal (C * trkF3_r N) *
                trkF3_op (fun s =>
                  trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) s) t),
        ∀ t ∈ Icc (0 : ℝ) T,
          (sampleLaw n fIn W)
              {ω : Config n × Noise n |
                trkF3_survBad φ m N b M0 T E (Z ω) t} ≤
            (N : ℝ≥0∞) *
              (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
                  ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) ∧
          (N : ℝ≥0∞) *
              (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
                  ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) ≤
            ENNReal.ofReal ((N : ℝ) ^ (-10 : ℝ)) := by
  obtain ⟨b, hbpos, hbound⟩ := trkF3_survival_bound_of_Cr_ref C CT hC hCT
  refine ⟨b, hbpos, ?_⟩
  intro T C0 m κ ν L0 C₀' N n φ hφ fIn W E γ hT hm hκ hN hL0 hIn hnlow hnN hData
    CS hCS hTime M0 Z hZ hCTge hvol t ht
  have hCr : trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
      ENNReal.ofReal (C * trkF1_a N * trkF1_L N *
        Real.cosh (CT * Real.sqrt (trkF3_r N))) :=
    trkF3_Cr_iterate_cosh_of_volterra_ref (φ := φ) (m := m) (N := N) (n := n) (b := b)
      (M0 := M0) (T := T) (E := E) (C := C) (CT := CT) hN hnN hData hZ hC hCT hCTge hvol t ht
  exact hbound hφ hT hm hκ hN hL0 hIn hnlow hData CS hCS hTime hZ (M0 := M0) t ht hCr

end VPFPChaos.Tracking.F3
