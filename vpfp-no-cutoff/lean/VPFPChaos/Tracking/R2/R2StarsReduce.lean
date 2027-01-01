module

public import VPFPChaos.Tracking.R2.R2StarsTail
public import VPFPChaos.Tracking.R2.R2RefLaw
public import VPFPChaos.Tracking.R2.R2StarMeasurable

/-!
# Block R2: reduction of `trkR2Stars` to explicit star moment bounds

This file states the remaining analytic obligation for `trkR2Stars` as an explicit
proposition `trkR2StarMomentBounds` (adaptedness plus a `q`-th moment bound for the
star weight at `q = ⌈log(e+N)⌉`, for both the interacting and the reference
configuration), and proves that it implies the frozen interface target
`trkR2Stars` using the Markov reduction `trkR2_stars_tail_of_moment`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal BigOperators

open VPFPChaos.Tracking.Interface

/-- The remaining analytic star-moment obligation behind `trkR2Stars`: with
`q = ⌈log(e+N)⌉`, the interacting star weight is a.e. measurable and both the
interacting and reference star weights have `q`-th moment bounded by
`(C_m · trkR2StarRHS C N h j)^q`.  (Adaptedness of the reference star weight is
proved unconditionally in `R2StarMeasurable`.) -/
def trkR2StarMomentBounds : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkR1IsMollifier φ →
      ∀ (M M0 : ℝ), 0 < M → 0 < M0 →
        ∀ (b : ℝ), 0 < b →
          ∃ L0 : ℝ, 0 < L0 ∧ 2 * b + 1 < L0 ∧
            ∃ Cstar C Cm : ℝ, 0 < Cstar ∧ 0 < C ∧ 0 < Cm ∧
              ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
                ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
                  (E : ℝ → Pos → Pos)
                  (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
                  IsData T C0 m κ ν fIn W E γ →
                  ∀ Z : Config N × Noise N → ℝ → Config N,
                    Solves T ν fIn W Z →
                    ∀ t ∈ Icc (0 : ℝ) T,
                      ∀ (h : ℝ) (j : ℕ), (N : ℝ)⁻¹ ≤ h →
                        h ≤ Cstar * trkR1Ell N * (trkR1LogN N) ^ (1 / 3 : ℝ) →
                        1 ≤ j →
                        let q : ℕ := Nat.ceil (trkR1LogN N)
                        AEMeasurable (fun ω : Config N × Noise N =>
                            ENNReal.ofReal (trkR2StarLHS N h (trkR2X Z ω t) j))
                          (sampleLaw N fIn W) ∧
                        (∫⁻ ω, (ENNReal.ofReal
                            (trkR2StarLHS N h (trkR2X Z ω t) j)) ^ (q : ℝ)
                          ∂(sampleLaw N fIn W)) ≤
                          ENNReal.ofReal
                            ((Cm * trkR2StarRHS C N h j) ^ (q : ℝ)) ∧
                        (∫⁻ ω, (ENNReal.ofReal
                            (trkR2StarLHS N h (trkR2Y γ ω t) j)) ^ (q : ℝ)
                          ∂(sampleLaw N fIn W)) ≤
                          ENNReal.ofReal
                            ((Cm * trkR2StarRHS C N h j) ^ (q : ℝ))

/-- The frozen star-count target `trkR2Stars` follows from the explicit moment
bounds `trkR2StarMomentBounds`. -/
theorem trkR2Stars_of_momentBounds (hM : trkR2StarMomentBounds) :
    trkR2Stars := by
  intro T C0 m κ hT hm hκ φ hφ M M0 hMpos hM0 b hb
  obtain ⟨L0, hL0, hL0b, Cstar, C, Cm, hCstar, hC, hCm, hbound⟩ :=
    hM T C0 m κ hT hm hκ φ hφ M M0 hMpos hM0 b hb
  refine ⟨L0, hL0, hL0b, Cstar, Cm * Real.exp 13, C, 1, hCstar, ?_, hC, ?_, ?_⟩
  · positivity
  · norm_num
  · intro N ν hN hRange fIn W E γ hD Z hSol t ht h j hlow hhigh hj
    have hN1 : 1 ≤ N := by omega
    have hh : 0 < h := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hinv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
      exact lt_of_lt_of_le hinv hlow
    obtain ⟨hXae, hXmom, hYmom⟩ :=
      hbound N ν hN hRange fIn W E γ hD Z hSol t ht h j hlow hhigh hj
    have hYae : AEMeasurable (fun ω : Config N × Noise N =>
        ENNReal.ofReal (trkR2StarLHS N h (trkR2Y γ ω t) j))
        (sampleLaw N fIn W) :=
      trkR2_ref_starLHS_aemeasurable hD ht h j
    let q : ℕ := Nat.ceil (trkR1LogN N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogNle : Real.log (N : ℝ) ≤ trkR1LogN N := by
      unfold trkR1LogN
      refine Real.log_le_log hNpos ?_
      have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      linarith
    have hceil : trkR1LogN N ≤ (q : ℝ) := Nat.le_ceil _
    have hq : Real.log (N : ℝ) ≤ (q : ℝ) := le_trans hlogNle hceil
    have hqpos : 0 < q := by
      have hlogNpos : 0 < Real.log (N : ℝ) := by
        refine Real.log_pos ?_
        exact_mod_cast (by omega : 1 < N)
      have hqreal : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hlogNpos hq
      exact_mod_cast hqreal
    -- X half
    have hXtail := trkR2_stars_tail_of_moment (P := sampleLaw N fIn W)
      (X := fun ω => trkR2X Z ω t)
      hN hh hC hj hXae hCm hqpos hq hXmom
    have hXsub : {ω : Config N × Noise N |
        trkR2Good φ m N b M0 T E Z ω ∧
          (Cm * Real.exp 13) * trkR2StarRHS C N h j <
            trkR2StarLHS N h (trkR2X Z ω t) j} ⊆
        {ω : Config N × Noise N |
          (Cm * Real.exp 13) * trkR2StarRHS C N h j <
            trkR2StarLHS N h (trkR2X Z ω t) j} := by
      intro ω hω; exact hω.2
    have hXfinal : (sampleLaw N fIn W) {ω : Config N × Noise N |
        trkR2Good φ m N b M0 T E Z ω ∧
          (Cm * Real.exp 13) * trkR2StarRHS C N h j <
            trkR2StarLHS N h (trkR2X Z ω t) j} ≤
        ENNReal.ofReal (1 * (N : ℝ) ^ (-12 : ℝ)) := by
      simpa using le_trans (measure_mono hXsub) hXtail
    -- Y half
    have hYtail := trkR2_stars_tail_of_moment (P := sampleLaw N fIn W)
      (X := fun ω => trkR2Y γ ω t)
      hN hh hC hj hYae hCm hqpos hq hYmom
    have hYsub : {ω : Config N × Noise N |
        trkR2Good φ m N b M0 T E Z ω ∧
          (Cm * Real.exp 13) * trkR2StarRHS C N h j <
            trkR2StarLHS N h (trkR2Y γ ω t) j} ⊆
        {ω : Config N × Noise N |
          (Cm * Real.exp 13) * trkR2StarRHS C N h j <
            trkR2StarLHS N h (trkR2Y γ ω t) j} := by
      intro ω hω; exact hω.2
    have hYfinal : (sampleLaw N fIn W) {ω : Config N × Noise N |
        trkR2Good φ m N b M0 T E Z ω ∧
          (Cm * Real.exp 13) * trkR2StarRHS C N h j <
            trkR2StarLHS N h (trkR2Y γ ω t) j} ≤
        ENNReal.ofReal (1 * (N : ℝ) ^ (-12 : ℝ)) := by
      simpa using le_trans (measure_mono hYsub) hYtail
    exact ⟨hXfinal, hYfinal⟩

end VPFPChaos.Tracking.R2
