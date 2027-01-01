module

public import VPFPChaos.Tracking.Interface.X1
public import VPFPChaos.Tracking.Interface.X2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interface X3: `S_{N,p}` on the exceptional event, T3 and T5

This file states the targets of block X3 of `PLAN.md` (frozen TeX lines
742--752 and 784--805) as `trkX3All : Prop`:

* the frozen headline claims `TrackUpperClaim` (T3, upper bound in `eq:track`)
  and `WpClaim` (T5), as literal conjuncts;
* the point tail `||1_{G^c} e_i(T)||_p <= C N^{1/2-1/p}` for `1 < p < 3/2`
  (TeX line 744);
* the pathwise exceptional bound `S_{N,p} <= C N^{1/3} D_*^6 omega^2`
  (TeX lines 800--801);
* the moment bound `E[1_{G^c} omega^{2 p_1}] <= C N^{-1}` with
  `p_1 = (p + 3/2)/2` (TeX line 802);
* the exceptional upper bound `||1_{G^c} S_{N,p}||_p <= C L^6 N^{1/3-1/p_1}`
  (TeX lines 803--804).

The definitions of `tau`, `Mollifier`, `D_*`, `omega` are imported from the
same-family interfaces `X1` and `X2`; no generic unprefixed names are added.
The file only defines propositions (`def ... : Prop`); there are no proofs.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- `p_1 = (p + 3/2)/2` of TeX line 801. -/
noncomputable def trkX3_p1 (p : ℝ) : ℝ :=
  (p + 3 / 2) / 2

/-- **Point tail on the exceptional event** (TeX line 744): for `1 < p < 3/2`,
`||1_{G^c} e_i(T)||_p <= C N^{1/2 - 1/p}`. -/
def trkX3PointTail : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkX1_Mollifier φ →
      ∃ M0 : ℝ, 0 < M0 ∧ ∃ b : ℝ, 0 < b ∧ ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
        ∀ p : ℝ, 1 < p → p < 3 / 2 → ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
            ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
              (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              IsData T C0 m κ ν fIn W E γ →
              ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
                ∀ i : Fin N,
                  lpNorm (sampleLaw N fIn W) p
                      (fun ω => Set.indicator
                        {ω : Config N × Noise N |
                          trkX1_tau φ m N b M0 T E (Z ω) ≤ T}
                        (fun ω => ⨆ s ∈ Icc (0 : ℝ) T, dev Z γ ω i s) ω)
                    ≤ ENNReal.ofReal (C * (N : ℝ) ^ (1 / 2 - 1 / p))

/-- **Pathwise bound of `S_{N,p}` on the exceptional event** (TeX lines 800--801):
`S_{N,p} <= C N^{1/3} D_*^6 omega^2` on `{tau <= T}`. -/
def trkX3PathwiseS : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkX1_Mollifier φ →
      ∃ M0 : ℝ, 0 < M0 ∧ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧
        ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
          ∀ p : ℝ, 1 < p → p < 3 / 2 → ∃ C : ℝ, 0 < C ∧
            ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
              ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
                (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
                IsData T C0 m κ ν fIn W E γ →
                ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
                  ∀ᵐ ω ∂(sampleLaw N fIn W),
                    trkX1_tau φ m N b M0 T E (Z ω) ≤ T →
                      trackSup p T Z γ ω ≤
                        ENNReal.ofReal (C * (N : ℝ) ^ (1 / 3 : ℝ))
                          * (trkX2_D c T N ν γ Z ω) ^ (6 : ℕ)
                          * (trkX2_omega (trkX2_initX ω)) ^ (2 : ℕ)

/-- **Moment of `omega` on the exceptional event** (TeX line 802):
`E[1_{G^c} omega^{2 p_1}] <= C N^{-1}` with `p_1 = (p+3/2)/2`. -/
def trkX3OmegaMoment : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkX1_Mollifier φ →
      ∃ M0 : ℝ, 0 < M0 ∧ ∃ b : ℝ, 0 < b ∧ ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
        ∀ p : ℝ, 1 < p → p < 3 / 2 → ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
            ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
              (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              IsData T C0 m κ ν fIn W E γ →
              ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
                ∫⁻ ω, Set.indicator
                    {ω : Config N × Noise N | trkX1_tau φ m N b M0 T E (Z ω) ≤ T}
                    (fun ω => (trkX2_omega (trkX2_initX ω)) ^ (2 * trkX3_p1 p)) ω
                  ∂(sampleLaw N fIn W)
                ≤ ENNReal.ofReal (C * (N : ℝ)⁻¹)

/-- **Exceptional upper bound for `S_{N,p}`** (TeX lines 803--804):
`||1_{G^c} S_{N,p}||_p <= C_p L^6 N^{1/3 - 1/p_1}`, `p_1 = (p+3/2)/2`. -/
def trkX3ExceptionalSUp : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkX1_Mollifier φ →
      ∃ M0 : ℝ, 0 < M0 ∧ ∃ b : ℝ, 0 < b ∧ ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
        ∀ p : ℝ, 1 < p → p < 3 / 2 → ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
            ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
              (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              IsData T C0 m κ ν fIn W E γ →
              ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
                lpNorm (sampleLaw N fIn W) p
                    (fun ω => Set.indicator
                      {ω : Config N × Noise N |
                        trkX1_tau φ m N b M0 T E (Z ω) ≤ T}
                      (trackSup p T Z γ) ω)
                  ≤ ENNReal.ofReal
                      (C * (trkX2_L N) ^ (6 : ℕ)
                        * (N : ℝ) ^ (1 / 3 - 1 / trkX3_p1 p))

/-- **Block X3.** The frozen headline claims `TrackUpperClaim` (T3) and `WpClaim` (T5),
followed by the exceptional-event bounds of TeX lines 742--752 and 784--805. -/
def trkX3All : Prop :=
  TrackUpperClaim ∧ WpClaim ∧ trkX3PointTail ∧ trkX3PathwiseS
    ∧ trkX3OmegaMoment ∧ trkX3ExceptionalSUp

end VPFPChaos.Tracking.Interface
