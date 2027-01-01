module

public import VPFPChaos.Tracking.X2.MartingaleMajorant
public import VPFPChaos.Tracking.X2.DstarComponentSpeed
public import VPFPChaos.Tracking.X2.BudgetGrowth
public import VPFPChaos.Tracking.X2.PathContinuity

/-!
# X2: PartBound adapters for the two martingale summands

This file fits the measurable dyadic majorants and `lpNorm` budgets of
`MartingaleMajorant.lean` into the six-part `trkX2PartBound` contract of
`DstarAssembly.lean`.  The two remaining analytic inputs are kept explicit as
predicates:

* `trkX2MeshHypHJ` / `trkX2MeshHypE`: the per-component and total-energy
  `trkX2_MartMeshHyp` packages at the dyadic mesh of `[0,T]`;
* `trkX2ContHJ` / `trkX2ContE`: almost-everywhere continuity of the pathwise
  martingale functionals on `[0,T]`.

`trkX2PartBound_four` proves summand 4 (maximal component `sqrt(H_J)`
martingale before the `R/4` stop) and `trkX2PartBound_five` proves summand 5
(maximal `sqrt(1 + E)` martingale on `[0,T]`).  The growth estimates of
`BudgetGrowth.lean` replace the raw budgets by `C * log(e + N)` exactly as
required by `trkX2PartBound`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- Mesh hypothesis package for the component `sqrt(H_J)` martingales at the
dyadic mesh of `[0,T]`, with bracket rate `2`. -/
def trkX2MeshHypHJ (T C0 m κ c L0 : ℝ) : Prop :=
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
    ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
      (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      IsData T C0 m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∀ i : Fin N, trkX2_MartMeshHyp N (Real.toNNReal T) (sampleLaw N fIn W)
          (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) 2

/-- A.e. continuity package for the component `sqrt(H_J)` martingales. -/
def trkX2ContHJ (T C0 m κ c L0 : ℝ) : Prop :=
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
    ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
      (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      IsData T C0 m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N,
          ContinuousOn (fun t => trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω)
            (Icc (0 : ℝ) T)

/-- Mesh hypothesis package for the total-energy `sqrt(1 + E)` martingale at
the dyadic mesh of `[0,T]`, with bracket rate `1`. -/
def trkX2MeshHypE (T C0 m κ L0 : ℝ) : Prop :=
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
    ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
      (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      IsData T C0 m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        trkX2_MartMeshHyp N (Real.toNNReal T) (sampleLaw N fIn W)
          (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) 1

/-- A.e. continuity package for the total-energy `sqrt(1 + E)` martingale. -/
def trkX2ContE (T C0 m κ L0 : ℝ) : Prop :=
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
    ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
      (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      IsData T C0 m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∀ᵐ ω ∂(sampleLaw N fIn W),
          ContinuousOn (fun t =>
            trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω)
            (Icc (0 : ℝ) T)

/-- Summand 4 (maximal stopped `sqrt(H_J)` martingale) satisfies the
`trkX2PartBound` contract under the explicit mesh and continuity packages. -/
theorem trkX2PartBound_four (T C0 m κ c L0 : ℝ)
    (hmesh : trkX2MeshHypHJ T C0 m κ c L0)
    (hcontAll : trkX2ContHJ T C0 m κ c L0) :
    trkX2PartBound T C0 m κ c L0 (4 : Fin 6) := by
  intro hT hm hκ r hr
  have hVpos : 0 < 2 * T := by linarith [show 0 < T from hT, show (0 : ℝ) < 2 by norm_num]
  obtain ⟨C, hCpos, hCbound⟩ := trkX2_logMaxBudget_le (r := r) (V := 2 * T) hr hVpos
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  have hNpos : 0 < N := by omega
  have hTnn : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
  have hWprob : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hData.mass
  have hPprob : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    infer_instance
  have hHJ := hmesh N ν hN hRange fIn W E γ hData Z hSol
  have hcont := hcontAll N ν hN hRange fIn W E γ hData Z hSol
  let g : Config N × Noise N → ℝ≥0∞ :=
    trkX2_martHJMaxDya N (Real.toNNReal T) ν (trkX2_R c N) Z
  have hgmeas : Measurable g :=
    trkX2_martHJMaxDya_measurable (N := N) (Tnn := Real.toNNReal T)
      (P := sampleLaw N fIn W) (ν := ν) (R := trkX2_R c N) (C := 2)
      (Z := Z) hHJ
  have hgmaj : (fun ω : Config N × Noise N =>
      trkX2_Dpart c T ν N γ Z (4 : Fin 6) ω) ≤ᵐ[sampleLaw N fIn W] g := by
    have h := trkX2_martHJ_stopped_le_MaxDya_ae (N := N)
      (Tnn := Real.toNNReal T) (P := sampleLaw N fIn W) (ν := ν) (c := c)
      (T := T) (Z := Z) hTnn hT hcont
    refine h.mono fun ω hω => ?_
    simpa [trkX2_Dpart, trkX2_Dterm4, g] using hω
  have hlp : lpNorm (sampleLaw N fIn W) r g ≤
      ENNReal.ofReal (trkX2_logMaxBudget r (2 * T) N) :=
    trkX2_martHJMaxDya_lpNorm_C2 (N := N) (Tnn := Real.toNNReal T)
      (P := sampleLaw N fIn W) (ν := ν) (R := trkX2_R c N) (T := T) (Z := Z)
      hNpos hTnn hT hHJ hcont hr
  have hbud0 : 0 ≤ trkX2_logMaxBudget r (2 * T) N :=
    Real.rpow_nonneg (trkX2_logMaxMomentBound_nonneg hr hVpos N) _
  have hlin := trkX2_lintegral_rpow_le_of_lpNorm_le (P := sampleLaw N fIn W)
    (f := g) (r := r) (B := trkX2_logMaxBudget r (2 * T) N)
    (by linarith) hbud0 hlp
  have hpowle : (trkX2_logMaxBudget r (2 * T) N) ^ r ≤
      (C * trkX2_L N) ^ r :=
    Real.rpow_le_rpow hbud0 (hCbound N) (by linarith)
  exact ⟨g, hgmeas, hgmaj, hlin.trans (ENNReal.ofReal_le_ofReal hpowle)⟩

/-- Summand 5 (maximal `sqrt(1 + E)` martingale) satisfies the
`trkX2PartBound` contract under the explicit mesh and continuity packages. -/
theorem trkX2PartBound_five (T C0 m κ c L0 : ℝ)
    (hmesh : trkX2MeshHypE T C0 m κ L0)
    (hcontAll : trkX2ContE T C0 m κ L0) :
    trkX2PartBound T C0 m κ c L0 (5 : Fin 6) := by
  intro hT hm hκ r hr
  have hVpos : 0 < 1 * T := by linarith [show 0 < T from hT]
  obtain ⟨C, hCpos, hCbound⟩ :=
    trkX2_gaussMomentBudget_le_mul_L (r := r) (V := 1 * T) hr hVpos
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  have hTnn : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
  have hWprob : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hData.mass
  have hPprob : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    infer_instance
  have hE := hmesh N ν hN hRange fIn W E γ hData Z hSol
  have hcont := hcontAll N ν hN hRange fIn W E γ hData Z hSol
  let g : Config N × Noise N → ℝ≥0∞ :=
    trkX2_dyadicSup N (Real.toNNReal T)
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z)
  have hgmeas : Measurable g :=
    trkX2_dyadicSup_measurable_of_hyp (N := N) (Tnn := Real.toNNReal T)
      (P := sampleLaw N fIn W) (M := trkX2_martFunc ν
        (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) (C := 1) hE
  have hgmaj : (fun ω : Config N × Noise N =>
      trkX2_Dpart c T ν N γ Z (5 : Fin 6) ω) ≤ᵐ[sampleLaw N fIn W] g := by
    have heq := trkX2_martE_eq_dya_ae (N := N) (Tnn := Real.toNNReal T)
      (P := sampleLaw N fIn W) (ν := ν) (T := T) (Z := Z) hTnn hT hcont
    refine heq.mono fun ω hω => ?_
    change trkX2_Dpart c T ν N γ Z (5 : Fin 6) ω ≤ g ω
    have hle : trkX2_Dpart c T ν N γ Z (5 : Fin 6) ω =
        trkX2_supOn (trkX2_martFunc ν
          (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) T ω := by
      simp [trkX2_Dpart, trkX2_Dterm5, trkX2_supOn, trkX2_martFunc]
    rw [hle, hω]
  have hlp : lpNorm (sampleLaw N fIn W) r g ≤
      ENNReal.ofReal (trkX2_gaussMomentBudget r (1 * T)) :=
    trkX2_martE_dyaSup_lpNorm (N := N) (Tnn := Real.toNNReal T)
      (P := sampleLaw N fIn W) (ν := ν) (T := T) (Z := Z)
      hTnn hT hE hr hcont
  have hbud0 : 0 ≤ trkX2_gaussMomentBudget r (1 * T) :=
    trkX2_gaussMomentBudget_nonneg hr hVpos
  have hlin := trkX2_lintegral_rpow_le_of_lpNorm_le (P := sampleLaw N fIn W)
    (f := g) (r := r) (B := trkX2_gaussMomentBudget r (1 * T))
    (by linarith) hbud0 hlp
  have hpowle : (trkX2_gaussMomentBudget r (1 * T)) ^ r ≤
      (C * trkX2_L N) ^ r :=
    Real.rpow_le_rpow hbud0 (hCbound N) (by linarith)
  exact ⟨g, hgmeas, hgmaj, hlin.trans (ENNReal.ofReal_le_ofReal hpowle)⟩

/-- The component martingale continuity package holds unconditionally for every solution. -/
theorem trkX2ContHJ_proved (T C0 m κ c L0 : ℝ) : trkX2ContHJ T C0 m κ c L0 := by
  intro N ν hN hRange fIn W E γ hData Z hSol
  exact trkX2_solves_martHJ_continuousOn_ae hSol c

/-- The total-energy martingale continuity package holds unconditionally for every solution. -/
theorem trkX2ContE_proved (T C0 m κ L0 : ℝ) : trkX2ContE T C0 m κ L0 := by
  intro N ν hN hRange fIn W E γ hData Z hSol
  exact trkX2_solves_martE_continuousOn_ae hSol

/-- Summand 4 satisfies `trkX2PartBound` from the mesh hypotheses alone; the
a.e. continuity input is discharged by `trkX2ContHJ_proved`. -/
theorem trkX2PartBound_four_of_mesh (T C0 m κ c L0 : ℝ)
    (hmesh : trkX2MeshHypHJ T C0 m κ c L0) :
    trkX2PartBound T C0 m κ c L0 (4 : Fin 6) :=
  trkX2PartBound_four T C0 m κ c L0 hmesh (trkX2ContHJ_proved T C0 m κ c L0)

/-- Summand 5 satisfies `trkX2PartBound` from the mesh hypotheses alone; the
a.e. continuity input is discharged by `trkX2ContE_proved`. -/
theorem trkX2PartBound_five_of_mesh (T C0 m κ c L0 : ℝ)
    (hmesh : trkX2MeshHypE T C0 m κ L0) :
    trkX2PartBound T C0 m κ c L0 (5 : Fin 6) :=
  trkX2PartBound_five T C0 m κ c L0 hmesh (trkX2ContE_proved T C0 m κ L0)

/-- Block X2 follows from the two explicit mesh-hypothesis packages and the
component-tail ratio condition; this is the exact remaining analytic obligation
after the path-continuity and budget-growth adapters of this file. -/
theorem trkX2All_of_meshHyp
    (hopen : ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
        trkX2_compTailRatio C0 κ c ≤ 1 / 2 ∧
        trkX2MeshHypHJ T C0 m κ c L0 ∧
        trkX2MeshHypE T C0 m κ L0) :
    trkX2All := by
  apply trkX2All_of_martingaleParts
  intro T C0 m κ hT hm hκ
  obtain ⟨c, hc, L0, hL0, hρle, hHJ, hE⟩ := hopen T C0 m κ hT hm hκ
  exact ⟨c, hc, L0, hL0, hρle,
    trkX2PartBound_four_of_mesh T C0 m κ c L0 hHJ,
    trkX2PartBound_five_of_mesh T C0 m κ c L0 hE⟩

end VPFPChaos.Tracking.X2
