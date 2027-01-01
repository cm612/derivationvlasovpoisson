module

public import VPFPChaos.Tracking.X2.MartingaleComp

/-!
# X2: measurable dyadic majorants for the two X2 martingale terms

This file records the measurable `ENNReal` majorants obtained from the dyadic
suprema, their `lpNorm` bounds, and the almost-everywhere domination of the fifth
and sixth summands of `trkX2_D`.  The theorem `trkX2_martMajorants` supplies the
two majorants and their `lpNorm` budgets in the form needed by the `D_*` assembly
(`trkX2_lpNorm_D_le_of_majorants`/`trkX2_lpNorm_D_le_of_components`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- `lpNorm` is invariant under almost-everywhere equality. -/
lemma trkX2_lpNorm_congr_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {r : ℝ}
    {f g : Ω → ℝ≥0∞} (h : f =ᵐ[P] g) : lpNorm P r f = lpNorm P r g := by
  unfold lpNorm
  congr 1
  exact lintegral_congr_ae (h.mono fun x hx => by
    show f x ^ r = g x ^ r
    rw [hx])

/-- Measurable dyadic majorant for the maximal component `sqrt(H_J)` martingale. -/
noncomputable def trkX2_martHJMaxDya (N : ℕ) (Tnn : ℝ≥0) (ν R : ℝ)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ i : Fin N, trkX2_dyadicSup N Tnn (trkX2_martHJRandFunc ν R Z i) ω

/-- Measurability of the dyadic majorant under the component mesh hypotheses. -/
lemma trkX2_martHJMaxDya_measurable {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} {ν R C : ℝ}
    {Z : Config N × Noise N → ℝ → Config N}
    (h : ∀ i : Fin N, trkX2_MartMeshHyp N Tnn P (trkX2_martHJRandFunc ν R Z i) C) :
    Measurable (trkX2_martHJMaxDya N Tnn ν R Z) := by
  unfold trkX2_martHJMaxDya
  exact Measurable.iSup fun i => trkX2_dyadicSup_measurable_of_hyp (h i)

/-- The continuous and dyadic component suprema agree almost everywhere under continuity. -/
lemma trkX2_martHJMaxSup_eq_dya_ae {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν R : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (hcont : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν R Z i t ω) (Icc 0 T)) :
    trkX2_martHJMaxSup ν R T Z =ᵐ[P] trkX2_martHJMaxDya N Tnn ν R Z := by
  filter_upwards [hcont] with ω hω
  unfold trkX2_martHJMaxSup trkX2_martHJMaxDya
  refine iSup_congr fun i => ?_
  exact le_antisymm (trkX2_supOn_le_dyadicSup _ Tnn hTnn hTpos.le ω (hω i))
    (trkX2_dyadicSup_le_supOn _ Tnn hTnn ω)

/-- `lpNorm` bound for the measurable dyadic majorant of the component `sqrt(H_J)` martingale. -/
theorem trkX2_martHJMaxDya_lpNorm_C2 {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν R : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hN : 0 < N) (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : ∀ i : Fin N, trkX2_MartMeshHyp N Tnn P (trkX2_martHJRandFunc ν R Z i) 2)
    (hcont : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν R Z i t ω) (Icc 0 T))
    {r : ℝ} (hr : 1 ≤ r) :
    lpNorm P r (trkX2_martHJMaxDya N Tnn ν R Z) ≤
      ENNReal.ofReal (trkX2_logMaxBudget r (2 * T) N) := by
  have heq := trkX2_martHJMaxSup_eq_dya_ae hTnn hTpos hcont
  rw [← trkX2_lpNorm_congr_ae P heq]
  exact trkX2_martHJMax_lpNorm_C2 hN hTnn hTpos h hcont hr

/-- Pointwise-a.e. domination of the stopped component martingale term by the measurable dyadic majorant. -/
lemma trkX2_martHJ_stopped_le_MaxDya_ae {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν c : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (hcont : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω) (Icc 0 T)) :
    (fun ω : Config N × Noise N => ⨆ i : Fin N,
        ⨆ t ∈ Icc (0 : ℝ) (trkX2_stop c T N Z ω),
          ENNReal.ofReal
            |trkX2_mart ν (fun z : Config N => Real.sqrt (trkX2_H N
                (trkX2_component (trkX2_R c N) (trkX2_initX ω) i) z)) (Z ω) t|)
      ≤ᵐ[P] trkX2_martHJMaxDya N Tnn ν (trkX2_R c N) Z := by
  have heq := trkX2_martHJMaxSup_eq_dya_ae (ν := ν) (R := trkX2_R c N)
    (T := T) (Z := Z) hTnn hTpos hcont
  filter_upwards [heq] with ω hω
  have hstop := trkX2_martHJ_stopped_le_MaxSup ν c T hTpos.le Z ω
  rw [hω] at hstop
  exact hstop

/-- The sixth summand of `D_*` is a.e. equal to the measurable dyadic supremum. -/
lemma trkX2_martE_eq_dya_ae {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t =>
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω)
        (Icc 0 T)) :
    trkX2_supOn (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) T
      =ᵐ[P] trkX2_dyadicSup N Tnn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) := by
  filter_upwards [hcont] with ω hω
  exact le_antisymm (trkX2_supOn_le_dyadicSup _ Tnn hTnn hTpos.le ω hω)
    (trkX2_dyadicSup_le_supOn _ Tnn hTnn ω)

/-- `lpNorm` bound for the measurable dyadic majorant of the `sqrt(1+E)` martingale. -/
theorem trkX2_martE_dyaSup_lpNorm {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : trkX2_MartMeshHyp N Tnn P
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) 1)
    {r : ℝ} (hr : 1 ≤ r)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t =>
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω)
        (Icc 0 T)) :
    lpNorm P r (trkX2_dyadicSup N Tnn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z))
      ≤ ENNReal.ofReal (trkX2_gaussMomentBudget r (1 * T)) := by
  have heq := trkX2_martE_eq_dya_ae hTnn hTpos hcont
  rw [← trkX2_lpNorm_congr_ae P heq]
  exact trkX2_martE_supOn_lpNorm hTnn hTpos h hr hcont


/-- Combined measurable majorants and `lpNorm` budgets for the two martingale summands of `trkX2_D`. -/
theorem trkX2_martMajorants {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν c : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hN : 0 < N) (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (hHJ : ∀ i : Fin N,
      trkX2_MartMeshHyp N Tnn P (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) 2)
    (hcontHJ : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω) (Icc 0 T))
    (hE : trkX2_MartMeshHyp N Tnn P
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) 1)
    (hcontE : ∀ᵐ ω ∂P, ContinuousOn (fun t =>
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω)
        (Icc 0 T))
    {r : ℝ} (hr : 1 ≤ r) :
    Measurable (trkX2_martHJMaxDya N Tnn ν (trkX2_R c N) Z) ∧
    Measurable (trkX2_dyadicSup N Tnn
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z)) ∧
    (fun ω : Config N × Noise N => ⨆ i : Fin N,
        ⨆ t ∈ Icc (0 : ℝ) (trkX2_stop c T N Z ω),
          ENNReal.ofReal
            |trkX2_mart ν (fun z : Config N => Real.sqrt (trkX2_H N
                (trkX2_component (trkX2_R c N) (trkX2_initX ω) i) z)) (Z ω) t|)
      ≤ᵐ[P] trkX2_martHJMaxDya N Tnn ν (trkX2_R c N) Z ∧
    trkX2_supOn (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) T
      =ᵐ[P] trkX2_dyadicSup N Tnn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) ∧
    lpNorm P r (trkX2_martHJMaxDya N Tnn ν (trkX2_R c N) Z) ≤
      ENNReal.ofReal (trkX2_logMaxBudget r (2 * T) N) ∧
    lpNorm P r (trkX2_dyadicSup N Tnn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z))
      ≤ ENNReal.ofReal (trkX2_gaussMomentBudget r (1 * T)) := by
  refine ⟨trkX2_martHJMaxDya_measurable hHJ,
    trkX2_dyadicSup_measurable_of_hyp hE, ?_, ?_, ?_, ?_⟩
  · exact trkX2_martHJ_stopped_le_MaxDya_ae (c := c) hTnn hTpos hcontHJ
  · exact trkX2_martE_eq_dya_ae hTnn hTpos hcontE
  · exact trkX2_martHJMaxDya_lpNorm_C2 hN hTnn hTpos hHJ hcontHJ hr
  · exact trkX2_martE_dyaSup_lpNorm hTnn hTpos hE hr hcontE

end VPFPChaos.Tracking.X2
