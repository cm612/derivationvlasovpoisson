module

public import VPFPChaos.Infra.Dynkin.FormulaLim

/-!
# Remainder terms of the killed Dynkin formula (D9)

Measurability of the one-step Taylor remainder, the quadratic mismatch and the first-order
Riemann defect, and the summed `L¹` estimate of the remainder part of the telescoping sum.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U]

section Args

variable {k : ℕ}

/-- The Taylor remainder is continuous in the two endpoint positions. -/
theorem continuous_remT_args {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) :
    Continuous fun q : (Fin k → Phase) × (Fin k → Phase) =>
      ψ (q.1 + (q.2 - q.1)) - ψ q.1 - fderiv ℝ ψ q.1 (q.2 - q.1)
        - (1 / 2) * iteratedFDeriv ℝ 2 ψ q.1 ![q.2 - q.1, q.2 - q.1] := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hcD : Continuous (fderiv ℝ ψ) := hψ2.continuous_fderiv (by norm_num)
  have hd1 : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ.contDiff.fderiv_right (by norm_num)
  have hcD2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) := hd1.continuous_fderiv (by norm_num)
  have hv : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) => q.2 - q.1 :=
    continuous_snd.sub continuous_fst
  have hψc : Continuous ψ := hψ.contDiff.continuous
  have h1 : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) =>
      ψ (q.1 + (q.2 - q.1)) - ψ q.1 :=
    (hψc.comp (continuous_fst.add hv)).sub (hψc.comp continuous_fst)
  have h2 : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) =>
      fderiv ℝ ψ q.1 (q.2 - q.1) := (hcD.comp continuous_fst).clm_apply hv
  have h3 : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) =>
      fderiv ℝ (fderiv ℝ ψ) q.1 (q.2 - q.1) (q.2 - q.1) :=
    ((hcD2.comp continuous_fst).clm_apply hv).clm_apply hv
  simp only [iteratedFDeriv_two_pair]
  exact (h1.sub h2).sub (continuous_const.mul h3)

/-- The quadratic mismatch is continuous in the endpoint positions and the noise. -/
theorem continuous_remQ_args {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) :
    Continuous fun q : (Fin k → Phase) × (Fin k → Phase) × (Fin k → Pos) =>
      (1 / 2) * (iteratedFDeriv ℝ 2 ψ q.1 ![q.2.1 - q.1, q.2.1 - q.1]
        - iteratedFDeriv ℝ 2 ψ q.1 ![liftPV 0 q.2.2, liftPV 0 q.2.2]) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hcD2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.contDiff.fderiv_right (by norm_num) : ContDiff ℝ 2 (fderiv ℝ ψ)).continuous_fderiv
      (by norm_num)
  have hv : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) × (Fin k → Pos) =>
      q.2.1 - q.1 := continuous_snd.fst.sub continuous_fst
  have hX : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) × (Fin k → Pos) =>
      liftPV (0 : Fin k → Pos) q.2.2 := by
    unfold liftPV
    fun_prop
  have h1 : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) × (Fin k → Pos) =>
      fderiv ℝ (fderiv ℝ ψ) q.1 (q.2.1 - q.1) (q.2.1 - q.1) :=
    ((hcD2.comp continuous_fst).clm_apply hv).clm_apply hv
  have h2 : Continuous fun q : (Fin k → Phase) × (Fin k → Phase) × (Fin k → Pos) =>
      fderiv ℝ (fderiv ℝ ψ) q.1 (liftPV (0 : Fin k → Pos) q.2.2) (liftPV (0 : Fin k → Pos) q.2.2) :=
    ((hcD2.comp continuous_fst).clm_apply hX).clm_apply hX
  simp only [iteratedFDeriv_two_pair]
  exact continuous_const.mul (h1.sub h2)

/-- The first-order Riemann defect is continuous in the position and the two averaged
increments. -/
theorem continuous_riemann1_args {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) :
    Continuous fun q : (Fin k → Phase) × (Fin k → Pos) × (Fin k → Pos) =>
      fderiv ℝ ψ q.1 (liftPV q.2.1 q.2.2) := by
  have hcD : Continuous (fderiv ℝ ψ) :=
    (hψ.contDiff.of_le (by norm_num) : ContDiff ℝ 2 ψ).continuous_fderiv (by norm_num)
  have hL : Continuous fun q : (Fin k → Phase) × (Fin k → Pos) × (Fin k → Pos) =>
      liftPV q.2.1 q.2.2 := by
    unfold liftPV
    fun_prop
  exact (hcD.comp continuous_fst).clm_apply hL

end Args

/-- Path integrals over `[s, t]` of a jointly measurable `Pos`-valued integrand are measurable
in the path. -/
theorem measurable_intervalIntegral_path_vec {N : ℕ} {F : ℝ × Samp U N → Pos}
    (hF : Measurable F) {s t : ℝ} (hst : s ≤ t) :
    Measurable fun p : Samp U N => ∫ u in s..t, F (u, p) := by
  have hF' : StronglyMeasurable fun q : Samp U N × ℝ => F (q.2, q.1) :=
    (hF.comp measurable_swap).stronglyMeasurable
  have hI := hF'.integral_prod_right' (ν := volume.restrict (Set.Ioc s t))
  have e : (fun p : Samp U N => ∫ u in s..t, F (u, p))
      = fun p => ∫ u, F (u, p) ∂(volume.restrict (Set.Ioc s t)) := by
    funext p
    rw [intervalIntegral.integral_of_le hst]
  rw [e]
  exact hI.measurable

section Meas

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}

theorem measurable_remT (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0)
    (n m : ℕ) : Measurable fun p : Samp U N => remT (ψ := ψ) Z s t n m p := by
  have hZ0 : Measurable (Z (mesh s t n m)) := (hS.adapted _).mono (filt_le _) le_rfl
  have hZ1 : Measurable (Z (mesh s t n (m + 1))) := (hS.adapted _).mono (filt_le _) le_rfl
  have hpair : Measurable fun p : Samp U N => (Z (mesh s t n m) p, Z (mesh s t n (m + 1)) p) :=
    hZ0.prodMk hZ1
  have hcomp := (continuous_remT_args hψ).measurable.comp hpair
  unfold remT
  exact hcomp

theorem measurable_remQ (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0)
    (n m : ℕ) : Measurable fun p : Samp U N => remQ hk σ (ψ := ψ) Z s t n m p := by
  have hZ0 : Measurable (Z (mesh s t n m)) := (hS.adapted _).mono (filt_le _) le_rfl
  have hZ1 : Measurable (Z (mesh s t n (m + 1))) := (hS.adapted _).mono (filt_le _) le_rfl
  have hN : Measurable fun p : Samp U N => noiseVec hk σ (mesh s t n m) ((t - s) / n) p :=
    measurable_noiseVec_path hk σ _ _
  have hpair : Measurable fun p : Samp U N =>
      (Z (mesh s t n m) p, Z (mesh s t n (m + 1)) p, noiseVec hk σ (mesh s t n m) ((t - s) / n) p) :=
    hZ0.prodMk (hZ1.prodMk hN)
  have hcomp := (continuous_remQ_args hψ).measurable.comp hpair
  unfold remQ
  exact hcomp

theorem measurable_riemann1 (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) {s t : ℝ≥0}
    (hst : s ≤ t) (n m : ℕ) :
    Measurable fun p : Samp U N => riemann1 (ψ := ψ) Z b s t n m p := by
  have hZ0 : Measurable (Z (mesh s t n m)) := (hS.adapted _).mono (filt_le _) le_rfl
  have hle : ((mesh s t n m : ℝ≥0) : ℝ) ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.2 (mesh_mono hst (Nat.le_succ m))
  have hI1 : Measurable fun p : Samp U N => (fun i : Fin k =>
      ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
        ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2)) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hA : Measurable fun q : ℝ × Samp U N => (Z q.1.toNNReal q.2 i).2 :=
      ((measurable_pi_apply i).comp (measurable_jointZ hS)).snd
    have hB : Measurable fun q : ℝ × Samp U N => (Z (mesh s t n m) q.2 i).2 :=
      (((measurable_pi_apply i).comp
        (((hS.adapted _).mono (filt_le _) le_rfl).comp measurable_snd))).snd
    have hF : Measurable fun q : ℝ × Samp U N =>
        (Z q.1.toNNReal q.2 i).2 - (Z (mesh s t n m) q.2 i).2 := hA.sub hB
    exact measurable_intervalIntegral_path_vec hF hle
  have hI2 : Measurable fun p : Samp U N => (fun i : Fin k =>
      ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
        (b u.toNNReal p i - b (mesh s t n m) p i)) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hA : Measurable fun q : ℝ × Samp U N => b q.1.toNNReal q.2 i :=
      (measurable_pi_apply i).comp (measurable_jointB hS)
    have hB : Measurable fun q : ℝ × Samp U N => b (mesh s t n m) q.2 i :=
      (measurable_pi_apply i).comp
        (((hS.b_adapted _).mono (filt_le _) le_rfl).comp measurable_snd)
    have hF : Measurable fun q : ℝ × Samp U N =>
        b q.1.toNNReal q.2 i - b (mesh s t n m) q.2 i := hA.sub hB
    exact measurable_intervalIntegral_path_vec hF hle
  have hpair : Measurable fun p : Samp U N => (Z (mesh s t n m) p,
      ((fun i : Fin k => ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
        ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2)),
       (fun i : Fin k => ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
        (b u.toNNReal p i - b (mesh s t n m) p i)))) :=
    hZ0.prodMk (hI1.prodMk hI2)
  have hcomp := (continuous_riemann1_args hψ).measurable.comp hpair
  unfold riemann1
  exact hcomp

/-- A step that starts at or after the stopping time does not move the path: `stepRem = 0`. -/
theorem stepRem_eq_zero_of_le (hS : StoppedSys hk σ ν W ζ Z b C M) (s t : ℝ≥0) (n m : ℕ)
    (p : Samp U N) (h : ζ p ≤ ((mesh s t n m : ℝ≥0) : ℝ≥0∞)) :
    stepRem hk σ ζ Z b (ψ := ψ) s t n m p = 0 := by
  have hle : mesh s t n m ≤ mesh s t n (m + 1) := by
    rw [mesh_succ_gen]
    exact le_self_add
  have e1 := hS.frozen p (mesh s t n (m + 1)) (h.trans (ENNReal.coe_le_coe.2 hle))
  have e0 := hS.frozen p (mesh s t n m) h
  unfold stepRem
  rw [e1, e0]
  simp [not_lt.2 h]

end Meas

end VPFPChaos.Dynkin
