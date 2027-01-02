module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.H3.Close.H3UniformZero
public import VPFPChaos.Tracking.H3.ANorm
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import VPFPChaos.Tracking.F3.ChiMeasRef
public import VPFPChaos.Tracking.F1.ScaledBasic
public import VPFPChaos.Infra.Dynkin.Glue

/-!
# H3 finite-input base lemmas

Elementary facts for the `trkH3Close_FiniteInput` residual: conversion between the H3
and F1 solution predicates and mollifiers, measurability of the stopping indicator,
the stopped bounds at a time where `χ = 1`, the initial product-measure bound, the
identification of a solution with the regularised flow, and its `IsRegProcess` and
measurability properties.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos VPFPChaos.Tracking VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support VPFPChaos.Tracking.F1 VPFPChaos.Dynkin

/-- The H3 mollifier predicate implies the F1 one. -/
lemma trkH3Fin_mollifier_toF1 {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    trkF1_Mollifier φ :=
  ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩

/-- The H3 and F1 solution predicates coincide. -/
lemma trkH3Fin_isSolN_iff_f1 {N : ℕ} {ν T : ℝ} {n : ℕ} {z0 : Config n}
    {w : Noise n} {Z : ℝ → Config n} :
    trkH3_IsSolN N ν T z0 w Z ↔ trkF1_IsSolN N ν T z0 w Z := by
  constructor <;> intro h <;> refine ⟨h.continuousOn, h.noCollision, h.position, ?_⟩
  · simpa only [trkH3_forceN, trkF1_forceN] using h.velocity
  · simpa only [trkH3_forceN, trkF1_forceN] using h.velocity

/-- The stopping indicator of an a.e. H3 solution is almost everywhere measurable under
the H3 range assumptions and `RefData`. -/
lemma trkH3Fin_chi_aemeasurable
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N)
    (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n =>
      trkH3_chi φ m N b M0 T E (Z ω) s) (sampleLaw n fIn W) := by
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) :=
    hZ.mono fun ω h => trkH3Fin_isSolN_iff_f1.mp h
  rcases hD.time_holder with ⟨CS, hCS, hTime⟩
  have h := VPFPChaos.Tracking.F3.trkF3_chi_aemeasurable_ref
    (φ := φ) (trkH3Fin_mollifier_toF1 hφ) hT hm hκ hN hL0 hIn hnlow hD CS hCS hTime hZ'
    (b := b) (M0 := M0) s hs
  have hchiFun : trkH3_chi = trkF1_chi := rfl
  rw [hchiFun]
  exact h

/-- At a time with `χ = 1`, the four stopped bounds hold. -/
lemma trkH3Fin_bounds_of_chi
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) T)
    (hchi : trkH3_chi φ m N b M0 T E Z r = 1) :
    (∀ i : Fin n, ‖trkH3_c φ (trkH3_a N) N E Z r i‖ ≤ trkH3_B b N) ∧
    (∀ i : Fin n, ‖(Z r i).2‖ ≤ (N : ℝ)) ∧
    (∀ i : Fin n, ‖(Z r i).1‖ ≤ (N : ℝ) ^ (trkH3_J m)) ∧
    (∀ i j : Fin n, i ≠ j →
      (N : ℝ) ^ (-4 : ℝ) < ‖(Z r i).1 - (Z r j).1‖) := by
  have hnb := trkH3Close_not_bad_of_chi (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (Z := Z) hr hchi
  unfold trkH3_bad at hnb
  push_neg at hnb
  exact ⟨fun i => le_of_lt (hnb.1 i), fun i => le_of_lt (hnb.2.1 i),
    fun i => le_of_lt (hnb.2.2.1 i), fun i j hij => hnb.2.2.2 i j hij⟩

/-- The product of the initial one-particle laws is dominated by a finite constant
times Lebesgue measure on `Config n`. -/
lemma trkH3Fin_pi_initial_le
    {T C0 m κ ν C₀' : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hm : 3 < m) (hκ : 0 < κ) :
    (Measure.pi fun _ : Fin n => initialMeasure fIn) ≤
      ENNReal.ofReal ((max C0 1) ^ n) • (volume : Measure (Config n)) := by
  classical
  have hC0pos : 0 < C0 := trkH3CloseU_trkH3_init0_C0_pos hD
  have hfIn_le : ∀ z : Phase, fIn z ≤ max C0 1 := by
    intro z
    set A : ℝ := (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))
    set B : ℝ := Real.exp (-(κ * ‖z.2‖ ^ 2))
    have hA1 : 1 ≤ 1 + ‖z.1‖ ^ 2 := by nlinarith [sq_nonneg ‖z.1‖]
    have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
    have hA_le : A ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)
    have hB0 : 0 ≤ B := (Real.exp_pos _).le
    have hB_le : B ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ κ * ‖z.2‖ ^ 2 := by positivity
      linarith
    have h1 : C0 * A ≤ C0 * 1 := mul_le_mul_of_nonneg_left hA_le hC0pos.le
    have h2 : C0 * A * B ≤ C0 * 1 * 1 :=
      mul_le_mul h1 hB_le hB0 (by positivity)
    have h3 : C0 * 1 * 1 = C0 := by ring
    exact (hD.bound z).trans (h2.trans_eq h3 |>.trans (le_max_left _ _))
  have hprod_le : ∀ z : Fin n → Phase,
      (∏ i : Fin n, ENNReal.ofReal (fIn (z i))) ≤
        ENNReal.ofReal ((max C0 1) ^ n) := by
    intro z
    rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
      (f := fun i : Fin n => fIn (z i)) (fun i _ => hD.nonneg (z i))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∏ i : Fin n, fIn (z i)) ≤ ∏ _i : Fin n, max C0 1 :=
          Finset.prod_le_prod₀ (fun i _ => hD.nonneg (z i))
            (fun i _ => hfIn_le (z i))
      _ = (max C0 1) ^ n := by simp
  rw [trkH3_init0_pi_initialMeasure_eq fIn hD.measurable hD.mass n]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul]
  calc (∫⁻ z in s, ∏ i : Fin n, ENNReal.ofReal (fIn (z i))
        ∂(volume : Measure (Config n)))
      ≤ ∫⁻ _z in s, ENNReal.ofReal ((max C0 1) ^ n)
          ∂(volume : Measure (Config n)) := by
        refine lintegral_mono fun z => ?_
        exact hprod_le z
    _ = ENNReal.ofReal ((max C0 1) ^ n) * volume s := by rw [setLIntegral_const]

/-- The regularisation radius for the H3 cutoff `N^{-4}`. -/
noncomputable def trkH3Fin_rho (N : ℕ) : ℝ := (N : ℝ) ^ (-4 : ℝ) / 2

/-- The regularisation radius is positive. -/
lemma trkH3Fin_rho_pos {N : ℕ} (hN : 0 < N) : 0 < trkH3Fin_rho N := by
  unfold trkH3Fin_rho
  have h := Real.rpow_pos_of_pos (show (0 : ℝ) < (N : ℝ) by exact_mod_cast hN) (-4 : ℝ)
  linarith

/-- The regularisation radius is smaller than the stopping separation `N^{-4}`. -/
lemma trkH3Fin_rho_lt {N : ℕ} (hN : 0 < N) :
    trkH3Fin_rho N < (N : ℝ) ^ (-4 : ℝ) := by
  unfold trkH3Fin_rho
  have h := Real.rpow_pos_of_pos (show (0 : ℝ) < (N : ℝ) by exact_mod_cast hN) (-4 : ℝ)
  linarith

/-- Before the stopping time, a solution of the H3 subsystem is the regularised
solution of the scaled interaction with radius `trkH3Fin_rho N`. -/
lemma trkH3Fin_eq_regSol_on_chi
    {φ : Pos → ℝ} {m : ℝ} {N n : ℕ} {ν : ℝ} {b M0 T s : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config n × Noise n → ℝ → Config n}
    (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (ω : Config n × Noise n)
    (hSol : trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    (hw0 : ∀ i : Fin n, (ω.2 i) 0 = 0)
    (hs : s ∈ Icc (0 : ℝ) T)
    (hlt : s < trkH3_tau φ m N b M0 T E (Z ω)) :
    ∀ r ∈ Icc (0 : ℝ) s,
      Z ω r = regSol (Real.sqrt (2 * ν))
        (forceReg (VPFPChaos.Tracking.F1.trkF1_scaledI N n hN hn ν hν) n (trkH3Fin_rho N))
        ω.2 ω.1 r := by
  classical
  let I : Interaction := VPFPChaos.Tracking.F1.trkF1_scaledI N n hN hn ν hν
  let ρ : ℝ := trkH3Fin_rho N
  have hρ : 0 < ρ := trkH3Fin_rho_pos hN
  obtain ⟨L, hL⟩ := forceReg_lipschitz (N := n) I hρ
  have hnoise : ∀ i : Fin n, noiseAt (ω.2 i) 0 = 0 := by
    intro i
    simpa [noiseAt] using hw0 i
  have hT0 : 0 ≤ T := le_trans hs.1 hs.2
  let Tnn : ℝ≥0 := ⟨T, hT0⟩
  let snn : ℝ≥0 := ⟨s, hs.1⟩
  have hsle : snn ≤ Tnn := hs.2
  have hTnnval : (Tnn : ℝ) = T := rfl
  have hF1T : trkF1_IsSolN N ν (Tnn : ℝ) ω.1 ω.2 (Z ω) := by
    rw [hTnnval]
    exact trkH3Fin_isSolN_iff_f1.mp hSol
  have hPartT : IsParticleSol I ω.2 ω.1 Tnn (Z ω) :=
    (trkF1_isSolN_iff_isParticleSol N n hN hn ν hν Tnn ω.1 ω.2 (Z ω) hnoise).mp hF1T
  have hPart : IsParticleSol I ω.2 ω.1 snn (Z ω) := isParticleSol_restrict hsle hPartT
  have hsep : ∀ r ∈ Icc (0 : ℝ) (snn : ℝ), ∀ i j : Fin n, i ≠ j →
      ρ < perDist I ((Z ω r i).1 - (Z ω r j).1) := by
    intro r hr i j hij
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, le_trans hr.2 hs.2⟩
    have hχr : trkH3_chi φ m N b M0 T E (Z ω) r = 1 := by
      unfold trkH3_chi
      have hrt : r < trkH3_tau φ m N b M0 T E (Z ω) := lt_of_le_of_lt hr.2 hlt
      simp [hrt]
    have hsep0 := (trkH3Fin_bounds_of_chi (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (n := n) (Z := Z ω) hrT hχr).2.2.2 i j hij
    have hper : perDist I ((Z ω r i).1 - (Z ω r j).1) =
        ‖(Z ω r i).1 - (Z ω r j).1‖ := by
      unfold perDist
      have hperI : I.geom.periods = ({0} : Set Pos) := by
        dsimp [I, VPFPChaos.Tracking.F1.trkF1_scaledI, wholeInteraction, Geometry.periods]
      rw [hperI, Metric.infDist_singleton, dist_zero_right]
    rw [hper]
    exact lt_trans (trkH3Fin_rho_lt hN) hsep0
  intro r hr
  have hsnn : (snn : ℝ) = s := rfl
  have hr' : r ∈ Icc (0 : ℝ) (snn : ℝ) := by rw [hsnn]; exact hr
  have hEq := solOf_eq_regSol I hρ hL hw0 ω.1 hPart hsep r hr'
  have hσ : I.σ = ν := by
    dsimp [I, VPFPChaos.Tracking.F1.trkF1_scaledI, wholeInteraction]
  simpa [I, ρ, trkH3Fin_rho, hσ] using hEq


/-- The regularised process on the H3 sample space `UH n` with kernel
`regKernel I (trkH3Fin_rho N)`. -/
noncomputable def trkH3Fin_Zr (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (ν : ℝ) (hν : 0 < ν) :
    ℝ≥0 → Samp (VPFPChaos.Hierarchy.UH n) n → Config n :=
  let I : Interaction := trkF1_scaledI N n hN hn ν hν
  fun t p => regSol (Real.sqrt (2 * I.σ))
    (forceKt (regKernel I (trkH3Fin_rho N)) n) p.2 p.1.1 (t : ℝ)

/-- The regularised process is a regular process in the sense of `IsRegProcess`. -/
lemma trkH3Fin_Zr_isRegProcess (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (ν : ℝ) (hν : 0 < ν)
    (μH : Measure (VPFPChaos.Hierarchy.UH n)) [IsFiniteMeasure μH]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    IsRegProcess (regKernel (trkF1_scaledI N n hN hn ν hν) (trkH3Fin_rho N))
      (fun u : VPFPChaos.Hierarchy.UH n => u.1)
      (trkF1_scaledI N n hN hn ν hν).σ μH W
      (trkH3Fin_Zr N n hN hn ν hν) := by
  let I : Interaction := trkF1_scaledI N n hN hn ν hν
  let ρ : ℝ := trkH3Fin_rho N
  have hρ : 0 < ρ := trkH3Fin_rho_pos hN
  obtain ⟨L, hL⟩ := forceKt_lipschitz (I := I) (ρ := ρ)
    (regKernel_isRegKernel I hρ) n
  refine
    { cont := fun p => ?_
      adapted := fun t => ?_
      start := fun p => ?_
      position := Filter.Eventually.of_forall fun p t i => ?_
      velocity := Filter.Eventually.of_forall fun p t i => ?_ }
  · show Continuous fun t : ℝ≥0 =>
      regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1 (t : ℝ)
    exact (regSol_continuous hL _ p.2 p.1.1).comp NNReal.continuous_coe
  · have hGm : Measurable fun q : Samp (VPFPChaos.Hierarchy.UH n) n =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) q.2 q.1.1 (t : ℝ) :=
      (regSol_continuous_init hL _ (t := (t : ℝ)) t.2).measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    show Measurable[filt (U := VPFPChaos.Hierarchy.UH n) (N := n) t]
      fun p : Samp (VPFPChaos.Hierarchy.UH n) n =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1 (t : ℝ)
    have hfun : (fun p : Samp (VPFPChaos.Hierarchy.UH n) n =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1 (t : ℝ)) =
        (fun q : Samp (VPFPChaos.Hierarchy.UH n) n =>
          regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) q.2 q.1.1 (t : ℝ))
          ∘ past t := by
      funext p
      exact (regSol_past hL _ t p.2 p.1.1).symm
    rw [hfun]
    exact hGm.comp (comap_measurable (past t))
  · show regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1
        ((0 : ℝ≥0) : ℝ) = p.1.1
    rw [NNReal.coe_zero]
    exact regSol_zero hL _ p.2 p.1.1
  · show (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1 (t : ℝ) i).1 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1
        ((0 : ℝ≥0) : ℝ) i).1 +
        ∫ u in (0 : ℝ)..(t : ℝ),
          (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1
            ((u.toNNReal : ℝ≥0) : ℝ) i).2
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 p.1.1,
      regSol_position hL _ p.2 p.1.1 i (t : ℝ)]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := hu
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu'
    simp only [Real.coe_toNNReal u hu'.1]
  · show (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1 (t : ℝ) i).2 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1
        ((0 : ℝ≥0) : ℝ) i).2 +
        (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt (regKernel I ρ) n
            (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1
              ((u.toNNReal : ℝ≥0) : ℝ)) i) +
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0)
    have hninc : noiseInc (Real.sqrt (2 * I.σ)) p.2 (t : ℝ) i =
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0) := by
      simp only [noiseInc, noiseAt, Real.toNNReal_coe, Real.toNNReal_zero]
    have hint : (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt (regKernel I ρ) n
            (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1
              ((u.toNNReal : ℝ≥0) : ℝ)) i) =
        ∫ u in (0 : ℝ)..(t : ℝ),
          forceKt (regKernel I ρ) n
            (regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1 u) i := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have h := coe_toNNReal_eqOn t hu
      simp only [id] at h
      simp only [h]
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 p.1.1,
      regSol_velocity hL (fun z z' h => forceKt_congr_pos (regKernel I ρ) n (z := z) (z' := z') h)
        _ p.2 p.1.1 i (t : ℝ),
      hint, hninc]

/-- The evaluation of the regularised process at a fixed time on the H3 sample space
is measurable. -/
lemma trkH3Fin_Zr_measurable (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω : Config n × Noise n =>
      trkH3Fin_Zr N n hN hn ν hν ⟨s, hs⟩ ((ω.1, (0 : Pos)), ω.2)) := by
  let I : Interaction := trkF1_scaledI N n hN hn ν hν
  let ρ : ℝ := trkH3Fin_rho N
  have hρ : 0 < ρ := trkH3Fin_rho_pos hN
  obtain ⟨L, hL⟩ := forceKt_lipschitz (I := I) (ρ := ρ)
    (regKernel_isRegKernel I hρ) n
  have hcont : Continuous (fun q : Config n × (Fin n → C(ℝ≥0, Pos)) =>
      regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) q.2 q.1 s) :=
    regSol_continuous_init hL _ hs
  have hcomp : Measurable (fun ω : Config n × Noise n =>
      (ω.1, ω.2)) := measurable_fst.prodMk measurable_snd
  exact hcont.measurable.comp hcomp

/-- Before the stopping time, the H3 solution is the regularised process
`trkH3Fin_Zr`. -/
lemma trkH3Fin_eq_Zr_on_chi
    {φ : Pos → ℝ} {m : ℝ} {N n : ℕ} {ν : ℝ} {b M0 T s : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config n × Noise n → ℝ → Config n}
    (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hs0 : 0 ≤ s)
    (ω : Config n × Noise n)
    (hSol : trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    (hw0 : ∀ i : Fin n, (ω.2 i) 0 = 0)
    (hs : s ∈ Icc (0 : ℝ) T)
    (hlt : s < trkH3_tau φ m N b M0 T E (Z ω)) :
    Z ω s = trkH3Fin_Zr N n hN hn ν hν ⟨s, hs0⟩ ((ω.1, (0 : Pos)), ω.2) := by
  let I : Interaction := trkF1_scaledI N n hN hn ν hν
  let ρ : ℝ := trkH3Fin_rho N
  have hEq := trkH3Fin_eq_regSol_on_chi (φ := φ) (m := m) (N := N) (n := n)
    (ν := ν) (b := b) (M0 := M0) (T := T) (s := s) (E := E) (Z := Z)
    hN hn hν ω hSol hw0 hs hlt
  have hsI : s ∈ Icc (0 : ℝ) s := ⟨hs0, le_rfl⟩
  have h := hEq s hsI
  have hF_eq : forceKt (regKernel I ρ) n = forceReg I n ρ := by
    funext z i
    exact forceKt_regKernel I ρ n z i
  have hσ : I.σ = ν := by
    dsimp [I, trkF1_scaledI, wholeInteraction]
  let snn : ℝ≥0 := ⟨s, hs0⟩
  have hsnn : (snn : ℝ) = s := rfl
  change Z ω s = regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n)
    ω.2 ω.1 (snn : ℝ)
  rw [hsnn, hF_eq, hσ]
  exact h

end VPFPChaos.Tracking.H3Close
