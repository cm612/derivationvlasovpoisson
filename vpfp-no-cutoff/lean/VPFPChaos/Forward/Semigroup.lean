module

public import VPFPChaos.Forward.Defs
public import VPFPChaos.Infra.ODE.Measurability
public import VPFPChaos.Setting.Sanity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The regularised killed semigroup and the convex cutoff

Blueprint F1 and F6.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

/-- Smooth convex truncation, constructed as the integral of a monotone smooth step. -/
theorem exists_cutoff (δ : ℝ) (hδ : 0 < δ) : ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ y, y ≤ δ → φ y = 0) ∧
    (∀ y, 0 ≤ deriv φ y ∧ deriv φ y ≤ 1) ∧ (∀ y, 0 ≤ deriv (deriv φ) y) ∧ (∀ y, 0 ≤ y → y - 3 * δ ≤ φ y ∧ φ y ≤ y) := by
  let g : ℝ → ℝ := fun y => Real.smoothTransition ((y-δ)/δ)
  let φ : ℝ → ℝ := fun y => ∫ x in δ..y, g x
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const |>.div_const δ)
  have hc := hg.continuous
  have hgd (y : ℝ) : 0 ≤ g y ∧ g y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hg0 (y : ℝ) (hy : y ≤ δ) : g y = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hδ.le)
  have hg1 (y : ℝ) (hy : 2*δ ≤ y) : g y = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith))
  have hgm : Monotone g := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy δ) hδ.le)
  have hd (y : ℝ) : HasDerivAt φ (g y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : deriv φ = g := funext fun y => (hd y).deriv
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    apply contDiff_infty_iff_deriv.mpr
    rw [he]
    exact ⟨fun y => (hd y).differentiableAt, hg⟩
  have hφ0 (y : ℝ) (hy : y ≤ δ) : φ y = 0 := by
    change (∫ x in δ..y, g x) = 0
    rw [← intervalIntegral.integral_zero (a := δ) (b := y)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_ge hy] at hx
    exact hg0 x hx.2
  refine ⟨φ,hφ,hφ0,?_,?_,?_⟩
  · intro y
    rw [he]
    exact hgd y
  · intro y
    rw [he]
    exact hgm.deriv_nonneg
  · intro y hy
    by_cases hyδ : y ≤ δ
    · rw [hφ0 y hyδ]
      constructor <;> linarith
    · have hyδ' : δ ≤ y := le_of_not_ge hyδ
      have hnonneg : 0 ≤ φ y := intervalIntegral.integral_nonneg_of_forall hyδ' fun x => (hgd x).1
      have hu : φ y ≤ y-δ := by
        change (∫ x in δ..y, g x) ≤ y-δ
        have h := intervalIntegral.integral_mono_on (μ := volume) hyδ'
          (hc.intervalIntegrable δ y) (continuous_const.intervalIntegrable δ y)
          (fun x hx => (hgd x).2)
        simpa [intervalIntegral.integral_const] using h
      refine ⟨?_, by linarith⟩
      by_cases hy2 : y ≤ 2*δ
      · linarith
      · have hy2' : 2*δ ≤ y := le_of_not_ge hy2
        have hI : (∫ x in (2*δ)..y, g x) = y-2*δ := by
          calc
            _ = ∫ _ : ℝ in (2*δ)..y, (1:ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              rw [uIcc_of_le hy2'] at hx
              exact hg1 x hx.1
            _ = _ := by simp
        have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable δ (2*δ)) (hc.intervalIntegrable (2*δ) y)
        have hnon := intervalIntegral.integral_nonneg_of_forall (μ := volume)
          (show δ ≤ 2*δ by linarith) (fun x => (hgd x).1)
        rw [hI] at hsum
        change y-3*δ ≤ ∫ x in δ..y, g x
        linarith

/-! The regularised paths are uniformly stable on every finite horizon. -/

section semigroup

variable (I : Interaction) {N : ℕ} {ρ : ℝ}

private noncomputable def pkCost (η : Config N → ℝ) (w : Fin N → C(ℝ≥0, Pos))
    (r : ℝ≥0) (z : Config N) : ℝ :=
  ∫ a in (0 : ℝ)..(r : ℝ), η (Phi I N ρ w a.toNNReal z)

private noncomputable def pkWeight (j : ℝ) (η ψ : Config N → ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (z : Config N) : ℝ :=
  ψ (Phi I N ρ w r z) * Real.exp (-(j * pkCost I (ρ := ρ) η w r z))

private theorem pkWeight_joint {L : ℝ≥0} (hF : LipschitzWith L (forceReg I N ρ))
    (j : ℝ) {η ψ : Config N → ℝ} (hη : Continuous η) (hψ : Continuous ψ) (T : ℝ≥0) :
    ContinuousOn (fun q : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ =>
      pkWeight I (ρ := ρ) j η ψ q.1.2 q.2.toNNReal q.1.1) (univ ×ˢ Icc 0 (T : ℝ)) := by
  let X := Config N × (Fin N → C(ℝ≥0, Pos))
  let clamp (s : ℝ) : Icc 0 (T : ℝ) :=
    ⟨max 0 (min s T), le_max_left _ _, max_le T.2 (min_le_right _ _)⟩
  have hc : Continuous clamp := by
    apply Continuous.subtype_mk
    fun_prop
  let P (q : X × ℝ) : Config N :=
    regPath hF (Real.sqrt (2 * I.σ)) T q.1.1 q.1.2 (clamp q.2)
  have hP : Continuous P := by
    unfold P
    exact continuous_eval.comp (((regPath_continuous hF (Real.sqrt (2 * I.σ)) T.2).comp
      continuous_fst).prodMk (hc.comp continuous_snd))
  have hPe (q : X × ℝ) (hq : q.2 ∈ Icc 0 (T : ℝ)) :
      P q = Phi I N ρ q.1.2 q.2.toNNReal q.1.1 := by
    have hcl : (clamp q.2 : ℝ) = q.2 := by
      simp [clamp, min_eq_left hq.2, max_eq_right hq.1]
    simp only [P, regPath, ContinuousMap.coe_mk, Phi, hcl, Real.coe_toNNReal _ hq.1]
  have hcost : Continuous (fun q : X × ℝ => ∫ a in (0 : ℝ)..q.2, η (P (q.1,a))) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (f := fun x a => η (P (x,a))) (by exact hη.comp hP)
  have hw : Continuous (fun q : X × ℝ =>
      ψ (P q) * Real.exp (-(j * ∫ a in (0 : ℝ)..q.2, η (P (q.1,a))))) :=
    (hψ.comp hP).mul (Real.continuous_exp.comp (continuous_const.mul hcost).neg)
  apply hw.continuousOn.congr
  intro q hq
  have hqt : q.2 ∈ Icc 0 (T : ℝ) := hq.2
  have he : (∫ a in (0 : ℝ)..q.2, η (P (q.1,a))) =
      pkCost I (ρ := ρ) η q.1.2 q.2.toNNReal q.1.1 := by
    unfold pkCost
    rw [Real.coe_toNNReal _ hqt.1]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le hqt.1] at ha
    change η (P (q.1,a)) = _
    rw [hPe (q.1,a) ⟨ha.1, ha.2.trans hqt.2⟩]
  change pkWeight I (ρ := ρ) j η ψ q.1.2 q.2.toNNReal q.1.1 = _
  unfold pkWeight
  rw [← hPe q hqt, ← he]

private theorem pkWeight_continuous_noise {L : ℝ≥0}
    (hF : LipschitzWith L (forceReg I N ρ)) (j : ℝ) {η ψ : Config N → ℝ}
    (hη : Continuous η) (hψ : Continuous ψ) (r : ℝ≥0) (z : Config N) :
    Continuous (fun w => pkWeight I (ρ := ρ) j η ψ w r z) := by
  have hc := (pkWeight_joint I hF j hη hψ r).comp_continuous
    (f := fun w : Fin N → C(ℝ≥0, Pos) => ((z,w),(r : ℝ)))
    (by fun_prop) (fun w => ⟨mem_univ _, r.2, le_rfl⟩)
  simpa only [Function.comp_def, Real.toNNReal_coe] using hc

private theorem pkCost_nonneg {L : ℝ≥0} (_hF : LipschitzWith L (forceReg I N ρ))
    {η : Config N → ℝ} (hη : ∀ z, 0 ≤ η z) (r : ℝ≥0)
    (w : Fin N → C(ℝ≥0, Pos)) (z : Config N) :
    0 ≤ pkCost I (ρ := ρ) η w r z :=
  intervalIntegral.integral_nonneg_of_forall r.2 (fun _ => hη _)

private theorem pkWeight_abs_le {L : ℝ≥0} (hF : LipschitzWith L (forceReg I N ρ))
    {j : ℝ} (hj : 0 ≤ j) {η ψ : Config N → ℝ} (hη : ∀ z, 0 ≤ η z)
    {B : ℝ} (hψ : ∀ z, |ψ z| ≤ B) (r : ℝ≥0)
    (w : Fin N → C(ℝ≥0, Pos)) (z : Config N) :
    |pkWeight I (ρ := ρ) j η ψ w r z| ≤ B := by
  unfold pkWeight
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hex : Real.exp (-(j * pkCost I (ρ := ρ) η w r z)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact neg_nonpos.mpr (mul_nonneg hj (pkCost_nonneg I hF hη r w z))
  calc
    _ ≤ |ψ (Phi I N ρ w r z)| * 1 := mul_le_mul_of_nonneg_left hex (abs_nonneg _)
    _ ≤ B := by simpa using hψ (Phi I N ρ w r z)

private theorem pkPhi_dist {L : ℝ≥0} (hF : LipschitzWith L (forceReg I N ρ))
    (w : Fin N → C(ℝ≥0, Pos)) (t r : ℝ≥0) (hr : r ≤ t) (z z' : Config N) :
    dist (Phi I N ρ w r z) (Phi I N ρ w r z') ≤
      dist z z' * Real.exp (((1 + L : ℝ≥0) : ℝ) * t) := by
  have h := regSol_dist_le hF (Real.sqrt (2 * I.σ)) w w z z'
    (D := 0) (T := (t : ℝ)) le_rfl
    (fun i a ha => by simp) (s := (r : ℝ)) ⟨r.2,hr⟩
  simpa [Phi] using h

private theorem pkCost_dist {L Lη : ℝ≥0} (hF : LipschitzWith L (forceReg I N ρ))
    {η : Config N → ℝ} (hη : LipschitzWith Lη η)
    (w : Fin N → C(ℝ≥0, Pos)) (t r : ℝ≥0) (hr : r ≤ t) (z z' : Config N) :
    |pkCost I (ρ := ρ) η w r z - pkCost I (ρ := ρ) η w r z'| ≤
      (Lη : ℝ) * dist z z' * Real.exp (((1 + L : ℝ≥0) : ℝ) * t) * t := by
  have hc (x : Config N) : Continuous (fun a : ℝ => η (Phi I N ρ w a.toNNReal x)) := by
    exact hη.continuous.comp ((regSol_continuous hF _ w x).comp
      (NNReal.continuous_coe.comp continuous_real_toNNReal))
  unfold pkCost
  rw [← intervalIntegral.integral_sub ((hc z).intervalIntegrable _ _)
    ((hc z').intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (r : ℝ))
    (C := (Lη : ℝ) * (dist z z' * Real.exp (((1 + L : ℝ≥0) : ℝ) * t)))
    (f := fun a => η (Phi I N ρ w a.toNNReal z) - η (Phi I N ρ w a.toNNReal z'))
    (fun a ha => by
      have ha' : a ∈ Ioc (0:ℝ) (r:ℝ) := by
        simpa only [uIoc_of_le (show (0:ℝ) ≤ (r:ℝ) from r.2)] using ha
      have har : a.toNNReal ≤ t := by
        have h : (a.toNNReal : ℝ) ≤ (t : ℝ) := by
          rw [Real.coe_toNNReal _ ha'.1.le]
          exact ha'.2.trans hr
        exact_mod_cast h
      exact (hη.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (pkPhi_dist I hF w t a.toNNReal har z z') Lη.2))
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg (show (0:ℝ) ≤ (r:ℝ) from r.2)] at h
  calc
    _ ≤ _ := h
    _ ≤ _ := by
      rw [mul_assoc (Lη : ℝ) (dist z z')]
      exact mul_le_mul_of_nonneg_left hr (by positivity)

private theorem pkExp_sub_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (C := 1)
    (fun x _ => Real.differentiable_exp x)
    (fun x (h : x ∈ Iic (0:ℝ)) => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero]
      exact Real.exp_le_exp.mpr h)
    (convex_Iic (0:ℝ)) hy hx
  simpa [Real.norm_eq_abs] using h

private theorem pkWeight_dist {L Lη Lψ : ℝ≥0}
    (hF : LipschitzWith L (forceReg I N ρ))
    {j : ℝ} (hj : 0 ≤ j) {η ψ : Config N → ℝ}
    (hη : LipschitzWith Lη η) (hη0 : ∀ z, 0 ≤ η z)
    (hψ : LipschitzWith Lψ ψ) {B : ℝ} (hψB : ∀ z, |ψ z| ≤ B)
    (t r : ℝ≥0) (hr : r ≤ t) (w : Fin N → C(ℝ≥0, Pos)) (z z' : Config N) :
    |pkWeight I (ρ := ρ) j η ψ w r z - pkWeight I (ρ := ρ) j η ψ w r z'| ≤
      ((Lψ : ℝ) + B * j * (Lη : ℝ) * t) * Real.exp (((1 + L : ℝ≥0) : ℝ) * t) * dist z z' := by
  let A := ψ (Phi I N ρ w r z)
  let A' := ψ (Phi I N ρ w r z')
  let E := Real.exp (-(j * pkCost I (ρ := ρ) η w r z))
  let E' := Real.exp (-(j * pkCost I (ρ := ρ) η w r z'))
  let D := dist z z' * Real.exp (((1 + L : ℝ≥0) : ℝ) * t)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hψB z)
  have hD : 0 ≤ D := by positivity
  have ha : |A-A'| ≤ (Lψ : ℝ) * D :=
    (hψ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (pkPhi_dist I hF w t r hr z z') Lψ.2)
  have he0 : 0 ≤ E := Real.exp_nonneg _
  have he1 : E ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hj (pkCost_nonneg I hF hη0 r w z)))
  have he : |E-E'| ≤ j * ((Lη : ℝ) * D * t) := by
    have hh := pkExp_sub_le
      (neg_nonpos.mpr (mul_nonneg hj (pkCost_nonneg I hF hη0 r w z)))
      (neg_nonpos.mpr (mul_nonneg hj (pkCost_nonneg I hF hη0 r w z')))
    change |E-E'| ≤ _ at hh
    refine hh.trans ?_
    rw [show -(j * pkCost I (ρ := ρ) η w r z) - -(j * pkCost I (ρ := ρ) η w r z') =
      -(j * (pkCost I (ρ := ρ) η w r z - pkCost I (ρ := ρ) η w r z')) by ring,
      abs_neg, abs_mul, abs_of_nonneg hj]
    apply mul_le_mul_of_nonneg_left _ hj
    simpa [D, mul_assoc] using pkCost_dist I hF hη w t r hr z z'
  change |A * E - A' * E'| ≤ _
  rw [show A * E - A' * E' = (A-A') * E + A' * (E-E') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg he0]
  have h1 : |A-A'| * E ≤ (Lψ : ℝ) * D := by
    calc
      _ ≤ |A-A'| * 1 := mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
      _ ≤ _ := by simpa using ha
  have h2 : |A'| * |E-E'| ≤ B * (j * ((Lη : ℝ) * D * t)) :=
    mul_le_mul (hψB _) he (abs_nonneg _) hB
  calc
    _ ≤ (Lψ : ℝ) * D + B * (j * ((Lη : ℝ) * D * t)) := add_le_add h1 h2
    _ = _ := by unfold D; ring

/-- The killed integrand varies continuously with the noise at fixed time and
initial condition. This supplies measurability in the duality argument. -/
theorem Pk_integrand_continuous_noise (hρ : 0 < ρ) (j : ℝ)
    {η ψ : Config N → ℝ} (hη : Continuous η) (hψ : Continuous ψ) (r : ℝ≥0) (z : Config N) :
    Continuous (fun w : Fin N → C(ℝ≥0, Pos) =>
      ψ (Phi I N ρ w r z) * Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ),
        η (Phi I N ρ w a.toNNReal z)))) := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  exact pkWeight_continuous_noise I hF j hη hψ r z

/-- Regularity of the killed semigroup (F1). -/
theorem Pk_props (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j) (η ψ : Config N → ℝ)
    (hη : ∃ L : ℝ≥0, LipschitzWith L η) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hψ : ∃ L : ℝ≥0, LipschitzWith L ψ) (B : ℝ)
    (hψB : ∀ z, |ψ z| ≤ B) (t : ℝ≥0) :
    (∀ z, Pk I N ρ W j η ψ 0 z = ψ z) ∧ (∀ r z, |Pk I N ρ W j η ψ r z| ≤ B) ∧
    (∀ r z, (∀ z', 0 ≤ ψ z') → 0 ≤ Pk I N ρ W j η ψ r z) ∧
    (∃ Lu : ℝ≥0, ∀ r : ℝ≥0, r ≤ t → LipschitzWith Lu (Pk I N ρ W j η ψ r)) ∧
    ContinuousOn (fun q : ℝ × Config N => Pk I N ρ W j η ψ q.1.toNNReal q.2) (Icc (0 : ℝ) t ×ˢ univ) := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  obtain ⟨Lη,hη⟩ := hη
  obtain ⟨Lψ,hψ⟩ := hψ
  let μ := Measure.pi fun _ : Fin N => W
  let : IsProbabilityMeasure μ := wienerPi_isProbabilityMeasure hW N
  have hB : 0 ≤ B := (abs_nonneg _).trans (hψB (0 : Config N))
  have hη0 (z : Config N) := (hη01 z).1
  have hw (r : ℝ≥0) (z : Config N) : Continuous (fun w => pkWeight I (ρ := ρ) j η ψ w r z) :=
    pkWeight_continuous_noise I hF j hη.continuous hψ.continuous r z
  have hbound (r : ℝ≥0) (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
      |pkWeight I (ρ := ρ) j η ψ w r z| ≤ B :=
    pkWeight_abs_le I hF hj hη0 hψB r w z
  have hint (r : ℝ≥0) (z : Config N) : Integrable (fun w => pkWeight I (ρ := ρ) j η ψ w r z) μ :=
    (integrable_const B).mono' (hw r z).aestronglyMeasurable
      (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hbound r z w)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z
    unfold Pk
    simp [Phi, regSol_zero hF]
  · intro r z
    change |∫ w, pkWeight I (ρ := ρ) j η ψ w r z ∂μ| ≤ B
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun w => pkWeight I (ρ := ρ) j η ψ w r z) (C := B)
      (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hbound r z w)
    simpa [Real.norm_eq_abs] using h
  · intro r z h
    exact integral_nonneg fun w => mul_nonneg (h _) (Real.exp_nonneg _)
  · let C := ((Lψ : ℝ) + B*j*(Lη : ℝ)*t) * Real.exp (((1+L : ℝ≥0) : ℝ)*t)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C.toNNReal, fun r hr => LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    rw [Real.coe_toNNReal _ hC, Real.dist_eq]
    change |(∫ w, pkWeight I (ρ := ρ) j η ψ w r z ∂μ) - ∫ w, pkWeight I (ρ := ρ) j η ψ w r z' ∂μ| ≤ _
    rw [← integral_sub (hint r z) (hint r z')]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun w => pkWeight I (ρ := ρ) j η ψ w r z - pkWeight I (ρ := ρ) j η ψ w r z') (C := C * dist z z')
      (Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs, C] using pkWeight_dist I hF hj hη hη0 hψ hψB t r hr w z z')
    simpa [Real.norm_eq_abs] using h
  · change ContinuousOn (fun q : ℝ × Config N =>
      ∫ w, pkWeight I (ρ := ρ) j η ψ w q.1.toNNReal q.2 ∂μ) _
    apply continuousOn_of_dominated (bound := fun _ => B)
    · intro q _
      exact (hint _ _).aestronglyMeasurable
    · intro q _
      exact Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hbound q.1.toNNReal q.2 w
    · exact integrable_const _
    · exact Eventually.of_forall fun w =>
        (pkWeight_joint I hF j hη.continuous hψ.continuous t).comp
          (by fun_prop : ContinuousOn (fun q : ℝ × Config N => ((q.2,w),q.1)) _)
          (fun q hq => ⟨mem_univ _, hq.1⟩)

end semigroup

end VPFPChaos
