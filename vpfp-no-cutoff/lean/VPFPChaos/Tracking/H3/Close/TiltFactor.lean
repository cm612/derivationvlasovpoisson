module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.H3.Close.Kernel
public import VPFPChaos.Tracking.F2.BiasRefData
public import VPFPChaos.Tracking.Core.Unique.Bound
public import VPFPChaos.Tracking.S1.PosExistence
public import VPFPChaos.Tracking.A1.PotentialGradient
public import VPFPChaos.Tracking.A1.FieldTools
public import VPFPChaos.Tracking.H3.ANorm
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H3 corrected profile: tilt factor bound and measurability

This module supplies the elementary analytic infrastructure for the corrected,
tilted exterior flux profile `trkH3_m6_extProfile`:

* `trkH3M1_mollifier_to_P3`: the H3 mollifier predicate implies the P3 one;
* `trkH3M1_rho_isProbability`: the reference-position law is a probability measure;
* `trkH3M1_tilt_exp_le`: if `|α| ≤ a²` and both `|u|` and `|m|` are bounded
  by `C a⁻²`, then `exp (α (u - m)) ≤ exp (2 C)`;
* `trkH3M1_extProfile_measurable`: measurability of the tilted exterior profile
  in the retained configuration, using measurability of the time slice `u s`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.A4
open VPFPChaos.Tracking.Support

/-- The H3 mollifier predicate implies the P3 mollifier predicate. -/
lemma trkH3M1_mollifier_to_P3 {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    trkP3_Mollifier φ :=
  ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩

/-- The H3 backward kernel agrees definitionally with the P3 kernel. -/
lemma trkH3M1_Ja_eq_P3 (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) :
    trkH3_Ja φ a y x jc = trkP3_Ja φ a y x jc := rfl

/-- For a `RefData` datum the reference-position law at time `t` is a probability
measure. -/
lemma trkH3M1_rho_isProbability {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) (t : ℝ) :
    IsProbabilityMeasure (trkH3_rho fIn W γ t) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  unfold trkH3_rho oneLaw
  infer_instance

/-- **Tilt factor bound.**  If `|α| ≤ a²` and both `u` and `m` are bounded by
`C a⁻²`, the exponential tilt factor is at most `e^{2C}`. -/
lemma trkH3M1_tilt_exp_le {a C α x y : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hα : |α| ≤ a ^ 2) (hx : |x| ≤ C * a ^ (-(2 : ℝ)))
    (hy : |y| ≤ C * a ^ (-(2 : ℝ))) :
    Real.exp (α * (x - y)) ≤ Real.exp (2 * C) := by
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
  have hpow : a ^ 2 * a ^ (-(2 : ℝ)) = 1 := by
    calc a ^ 2 * a ^ (-(2 : ℝ))
        = a ^ (2 : ℝ) * a ^ (-(2 : ℝ)) := by rw [Real.rpow_two]
      _ = a ^ ((2 : ℝ) + (-(2 : ℝ))) := (Real.rpow_add ha 2 (-2)).symm
      _ = 1 := by norm_num
  have hdiff : |x - y| ≤ 2 * C * a ^ (-(2 : ℝ)) := by
    calc |x - y| ≤ |x| + |y| := abs_sub x y
      _ ≤ C * a ^ (-(2 : ℝ)) + C * a ^ (-(2 : ℝ)) := add_le_add hx hy
      _ = 2 * C * a ^ (-(2 : ℝ)) := by ring
  have hprod : |α| * |x - y| ≤ a ^ 2 * (2 * C * a ^ (-(2 : ℝ))) :=
    mul_le_mul hα hdiff (abs_nonneg _) ha2_nn
  have hle : |α * (x - y)| ≤ 2 * C := by
    rw [abs_mul]
    calc |α| * |x - y| ≤ a ^ 2 * (2 * C * a ^ (-(2 : ℝ))) := hprod
      _ = 2 * C * (a ^ 2 * a ^ (-(2 : ℝ))) := by ring
      _ = 2 * C := by rw [hpow, mul_one]
  have harg : α * (x - y) ≤ 2 * C := (le_abs_self _).trans hle
  exact Real.exp_le_exp.mpr harg

/-- The H3 Newton kernel `A = K - K_a` is measurable in its spatial argument. -/
lemma trkH3M1_A_measurable {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    Measurable (fun x : Pos => trkH3_A φ a x) := by
  have hA1 : trkA1_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  have hρ := VPFPChaos.Tracking.A1.trkA1_phi2_radialDensity hA1 ha
  have hfcont : Continuous (fun s : ℝ => s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (trkA1_phi2 φ a) s) :=
    (continuous_pow 2).mul hρ.prof_continuous
  have hθcont : Continuous (fun r : ℝ => VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) r) := by
    unfold VPFPChaos.Tracking.A1.trkA1_theta
    exact continuous_const.mul
      (intervalIntegral.continuous_primitive (fun x y => hfcont.intervalIntegrable x y) 0)
  have hAeq : ∀ x : Pos, trkH3_A φ a x =
      (1 - VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) ‖x‖) • kC x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hA0 : trkH3_A φ a 0 = 0 := by
        have hAdef : trkH3_A φ a 0 = trkA1_A φ a 0 := rfl
        rw [hAdef]
        unfold trkA1_A
        have hKa0 : trkA1_Ka φ a 0 = 0 := by
          unfold trkA1_Ka
          rw [VPFPChaos.Tracking.A1.trkA1_convK_zero hρ.radial]
        rw [hKa0]
        simp [kC]
      rw [hA0]
      simp [kC]
    · have hAdef : trkH3_A φ a x = trkA1_A φ a x := rfl
      rw [hAdef]
      exact VPFPChaos.Tracking.A1.trkA1_A_eq_smul hA1 ha hx
  rw [show (fun x : Pos => trkH3_A φ a x) =
      fun x : Pos => (1 - VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) ‖x‖) • kC x by
        funext x; exact hAeq x]
  have hcoef : Measurable (fun x : Pos => (1 - VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) ‖x‖)) :=
    measurable_const.sub (hθcont.measurable.comp continuous_norm.measurable)
  exact hcoef.smul VPFPChaos.Tracking.A1.trkA1_measurable_kC

/-- Measurability of the corrected (tilted) exterior flux profile in the retained
configuration, assuming measurability of the time slice `u s`. -/
lemma trkH3M1_extProfile_measurable
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk1 : k + 1 ≤ n)
    (α : ℝ) {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hu_meas : Measurable (u s)) (i : Fin k) :
    Measurable (fun z : Fin k → Phase =>
      trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z) := by
  unfold trkH3_m6_extProfile
  have hA : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x) :=
    trkH3M1_A_measurable hφ (trkH3_a_pos hN)
  have hd : Measurable (fun w : Fin (k + 1) → Phase =>
      trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w) :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  have hExp : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      Real.exp (α * (u s (p.2 0) - mfun t))) := by
    have hy0 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => p.2 0) :=
      (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
    have hus : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => u s (p.2 0)) :=
      hu_meas.comp hy0
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (hus.sub measurable_const))
  have huncurry : StronglyMeasurable (Function.uncurry fun (z : Fin k → Phase)
      (y : Fin 1 → Phase) =>
      (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append z y) * Real.exp (α * (u s (y 0) - mfun t))) •
        trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)) := by
    have h1 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append p.1 p.2) * Real.exp (α * (u s (p.2 0) - mfun t))) :=
      (hd.comp (trkH3_append_measurable k 1)).mul hExp
    have h2 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
        trkH3_A φ (trkH3_a N) ((p.1 i).1 - (p.2 0).1)) := by
      have hzi : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.1 i).1) :=
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
      have hy0 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.2 0).1) :=
        measurable_fst.comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)
      exact hA.comp (hzi.sub hy0)
    exact (h1.smul h2).stronglyMeasurable
  have hint : StronglyMeasurable (fun z : Fin k → Phase =>
      ∫ y : Fin 1 → Phase,
        (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
            (Fin.append z y) * Real.exp (α * (u s (y 0) - mfun t))) •
          trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1) ∂(volume : Measure (Fin 1 → Phase))) :=
    huncurry.integral_prod_right
  exact hint.measurable.const_smul (((n : ℝ) - (k : ℝ)) / (N : ℝ))

end VPFPChaos.Tracking.H3Close
