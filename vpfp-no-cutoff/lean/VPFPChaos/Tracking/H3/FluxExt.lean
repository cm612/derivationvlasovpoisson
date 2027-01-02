module

public import VPFPChaos.Tracking.H3.FluxNorm

/-!
# M6: exterior flux norm bound via the repaired H3 projection estimate
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.Support

/-- The scalar modulus `‖A(x_i - y_0)‖` used in the exterior projection. -/
noncomputable def trkH3_m6_testPhi (φ : Pos → ℝ) (N : ℕ) (k : ℕ) (i : Fin k)
    (z : Fin k → Phase) (y : Fin 1 → Phase) : ℝ :=
  ‖trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖

lemma trkH3_m6_testPhi_measurable {φ : Pos → ℝ} (N k : ℕ) (i : Fin k)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x)) :
    Measurable (Function.uncurry (trkH3_m6_testPhi φ N k i)) := by
  have hz : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hy : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => p.2 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
  have hposz : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.1 i).1) :=
    measurable_fst.comp hz
  have hposy : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.2 0).1) :=
    measurable_fst.comp hy
  have hsub : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      (p.1 i).1 - (p.2 0).1) := hposz.sub hposy
  have hcomp : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      ‖trkH3_A φ (trkH3_a N) ((p.1 i).1 - (p.2 0).1)‖) :=
    continuous_norm.measurable.comp (hA_meas.comp hsub)
  simpa [trkH3_m6_testPhi, Function.uncurry_def] using hcomp


lemma trkH3_m6_testPhi_measurable_right {φ : Pos → ℝ} (N k : ℕ) (i : Fin k)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x))
    (z : Fin k → Phase) :
    Measurable (fun y : Fin 1 → Phase => trkH3_m6_testPhi φ N k i z y) := by
  have hy0 : Measurable (fun y : Fin 1 → Phase => (y 0).1) :=
    measurable_fst.comp (measurable_pi_apply (0 : Fin 1))
  unfold trkH3_m6_testPhi
  exact continuous_norm.measurable.comp (hA_meas.comp (measurable_const.sub hy0))

/-- The exterior flux profile expressed with the `(k+1)`-marginal density. -/
noncomputable def trkH3_m6_extProfile
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk1 : k + 1 ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (i : Fin k) (z : Fin k → Phase) : Pos :=
  (((n : ℝ) - (k : ℝ)) / (N : ℝ)) •
    ∫ y : Fin 1 → Phase,
      (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
        (Fin.append z y) * Real.exp (α * (u s (y 0) - mfun t))) •
        trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)

/-- Pointwise norm bound of the exterior profile. -/
lemma trkH3_m6_extProfile_norm_le
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk1 : k + 1 ≤ n) (α : ℝ) (hN1 : 1 ≤ N)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (i : Fin k) (z : Fin k → Phase) :
    ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖ ≤
      (((n : ℝ) - (k : ℝ)) / (N : ℝ)) *
        ∫ y : Fin 1 → Phase,
          (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
            (Fin.append z y) * Real.exp (α * (u s (y 0) - mfun t))) *
          ‖trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖ := by
  classical
  have hc_nn : 0 ≤ ((n : ℝ) - (k : ℝ)) / (N : ℝ) := by
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hN0 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact div_nonneg (by linarith) (by linarith)
  unfold trkH3_m6_extProfile
  rw [norm_smul, Real.norm_of_nonneg hc_nn]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc_nn) ?_
  have hcongr : (∫ y : Fin 1 → Phase,
      ‖(trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append z y) * Real.exp (α * (u s (y 0) - mfun t))) •
        trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖
        ∂(volume : Measure (Fin 1 → Phase))) =
      ∫ y : Fin 1 → Phase,
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append z y) * Real.exp (α * (u s (y 0) - mfun t)) *
        ‖trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖ ∂(volume : Measure (Fin 1 → Phase)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg
      (trkSupport_trkH3_hdens_nonneg φ m N b M0 T E
        (k + 1) hk1 α u Gfun mfun fIn W Z t s (Fin.append z y)) (Real.exp_pos _).le)]
  rw [hcongr]

end VPFPChaos.Tracking.H3
