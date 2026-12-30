module

public import RieszChaos.ProofsB.VarSup.EncounterCount
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

namespace RieszChaos.ProofsB


/-- A fixed smooth bump on phase space, supported in the phase-space ball of
radius `1/2` around the origin and equal to `1` on the ball of radius `1/4`. -/
noncomputable def varSupBaseBumpData : ContDiffBump (0 : Phase) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The fixed bump function used to build the tests of `lem:tubes`. -/
noncomputable def varSupBaseBump (z : Phase) : ℝ := varSupBaseBumpData z

lemma varSup_baseBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) varSupBaseBump := varSupBaseBumpData.contDiff

lemma varSup_baseBump_mem_Icc (z : Phase) : varSupBaseBump z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨varSupBaseBumpData.nonneg, varSupBaseBumpData.le_one⟩

lemma varSup_baseBump_nonneg (z : Phase) : 0 ≤ varSupBaseBump z := varSupBaseBumpData.nonneg

lemma varSup_baseBump_le_one (z : Phase) : varSupBaseBump z ≤ 1 := varSupBaseBumpData.le_one

lemma varSup_baseBump_hasCompactSupport : HasCompactSupport varSupBaseBump :=
  varSupBaseBumpData.hasCompactSupport

lemma varSup_baseBump_support_eq : Function.support varSupBaseBump = Metric.ball (0 : Phase) (1 / 2 : ℝ) :=
  varSupBaseBumpData.support_eq

/-- Uniform bounds for all iterated derivatives up to order `j` of the fixed
bump (TeX 2337–2342: the fixed smooth bump on the unit cube). -/
lemma varSup_baseBump_iteratedFDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, k ≤ j → ∀ z : Phase,
      ‖iteratedFDeriv ℝ k varSupBaseBump z‖ ≤ C :=
  varSup_baseBump_hasCompactSupport.exists_bound_iteratedFDeriv varSup_baseBump_contDiff j

/-- The bump `h_a(z) = m^3 b(m(z-c_a))`, supported in the ball of radius
`1/(2m)` and of amplitude `m^3` (TeX 2339–2341).  Total in `m` and `c`. -/
noncomputable def varSupBumpAt (m : ℕ) (c : Phase) : Phase → ℝ :=
  fun z => (m : ℝ) ^ 3 * varSupBaseBump ((m : ℝ) • (z - c))

lemma varSup_bump_contDiff (m : ℕ) (c : Phase) : ContDiff ℝ (⊤ : ℕ∞) (varSupBumpAt m c) := by
  unfold varSupBumpAt
  exact contDiff_const.mul (varSup_baseBump_contDiff.comp (by fun_prop))

/-- Exact scaling formula for the iterated derivatives of `varSupBumpAt`. -/
lemma varSup_iteratedFDeriv_bumpAt (m : ℕ) (c : Phase) (k : ℕ) (z : Phase) :
    iteratedFDeriv ℝ k (varSupBumpAt m c) z =
      (m : ℝ) ^ 3 • ((m : ℝ) ^ k • iteratedFDeriv ℝ k varSupBaseBump ((m : ℝ) • (z - c))) := by
  unfold varSupBumpAt
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => varSupBaseBump ((m : ℝ) • (z - c))) :=
    varSup_baseBump_contDiff.comp (by fun_prop)
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Phase => varSupBaseBump ((m : ℝ) • (z - c))) z :=
    hsm.contDiffAt
  change iteratedFDeriv ℝ k (fun z : Phase => ((m : ℝ) ^ 3) • varSupBaseBump ((m : ℝ) • (z - c))) z = _
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_const_smul_apply' (h0.of_le hk)]
  congr 1
  have h1 : (fun z : Phase => varSupBaseBump ((m : ℝ) • (z - c))) =
      (fun w : Phase => varSupBaseBump ((m : ℝ) • w)) ∘ (fun z : Phase => z - c) := rfl
  rw [h1]
  change iteratedFDeriv ℝ k (fun z : Phase => (fun w : Phase => varSupBaseBump ((m : ℝ) • w)) (z - c)) z = _
  rw [iteratedFDeriv_comp_sub (f := fun w : Phase => varSupBaseBump ((m : ℝ) • w)) (a := c) (x := z) k]
  rw [iteratedFDeriv_comp_const_smul (m : ℝ) (varSup_baseBump_contDiff.of_le hk)]

lemma varSup_bump_nonneg (m : ℕ) (c : Phase) (z : Phase) : 0 ≤ varSupBumpAt m c z := by
  unfold varSupBumpAt
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (varSup_baseBump_nonneg _)

lemma varSup_bump_le (m : ℕ) (c : Phase) (z : Phase) :
    varSupBumpAt m c z ≤ (m : ℝ) ^ 3 := by
  unfold varSupBumpAt
  calc (m : ℝ) ^ 3 * varSupBaseBump ((m : ℝ) • (z - c))
      ≤ (m : ℝ) ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left (varSup_baseBump_le_one _) (by positivity)
    _ = (m : ℝ) ^ 3 := mul_one _

/-- A nonzero grid bump is within its support radius of the centre. -/
lemma varSup_bump_dist {m : ℕ} (hm : 1 ≤ m) {a z : Phase}
    (hz : varSupBumpAt m a z ≠ 0) : dist z a < 1 / (2 * (m : ℝ)) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hb : (m : ℝ) • (z - a) ∈ Function.support varSupBaseBump := by
    exact fun h => hz (by simp [varSupBumpAt, h])
  rw [varSup_baseBump_support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hm_pos, ← dist_eq_norm] at hb
  apply (lt_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
  nlinarith

/-- A grid bump attains its amplitude throughout the inner closed ball. -/
lemma varSup_bump_eq {m : ℕ} (hm : 1 ≤ m) {a z : Phase}
    (hz : dist z a ≤ 1 / (4 * (m : ℝ))) : varSupBumpAt m a z = (m : ℝ) ^ 3 := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hb : (m : ℝ) • (z - a) ∈ Metric.closedBall (0 : Phase) varSupBaseBumpData.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hm_pos, ← dist_eq_norm]
    change (m : ℝ) * dist z a ≤ 1 / 4
    have h := (le_div_iff₀ (show 0 < 4 * (m : ℝ) by positivity)).mp hz
    nlinarith
  rw [varSupBumpAt, varSupBaseBump, varSupBaseBumpData.one_of_mem_closedBall hb, mul_one]

end RieszChaos.ProofsB
