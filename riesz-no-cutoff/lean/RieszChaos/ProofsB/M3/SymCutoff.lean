module

public import RieszChaos.ProofsB.M3.SymJets
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set
open scoped BigOperators Topology

/-- The polynomial argument places the two transitions at radii `R` and
`2 * R`. It stays in the interior of the smooth domain of the cutoff. -/
noncomputable def mthree_symbol_cutoff (χ : ℝ → ℝ) (R : ℝ) (z : Phase) : ℝ :=
  χ ((2 + phaseNormSq (R⁻¹ • z)) / 3)

private theorem mthree_phase_sq_scale (R : ℝ) (z : Phase) :
    phaseNormSq (R • z) = R ^ 2 * phaseNormSq z := by
  simp only [phaseNormSq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_add]

/-- The rescaled phase cutoff is smooth at every phase point. -/
theorem mthree_symbol_cutoff_smooth {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mthree_symbol_cutoff χ R) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) phaseNormSq :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  let F := fun z => (2 + phaseNormSq (R⁻¹ • z)) / 3
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_const.add (hsq.comp (R⁻¹ • ContinuousLinearMap.id ℝ Phase).contDiff)).div_const 3
  exact contDiff_iff_contDiffAt.mpr fun z =>
    (hχ.contDiffOn.contDiffAt (Ici_mem_nhds (show 0 < F z by
      dsimp [F]
      linarith [phaseNormSq_nonneg (R⁻¹ • z)]))).comp z hF.contDiffAt

theorem mthree_symbol_cutoff_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {z : Phase} (hz : phaseNorm z ≤ R) :
    mthree_symbol_cutoff χ R z = 1 := by
  unfold mthree_symbol_cutoff
  refine hχ.eq_one _ (by linarith [phaseNormSq_nonneg (R⁻¹ • z)]) ?_
  have h := (Real.sqrt_le_iff.mp hz).2
  have hscale : (R⁻¹) ^ 2 * phaseNormSq z ≤ 1 := by
    rw [inv_pow, ← div_eq_inv_mul]
    exact (div_le_one (sq_pos_of_pos hR)).2 h
  rw [mthree_phase_sq_scale]
  linarith

theorem mthree_symbol_cutoff_zero {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {z : Phase} (hz : 2 * R ≤ phaseNorm z) :
    mthree_symbol_cutoff χ R z = 0 := by
  unfold mthree_symbol_cutoff
  apply hχ.eq_zero
  have h := (Real.le_sqrt (by positivity) (phaseNormSq_nonneg z)).mp hz
  have hscale : 4 ≤ (R⁻¹) ^ 2 * phaseNormSq z := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hR)]
    nlinarith
  rw [mthree_phase_sq_scale]
  linarith

private theorem mthree_phase_norm_continuous : Continuous phaseNorm := by
  unfold phaseNorm phaseNormSq
  exact ((continuous_norm.comp continuous_fst).pow 2 |>.add
    ((continuous_norm.comp continuous_snd).pow 2)).sqrt

private theorem mthree_phase_norm_ge_norm (z : Phase) : ‖z‖ ≤ phaseNorm z := by
  rw [phaseNorm, Prod.norm_def]
  exact max_le ((Real.le_sqrt (norm_nonneg _) (phaseNormSq_nonneg z)).mpr (by
    unfold phaseNormSq
    linarith [sq_nonneg ‖z.2‖]))
    ((Real.le_sqrt (norm_nonneg _) (phaseNormSq_nonneg z)).mpr (by
      unfold phaseNormSq
      linarith [sq_nonneg ‖z.1‖]))

theorem mthree_symbol_cutoff_exterior {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {z : Phase} (hz : 2 * R < phaseNorm z) :
    mthree_symbol_cutoff χ R =ᶠ[𝓝 z] (0 : Phase → ℝ) := by
  filter_upwards [(isOpen_lt continuous_const mthree_phase_norm_continuous).mem_nhds hz] with y hy
  exact mthree_symbol_cutoff_zero hχ hR hy.le

/-- Scaling the cutoff by `R` supplies one inverse radius for each derivative. -/
theorem mthree_symbol_cutoff_jets {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ j ≤ n, ∀ z,
      ‖iteratedFDeriv ℝ j (mthree_symbol_cutoff χ R) z‖ ≤ C * R⁻¹ ^ j := by
  let K := mthree_symbol_cutoff χ 1
  have hK := mthree_symbol_cutoff_smooth hχ 1
  have hbound (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z,
      ‖iteratedFDeriv ℝ j K z‖ ≤ A := by
    obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Phase) 2).exists_bound_of_continuousOn
      (hK.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    refine ⟨max A 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ Metric.closedBall (0 : Phase) 2
    · exact (hA z hz).trans (le_max_left _ _)
    · have hz' : 2 < phaseNorm z :=
        (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans_le
          (mthree_phase_norm_ge_norm z)
      have hext := mthree_symbol_cutoff_exterior hχ zero_lt_one (by simpa using hz')
      have hz0 := (hext.iteratedFDeriv ℝ j).eq_of_nhds
      change iteratedFDeriv ℝ j K z = _ at hz0
      rw [hz0, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  choose B hB hBK using hbound
  let C := ∑ j ∈ Finset.range (n + 1), B j
  refine ⟨C, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro R hR j hj z
  have hscale : mthree_symbol_cutoff χ R = fun x => K (R⁻¹ • x) := by
    funext x
    simp [K, mthree_symbol_cutoff]
  rw [hscale, iteratedFDeriv_comp_const_smul R⁻¹ (hK.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _), mul_comm C]
  refine mul_le_mul_of_nonneg_left ((hBK j _).trans ?_) (by positivity)
  exact Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_range.mpr (by omega))

/-- The smoothly truncated symbol agrees with the original on the inner ball. -/
noncomputable def mthree_truncated_symbol (χ : ℝ → ℝ) (R : ℝ)
    (a : ℝ → Phase → Pos) (s : ℝ) (z : Phase) : Pos :=
  mthree_symbol_cutoff χ R z • a s z

theorem mthree_truncated_symbol_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {a : ℝ → Phase → Pos} (s : ℝ) {z : Phase}
    (hz : phaseNorm z ≤ R) :
    mthree_truncated_symbol χ R a s z = a s z := by
  rw [mthree_truncated_symbol, mthree_symbol_cutoff_one hχ hR hz, one_smul]

theorem mthree_truncated_symbol_smooth {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (R : ℝ) (s : ℝ) (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ (⊤ : ℕ∞) (mthree_truncated_symbol χ R a s) :=
  (mthree_symbol_cutoff_smooth hχ R).smul (ha.smooth s hs)

/-- The symbol's polynomial growth on the cutoff ball controls all jets
of its truncation globally. The extra factor is explicit in the cutoff's jet bound. -/
theorem mthree_truncated_symbol_power_jets {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ ((N : ℝ) ^ τ) a s) z‖ ≤
          C * (N : ℝ) ^ ε := by
  obtain ⟨τ, hτ, B, hB, hbase⟩ := mthree_symbol_power_jets ha n hε
  obtain ⟨A, hA, hcut⟩ := mthree_symbol_cutoff_jets hχ n
  refine ⟨τ, hτ, 2 ^ n * A * B, by positivity, ?_⟩
  intro N hN s hs z j hj
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let R := (N : ℝ) ^ τ
  have hR : 1 ≤ R := Real.one_le_rpow hN' hτ.le
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  by_cases hz : phaseNorm z ≤ 2 * R
  · have hprod := norm_iteratedFDeriv_smul_le
      (mthree_symbol_cutoff_smooth hχ R) (ha.smooth s hs) z
      (n := j) (by simp)
    refine hprod.trans ?_
    have hterms : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (mthree_symbol_cutoff χ R) z‖ *
            ‖iteratedFDeriv ℝ (j - i) (a s) z‖ ≤
          (j.choose i : ℝ) * (A * (B * (N : ℝ) ^ ε)) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcut' : ‖iteratedFDeriv ℝ i (mthree_symbol_cutoff χ R) z‖ ≤ A :=
        (hcut R hR₀ i (hij.trans hj) z).trans (mul_le_of_le_one_right hA
          (pow_le_one₀ (inv_nonneg.mpr hR₀.le) (inv_le_one_of_one_le₀ hR)))
      have hbase' := hbase N hN s hs z hz (j - i) ((Nat.sub_le _ _).trans hj)
      rw [← mul_assoc]
      gcongr
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * (B * (N : ℝ) ^ ε)) :=
        Finset.sum_le_sum hterms
      _ = (2 : ℝ) ^ j * (A * (B * (N : ℝ) ^ ε)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      _ ≤ _ := by
        rw [mul_assoc (2 ^ n) A B, mul_assoc (2 ^ n) (A * B), mul_assoc A B]
        gcongr <;> norm_num
  · have hzero : mthree_truncated_symbol χ R a s =ᶠ[𝓝 z] (0 : Phase → Pos) := by
      filter_upwards [mthree_symbol_cutoff_exterior hχ hR₀ (lt_of_not_ge hz)] with y hy
      change mthree_symbol_cutoff χ R y = 0 at hy
      simp [mthree_truncated_symbol, hy]
    change ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ R a s) z‖ ≤ _
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

end RieszChaos.ProofsB
