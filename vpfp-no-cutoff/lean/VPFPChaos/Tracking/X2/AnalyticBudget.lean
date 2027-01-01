module

public import VPFPChaos.Tracking.X2.AnalyticSup

/-!
# X2: deterministic budget constants for the analytic martingale bounds

This file provides the elementary growth estimates converting the chaining
moment constants and the union-bound threshold for the maximal component
martingale into the `C * log(e + N)` budget required by `trkX2PartBound`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- `trkX2_L N = log(e + N)` is at least one. -/
lemma trkX2_budget_L_ge_one (N : ℕ) : 1 ≤ trkX2_L N := by
  unfold trkX2_L
  have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

/-- `log N ≤ log(e + N)` for `N ≥ 1`. -/
lemma trkX2_log_le_budget_L {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ trkX2_L N := by
  unfold trkX2_L
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hle : (N : ℝ) ≤ Real.exp 1 + (N : ℝ) := by linarith [Real.exp_pos 1]
  exact Real.log_le_log hNpos hle

/-- A constant is dominated by `(C * L N)^r` for some `C > 0` independent of `N`. -/
lemma trkX2_const_le_budget_mul_L {B r : ℝ} (hB : 0 ≤ B) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, B ≤ (C * trkX2_L N) ^ r := by
  set C : ℝ := max 1 (B ^ (1 / r)) with hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hCpos, fun N => ?_⟩
  have hL1 : 1 ≤ trkX2_L N := trkX2_budget_L_ge_one N
  have hL0 : 0 ≤ trkX2_L N := by linarith
  have hCr : B ≤ C ^ r := by
    have hBpow : B ^ (1 / r) ≤ C := le_max_right _ _
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hB _) hBpow (by linarith : 0 ≤ r)
    have hleft : (B ^ (1 / r)) ^ r = B := by
      rw [← Real.rpow_mul hB]
      have h1 : (1 / r) * r = 1 := by
        field_simp [ne_of_gt (by linarith : 0 < r)]
      rw [h1, Real.rpow_one]
    rwa [hleft] at h
  have hLr1 : 1 ≤ (trkX2_L N) ^ r := by
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL1 (by linarith : 0 ≤ r)
    simpa using this
  calc B ≤ C ^ r := hCr
    _ = C ^ r * 1 := by ring
    _ ≤ C ^ r * (trkX2_L N) ^ r :=
        mul_le_mul_of_nonneg_left hLr1 (Real.rpow_nonneg hCpos.le _)
    _ = (C * trkX2_L N) ^ r := (Real.mul_rpow hCpos.le hL0).symm

/-- The single-martingale chaining budget is dominated by `(C * L N)^r`. -/
lemma trkX2_chainMomentBound_le_budget {r V T : ℝ} (hr : 1 ≤ r) (hV : 0 < V) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      trkX2_chainMomentBound r V T ≤ (C * trkX2_L N) ^ r :=
  trkX2_const_le_budget_mul_L (trkX2_chainMomentBound_nonneg hr hV hT) hr

/-- The union-bound threshold for the maximal component martingale. -/
noncomputable def trkX2_unionU (T : ℝ) (N : ℕ) : ℝ :=
  max (trkX2_chainU0 1 T)
    (Real.sqrt ((trkX2_chainU0 1 T) ^ 2 +
      Real.log (N : ℝ) / trkX2_chainA 1 T))

/-- The base chaining threshold is at most the union-bound threshold. -/
lemma trkX2_chainU0_le_unionU (T : ℝ) (N : ℕ) :
    trkX2_chainU0 1 T ≤ trkX2_unionU T N :=
  le_max_left _ _

/-- The union-bound threshold is at least one. -/
lemma trkX2_one_le_unionU {T : ℝ} (_hT : 0 < T) (N : ℕ) : 1 ≤ trkX2_unionU T N := by
  have h1 : 1 ≤ trkX2_chainU0 1 T := by
    unfold trkX2_chainU0
    exact le_max_left _ _
  exact h1.trans (trkX2_chainU0_le_unionU T N)

/-- The union-bound threshold absorbs the factor `N` in the exponential tail. -/
lemma trkX2_unionU_log_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) :
    Real.log (N : ℝ) ≤
      trkX2_chainA 1 T * ((trkX2_unionU T N) ^ 2 - (trkX2_chainU0 1 T) ^ 2) := by
  set A : ℝ := trkX2_chainA 1 T with hA
  have hApos : 0 < A := by rw [hA]; exact trkX2_chainA_pos (by norm_num) hT
  set U0 : ℝ := trkX2_chainU0 1 T with hU0
  have hlog0 : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ N)
  have hrad0 : 0 ≤ U0 ^ 2 + Real.log (N : ℝ) / A := by positivity
  have hle : Real.sqrt (U0 ^ 2 + Real.log (N : ℝ) / A) ≤ trkX2_unionU T N := by
    rw [hA, hU0]
    exact le_max_right _ _
  have hsq : U0 ^ 2 + Real.log (N : ℝ) / A ≤ (trkX2_unionU T N) ^ 2 := by
    have h1 := Real.sq_sqrt hrad0
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    linarith
  have hsub : Real.log (N : ℝ) / A ≤ (trkX2_unionU T N) ^ 2 - U0 ^ 2 := by linarith
  calc Real.log (N : ℝ) = A * (Real.log (N : ℝ) / A) := by
        field_simp [hApos.ne']
    _ ≤ A * ((trkX2_unionU T N) ^ 2 - U0 ^ 2) :=
        mul_le_mul_of_nonneg_left hsub hApos.le

/-- Square-root growth estimate `sqrt(L/A) ≤ L/sqrt A` for `L ≥ 1`. -/
lemma trkX2_sqrt_div_le {L A : ℝ} (hL1 : 1 ≤ L) (hA : 0 < A) :
    Real.sqrt (L / A) ≤ L / Real.sqrt A := by
  have hSApos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hy0 : 0 ≤ L / Real.sqrt A := by positivity
  refine (Real.sqrt_le_left hy0).mpr ?_
  rw [div_pow, Real.sq_sqrt hA.le]
  have hLle : L ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 1), hL1]
  exact div_le_div_of_nonneg_right hLle hA.le

/-- Uniform linear-in-`L` bound for the union-bound threshold. -/
lemma trkX2_unionU_le_mul_L {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) :
    trkX2_unionU T N ≤
      (trkX2_chainU0 1 T + (Real.sqrt (trkX2_chainA 1 T))⁻¹) * trkX2_L N := by
  set A : ℝ := trkX2_chainA 1 T with hA
  have hApos : 0 < A := by rw [hA]; exact trkX2_chainA_pos (by norm_num) hT
  set U0 : ℝ := trkX2_chainU0 1 T with hU0
  have hU01 : 1 ≤ U0 := by
    rw [hU0]; unfold trkX2_chainU0; exact le_max_left _ _
  have hU00 : 0 ≤ U0 := by linarith
  set L : ℝ := trkX2_L N with hL
  have hL1 : 1 ≤ L := trkX2_budget_L_ge_one N
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log (N : ℝ) ≤ L := trkX2_log_le_budget_L (by omega : 1 ≤ N)
  have hrad0 : 0 ≤ U0 ^ 2 + Real.log (N : ℝ) / A := by positivity
  have hle1 : Real.sqrt (U0 ^ 2 + Real.log (N : ℝ) / A) ≤
      U0 + Real.sqrt (L / A) := by
    have harg : U0 ^ 2 + Real.log (N : ℝ) / A ≤ U0 ^ 2 + L / A := by
      have := div_le_div_of_nonneg_right hlog hApos.le
      linarith
    have h1 : Real.sqrt (U0 ^ 2 + Real.log (N : ℝ) / A) ≤ Real.sqrt (U0 ^ 2 + L / A) :=
      Real.sqrt_le_sqrt harg
    have h2 : Real.sqrt (U0 ^ 2 + L / A) ≤ U0 + Real.sqrt (L / A) := by
      refine (Real.sqrt_le_left (by positivity : 0 ≤ U0 + Real.sqrt (L / A))).mpr ?_
      have hsq : (U0 + Real.sqrt (L / A)) ^ 2 =
          U0 ^ 2 + 2 * U0 * Real.sqrt (L / A) + L / A := by
        have hroot : (Real.sqrt (L / A)) ^ 2 = L / A := Real.sq_sqrt (by positivity)
        calc (U0 + Real.sqrt (L / A)) ^ 2
            = U0 ^ 2 + 2 * U0 * Real.sqrt (L / A) + (Real.sqrt (L / A)) ^ 2 := by ring
          _ = U0 ^ 2 + 2 * U0 * Real.sqrt (L / A) + L / A := by rw [hroot]
      rw [hsq]
      have hnonneg : 0 ≤ 2 * U0 * Real.sqrt (L / A) := by positivity
      linarith
    exact h1.trans h2
  have hle2 : Real.sqrt (L / A) ≤ L / Real.sqrt A := trkX2_sqrt_div_le hL1 hApos
  have hU0le : U0 ≤ U0 * L := by nlinarith [mul_nonneg hU00 (sub_nonneg.mpr hL1)]
  have hLdiv : L / Real.sqrt A = (Real.sqrt A)⁻¹ * L := by ring
  calc trkX2_unionU T N
      = max U0 (Real.sqrt (U0 ^ 2 + Real.log (N : ℝ) / A)) := by
        rw [hU0, hA]; rfl
    _ ≤ U0 + Real.sqrt (L / A) := max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hle1
    _ ≤ U0 + L / Real.sqrt A := by linarith
    _ = U0 + (Real.sqrt A)⁻¹ * L := by rw [hLdiv]
    _ ≤ U0 * L + (Real.sqrt A)⁻¹ * L := by linarith
    _ = (U0 + (Real.sqrt A)⁻¹) * L := by ring
    _ = (trkX2_chainU0 1 T + (Real.sqrt (trkX2_chainA 1 T))⁻¹) * trkX2_L N := by
        rw [hU0, hA, hL]

/-- The union-bound moment constant for the maximal component martingale. -/
noncomputable def trkX2_unionMomentBound (r T : ℝ) (N : ℕ) : ℝ :=
  (r + 1) * (trkX2_unionU T N) ^ r +
    16 * (r * 2 ^ r * (trkX2_unionU T N) ^ r +
      r * (1 / 2) * Real.Gamma (r / 2) *
        (trkX2_chainA 1 T / 2) ^ (-(r / 2)))

/-- The union-bound moment constant is dominated by `(C * L N)^r`. -/
lemma trkX2_unionMomentBound_le_budget {r T : ℝ} (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      trkX2_unionMomentBound r T N ≤ (C * trkX2_L N) ^ r := by
  set A : ℝ := trkX2_chainA 1 T with hA
  have hApos : 0 < A := by rw [hA]; exact trkX2_chainA_pos (by norm_num) hT
  set U0 : ℝ := trkX2_chainU0 1 T with hU0
  have hU01 : 1 ≤ U0 := by rw [hU0]; unfold trkX2_chainU0; exact le_max_left _ _
  have hU00 : 0 ≤ U0 := by linarith
  set CU : ℝ := U0 + (Real.sqrt A)⁻¹ with hCU
  have hCUpos : 0 < CU := by rw [hCU]; positivity
  set G : ℝ := Real.Gamma (r / 2) * (A / 2) ^ (-(r / 2)) with hG
  have hG0 : 0 ≤ G := by
    rw [hG]
    have hgamma : 0 ≤ Real.Gamma (r / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
    have hpow : 0 ≤ (A / 2) ^ (-(r / 2)) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg hgamma hpow
  set K : ℝ := ((r + 1) + 16 * r * 2 ^ r) * CU ^ r +
    16 * (r * (1 / 2) * G) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    have hCU0 : 0 ≤ CU ^ r := Real.rpow_nonneg hCUpos.le _
    have h2r : 0 ≤ (2 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) _
    positivity
  obtain ⟨C, hCpos, hCbound⟩ := trkX2_const_le_budget_mul_L hK0 hr
  refine ⟨C, hCpos, fun N hN => ?_⟩
  set L : ℝ := trkX2_L N with hL
  have hL1 : 1 ≤ L := trkX2_budget_L_ge_one N
  have hL0 : 0 ≤ L := by linarith
  have hU_le : trkX2_unionU T N ≤ CU * L := by
    simpa [CU, A, U0, L, hA, hU0, hL] using trkX2_unionU_le_mul_L hT hN
  have hU0' : 0 ≤ trkX2_unionU T N :=
    le_trans zero_le_one (trkX2_one_le_unionU hT N)
  have hUr_le : (trkX2_unionU T N) ^ r ≤ CU ^ r * L ^ r := by
    have h := Real.rpow_le_rpow hU0' hU_le (by linarith : 0 ≤ r)
    rwa [Real.mul_rpow hCUpos.le hL0] at h
  have hLr1 : 1 ≤ L ^ r := by
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL1 (by linarith : 0 ≤ r)
    simpa using this
  have hterm1 : (r + 1) * (trkX2_unionU T N) ^ r ≤ (r + 1) * (CU ^ r * L ^ r) :=
    mul_le_mul_of_nonneg_left hUr_le (by positivity)
  have hterm2 : 16 * (r * 2 ^ r * (trkX2_unionU T N) ^ r +
      r * (1 / 2) * Real.Gamma (r / 2) * (A / 2) ^ (-(r / 2))) ≤
      16 * (r * 2 ^ r * (CU ^ r * L ^ r) + r * (1 / 2) * G) := by
    have h2r : 0 ≤ (2 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) _
    have hbracket : r * 2 ^ r * (trkX2_unionU T N) ^ r +
        r * (1 / 2) * Real.Gamma (r / 2) * (A / 2) ^ (-(r / 2)) ≤
        r * 2 ^ r * (CU ^ r * L ^ r) + r * (1 / 2) * G := by
      have h1 : r * 2 ^ r * (trkX2_unionU T N) ^ r ≤ r * 2 ^ r * (CU ^ r * L ^ r) :=
        mul_le_mul_of_nonneg_left hUr_le (mul_nonneg (by linarith) h2r)
      have h2 : r * (1 / 2) * Real.Gamma (r / 2) * (A / 2) ^ (-(r / 2)) =
          r * (1 / 2) * G := by rw [hG]; ring
      linarith
    exact mul_le_mul_of_nonneg_left hbracket (by norm_num)
  have hKL : trkX2_unionMomentBound r T N ≤ K * L ^ r := by
    unfold trkX2_unionMomentBound
    calc (r + 1) * (trkX2_unionU T N) ^ r +
          16 * (r * 2 ^ r * (trkX2_unionU T N) ^ r +
            r * (1 / 2) * Real.Gamma (r / 2) *
              (trkX2_chainA 1 T / 2) ^ (-(r / 2)))
        ≤ (r + 1) * (CU ^ r * L ^ r) +
            16 * (r * 2 ^ r * (CU ^ r * L ^ r) + r * (1 / 2) * G) :=
          add_le_add hterm1 (by simpa [hA] using hterm2)
      _ = ((r + 1) + 16 * r * 2 ^ r) * CU ^ r * L ^ r +
            16 * (r * (1 / 2) * G) := by ring
      _ ≤ (((r + 1) + 16 * r * 2 ^ r) * CU ^ r +
            16 * (r * (1 / 2) * G)) * L ^ r := by
        have hK2_nonneg : 0 ≤ 16 * (r * (1 / 2) * G) := by
          have hr0 : 0 ≤ r := by linarith
          positivity
        have hdiff : 0 ≤ 16 * (r * (1 / 2) * G) * (L ^ r - 1) :=
          mul_nonneg hK2_nonneg (sub_nonneg.mpr hLr1)
        nlinarith
      _ = K * L ^ r := by rw [hK]
  have hKle : K ≤ C ^ r := by
    have h := hCbound 0
    have hL0_eq : trkX2_L 0 = 1 := by
      unfold trkX2_L
      simp
    rw [hL0_eq, mul_one] at h
    exact h
  have hCle : K * L ^ r ≤ (C * trkX2_L N) ^ r := by
    have hCnonneg : 0 ≤ C ^ r := Real.rpow_nonneg hCpos.le _
    have h1 := mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hL0 r)
    calc K * L ^ r ≤ C ^ r * L ^ r := h1
      _ = (C * L) ^ r := (Real.mul_rpow hCpos.le hL0).symm
      _ = (C * trkX2_L N) ^ r := by rw [hL]
  exact hKL.trans hCle

end VPFPChaos.Tracking.X2
