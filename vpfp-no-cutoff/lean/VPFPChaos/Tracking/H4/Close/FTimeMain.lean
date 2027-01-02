module

public import VPFPChaos.Tracking.H4.Close.FTimeInt
public import VPFPChaos.Tracking.H4.Close.FGEq

/-!
# H4 closing: helper lemmas for the time bounds

Elementary facts used in the time bounds of `U`, `g_1`, `g_2`: almost every point of `(0,t]`
lies in `(0,t)`; `q ≥ 2`; the bound `g_j ≤ (M^{e} ∫ w)^{r}` for a bounded gradient; and the
identification of the `ENNReal`-valued `trkA4_g` with `ofReal` of `trkH4_gj`.

Main declarations: `trkH4f_ae_Ioc_Ioo`, `trkH4f_two_le_q`, `trkH4f_gj_bdd`,
`trkH4f_A4g_eq_ofReal_gj`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Almost every point of `(0,t]` lies in `(0,t)`. -/
lemma trkH4f_ae_Ioc_Ioo (t : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)), s ∈ Ioo (0 : ℝ) t := by
  have h1 : Ioo (0 : ℝ) t =ᵐ[volume] Ioc 0 t := Ioo_ae_eq_Ioc
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h1] with x hx
  intro hxI
  rw [hx]
  exact hxI

/-- `q = ⌈L⌉ ≥ 2` for `N ≥ 2`. -/
lemma trkH4f_two_le_q {N : ℕ} (hN : 2 ≤ N) : 2 ≤ trkH4_q N := by
  have hNpos : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL : (1 : ℝ) < trkH4_L N := by
    unfold trkH4_L
    have h := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < Real.exp 1 + (N : ℝ) by linarith)
    rwa [Real.log_exp] at h
  have hc : (1 : ℝ) < (trkH4_q N : ℝ) :=
    lt_of_lt_of_le hL (Nat.le_ceil _)
  have hc' : 1 < trkH4_q N := by exact_mod_cast hc
  omega

/-- The exponent `j q/(q-1)` is nonnegative for `q ≥ 2`. -/
lemma trkH4f_exp_nonneg {q j : ℕ} (hq : 2 ≤ q) :
    0 ≤ (j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact mul_nonneg (Nat.cast_nonneg j) (div_nonneg (by linarith) (by linarith))

/-- **Pointwise bound of `g_j`.** If `‖G z‖ ≤ M` on phase space, then `g_j ≤ (M^e ∫ w)^r`. -/
lemma trkH4f_gj_bdd {m lam M : ℝ} {q j : ℕ} (hm : 3 < m) (hlam : 0 < lam) (hq : 2 ≤ q)
    {G : Phase → Pos} (hM0 : 0 ≤ M) (hG : ∀ z, ‖G z‖ ≤ M) :
    (∫ z : Phase, ‖G z‖ ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) * trkH4_w m lam z) ^
        (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) ≤
      ((M ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) *
        ∫ z : Phase, trkH4_w m lam z) ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  have hwi : Integrable (trkH4_w m lam) (volume : Measure Phase) :=
    trkH4_weight_integrable hm hlam
  have he := trkH4f_exp_nonneg (j := j) hq
  have hpt : ∀ z : Phase, 0 ≤ trkH4_w m lam z := fun z => by
    unfold trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hle : ∫ z : Phase, ‖G z‖ ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) * trkH4_w m lam z ≤
      ∫ z : Phase, M ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) * trkH4_w m lam z := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun z =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hpt z)
    · exact hwi.const_mul _
    · exact Filter.Eventually.of_forall fun z => by
        apply mul_le_mul_of_nonneg_right _ (hpt z)
        exact Real.rpow_le_rpow (norm_nonneg _) (hG z) he
  rw [integral_const_mul] at hle
  have hI : 0 ≤ ∫ z : Phase, ‖G z‖ ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) * trkH4_w m lam z :=
    integral_nonneg fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hpt z)
  have hr : (0 : ℝ) ≤ 1 / ((q : ℝ) / ((q : ℝ) - 1)) := by
    have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    apply div_nonneg zero_le_one
    exact div_nonneg (by linarith) (by linarith)
  exact Real.rpow_le_rpow hI hle hr

/-- The `ENNReal`-valued `g_j` of the A4 interface (with exponent `jr = j`) is `ofReal` of the real
`g_j` of `trkH4`, for a continuous bounded gradient. -/
lemma trkH4f_A4g_eq {m lam M : ℝ} {q j : ℕ} (jr : ℝ) (hjr : jr = (j : ℝ))
    (hm : 3 < m) (hlam : 0 < lam) (hq : 2 ≤ q) {G : Phase → Pos} (hc : Continuous G)
    (hM0 : 0 ≤ M) (hG : ∀ z, ‖G z‖ ≤ M) :
    (∫⁻ z : Phase, ENNReal.ofReal (‖G z‖ ^ (jr * ((q : ℝ) / ((q : ℝ) - 1))) *
        trkH4_w m lam z)) ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) =
      ENNReal.ofReal ((∫ z : Phase, ‖G z‖ ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) *
        trkH4_w m lam z) ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  subst hjr
  have hr : (0 : ℝ) ≤ 1 / ((q : ℝ) / ((q : ℝ) - 1)) := by
    have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    apply div_nonneg zero_le_one
    exact div_nonneg (by linarith) (by linarith)
  exact trkH4f_lintegral_rpow_eq hm hlam (trkH4f_exp_nonneg hq) hr hc hM0 hG

end VPFPChaos.Tracking.H4.Close
