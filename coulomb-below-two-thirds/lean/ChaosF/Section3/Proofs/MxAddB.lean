module

public import ChaosF.Section3.Proofs.MxAddB6
public import ChaosF.Section3.Proofs.MxAddD
public import ChaosF.Section3.Proofs.MxG2C2

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test (FILE MxAddB)

`mxd_addB`: the bound of `-∫ pairDiff` for the family `mxe_gE` of the additional test. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

/-- The test `mx_ge` satisfies the facts which the internal forces use. -/
lemma mxe_test_ge (M : ℕ) : mxe_TestStmt M
    (fun vs W Wr hh A0 bb ε s2 x v => mx_ge vs W Wr M hh A0 bb ε s2 x v) := by
  obtain ⟨C1, h1⟩ := mx_ge_b1 M
  obtain ⟨C5, h5⟩ := mx_ge_b5 M
  obtain ⟨C2, h2⟩ := mx_ge_b2 M
  refine ⟨|C1|, |C5|, |C2|, abs_nonneg _, abs_nonneg _, abs_nonneg _,
    fun vs W Wr hh A0 bb ε s2 hW hW1 hWr hWrW hvs hA hb hh0 hε hs2 => ?_⟩
  have hLg : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := mx_log_nonneg hε (ρ := 8 * hh) (by positivity)
    linarith
  have hΓ : ∀ v, 0 ≤ mx_Gam vs W M v := fun v => (mx_Gam_pos hW hvs M v).le
  refine ⟨mx_ge_contDiff vs W Wr M hh A0 bb ε s2 hW hWr hW1 hvs hA hb hh0 hε, fun x v => ?_,
    fun κ x v v' hκ => ?_, fun κ₀ φ x x' v hκ₀ hφ hφb => ?_⟩
  · have h := h1 vs W Wr hh A0 bb ε s2 x v 1 hW hWr hWrW hW1 hvs hA hb hh0 hε hs2 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C1) hLg) hs2) (hΓ v)) (pow_nonneg (Real.sqrt_nonneg _) _))
      (by split_ifs <;> norm_num)
  · have h := h5 vs W Wr hh A0 bb ε s2 κ x v v' hW hWr hWrW hW1 hvs hA hb hh0 hε hs2 hκ
    have hκ0 : 0 ≤ κ := le_trans (Real.sqrt_nonneg _) (hκ 0 ⟨le_rfl, zero_le_one⟩)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C5) hLg) hs2) (pow_nonneg hκ0 _)) (norm_nonneg _))
  · have h := h2 vs W Wr hh A0 bb ε s2 κ₀ φ x x' v hW hW1 hWr hWrW hvs hA hb hh0 hε hs2 hκ₀ hφ hφb
    have e : mx_Tq2 hh A0 bb W Wr ε x x' v = mxe_Tq hh A0 bb W Wr ε x x' v := rfl
    rw [e] at h
    refine le_trans ?_ h
    have hT : 0 ≤ mxe_Tq hh A0 bb W Wr ε x x' v := by
      have hp : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
      have hc : 0 ≤ mx_c Wr v := by unfold mx_c; positivity
      have hI : 0 ≤ ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun s _ => by split_ifs <;> norm_num
      unfold mxe_Tq
      refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
        (mul_nonneg (div_nonneg hc hp.le) (by split_ifs <;> norm_num))) (mul_nonneg (div_nonneg hc hp.le) hI)
    have := hΓ v
    have hi : (0 : ℝ) ≤ if ‖v‖ ≤ 2 * W then 1 else 0 := by split_ifs <;> norm_num
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) hT
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2) hLg) hs2) hκ₀) (hΓ v)) hi

/-- **Internal forces in the additional test** (piece P8 of `mixed_impulse`). -/
theorem mxd_addB (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR) (hocc : mxd_OccStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) (hS : SparsePartStmt) (hF : FixedStmt) (hζ : Cutoff ζ)
    (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C c p =>
      IntervalIntegrable (x.pairDiff (mxe_gE x M)) volume 0 x.t ∧
      -(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxe_gE x M) u) ≤
        C * logScale N ^ p * x.Zz + (N : ℝ) ^ (-c) * (x.Qs M + x.Qe M) :=
  mxe_addB_of (fun M vs W Wr hh A0 bb ε s2 x v => mx_ge vs W Wr M hh A0 bb ε s2 x v) mxe_test_ge ζ T pad Cf cf
    m₀ m₁ K CR hsum hocc hint hS hF hζ hK hCR

end ChaosF.Proofs
