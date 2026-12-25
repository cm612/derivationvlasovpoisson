module

public import ChaosF.Section7.Proofs.HatErrE7

/-! # hat_error general lemma (E8): the difference of two `jimp`-type pairs -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set

namespace S7

/-- Two pairs `(∫ w_u D_u, ∫ D_u)` with weight `w_u = (b - u)/h ∈ [0,1]` differ by at most `∫ G` when the
integrands differ pointwise by at most `G`. -/
theorem hte_jimp_diff {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) (hba : b - a ≤ h)
    (DZ DH : ℝ → Pos) (G : ℝ → ℝ)
    (hZc : ContinuousOn DZ (Icc a b)) (hHc : ContinuousOn DH (Icc a b)) (hGc : ContinuousOn G (Icc a b))
    (hG : ∀ u ∈ Icc a b, ‖DZ u - DH u‖ ≤ G u) :
    ‖((∫ u in a..b, ((b - u) / h) • DZ u), (∫ u in a..b, DZ u)) -
        ((∫ u in a..b, ((b - u) / h) • DH u), (∫ u in a..b, DH u))‖ ≤ ∫ u in a..b, G u := by
  have key : ∀ w : ℝ → ℝ, ContinuousOn w (Icc a b) → (∀ u ∈ Icc a b, 0 ≤ w u ∧ w u ≤ 1) →
      ‖(∫ u in a..b, w u • DZ u) - ∫ u in a..b, w u • DH u‖ ≤ ∫ u in a..b, G u := by
    intro w hw hw01
    have hi1 : IntervalIntegrable (fun u => w u • DZ u) MeasureTheory.volume a b :=
      (ContinuousOn.smul hw hZc).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun u => w u • DH u) MeasureTheory.volume a b :=
      (ContinuousOn.smul hw hHc).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm hab) ?_
    refine hte_int_mono hab hGc (fun u _ => norm_nonneg _) (fun u hu => ?_)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw01 u hu).1]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hw01 u hu).2) (hG u hu)
  rw [Prod.mk_sub_mk, Prod.norm_def]
  apply max_le
  · refine key (fun u => (b - u) / h) ((continuousOn_const.sub continuousOn_id).div_const h) (fun u hu => ?_)
    exact ⟨div_nonneg (by linarith [hu.2]) hh.le, (div_le_one hh).2 (by linarith [hu.1])⟩
  · have := key (fun _ => (1 : ℝ)) continuousOn_const (fun u _ => ⟨zero_le_one, le_rfl⟩)
    simpa only [one_smul] using this

end S7

end ChaosF
