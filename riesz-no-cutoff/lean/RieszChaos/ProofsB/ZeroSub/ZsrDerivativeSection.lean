module

public import RieszChaos.ProofsB.ZeroSub.ZsrKernel

/-! # Weighted section derivatives of the Dyson integrand -/
@[expose] public section

open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Bound the derivative of an (L²) section by a product weight. -/
theorem zsr_kpLpD_le {D : Phase → Phase → Phase →L[ℝ] ℝ}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2))
    {C : ℝ} (hC : ∀ u v, ‖D u v‖ ≤ C)
    {w : Phase → ℝ} (hw : MemLp w 2 μ) (hw0 : ∀ z, 0 ≤ w z)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ u v, ‖D u v‖ ≤ A * w u * w v) (u : Phase) :
    ‖kpLpD (μ := μ) hDc hC u‖ ≤ A * ‖hw.toLp w‖ * w u := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hA (norm_nonneg _))
    (hw0 u)) (fun e => ?_)
  let a := A * w u * ‖e‖
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hA (hw0 u)) (norm_nonneg _)
  have hnorm : ‖a • hw.toLp w‖ = A * ‖hw.toLp w‖ * w u * ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    dsimp [a]
    ring
  rw [← hnorm, kpLpD_apply]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [MemLp.coeFn_toLp (kp_memLp_D (μ := μ) hDc hC u e),
    Lp.coeFn_smul a (hw.toLp w), hw.coeFn_toLp] with v hv h1 h2
  rw [hv, h1]
  change ‖D u v e‖ ≤ ‖a * (hw.toLp w) v‖
  rw [h2, Real.norm_of_nonneg (mul_nonneg ha (hw0 v))]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (h u v) (norm_nonneg _)).trans_eq (by dsimp [a]; ring))

private theorem zsr_comp_norm_le {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : E →L[ℝ] F} {f : F →L[ℝ] H} {b : ℝ}
    (hg : ‖g‖ ≤ 1) (hb : 0 ≤ b) (hf : ‖f‖ ≤ b) : ‖f.comp g‖ ≤ b :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hf hg (norm_nonneg _) hb).trans_eq (mul_one _))

set_option maxHeartbeats 400000 in
/-- The derivative of the Dyson pairing keeps one weight at each endpoint. -/
theorem zsr_kpBd_le {K : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {w : Phase → ℝ} (hw : MemLp w 2 μ) (hw0 : ∀ z, 0 ≤ w z)
    {A B U : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hv : ∀ r z y, |K r z y| ≤ A * w z * w y)
    (hd : ∀ r (x : Phase × Phase),
      ‖fderiv ℝ (fun y : Phase × Phase => K r y.1 y.2) x‖ ≤ B * w x.1 * w x.2)
    {r r' : ℝ} (hu : ‖pr_U G r r'‖ ≤ U) (x : Phase × Phase) :
    ‖kpBd hK G r r' x‖ ≤ (2 * A * B * U * ‖hw.toLp w‖ ^ 2) * w x.1 * w x.2 := by
  have h1 : ∀ r u v, ‖kpDsec (Kx := K) r u v‖ ≤ B * w u * w v := by
    intro r u v
    unfold kpDsec
    exact zsr_comp_norm_le (ContinuousLinearMap.norm_inl_le_one ℝ Phase Phase)
      (mul_nonneg (mul_nonneg hB (hw0 u)) (hw0 v)) (hd r (u, v))
  have h2 : ∀ r u v, ‖kpDsecL (Kx := K) r u v‖ ≤ B * w u * w v := by
    intro r u v
    unfold kpDsecL
    exact (zsr_comp_norm_le (ContinuousLinearMap.norm_inr_le_one ℝ Phase Phase)
      (mul_nonneg (mul_nonneg hB (hw0 v)) (hw0 u)) (hd r (v, u))).trans_eq (by ring)
  let m := ‖hw.toLp w‖
  have hm : 0 ≤ m := norm_nonneg _
  have hj1 := zsr_kpLpD_le (kpDsec_cont hK r) (kpDsec_bound hK r) hw hw0 hB (h1 r) x.1
  have hj2 := zsr_kpLpD_le (kpDsecL_cont hK r') (kpDsecL_bound hK r') hw hw0 hB (h2 r') x.2
  have hs1 := (zsr_sections_le hK hw hw0 hA hv r x.1).1
  have hs2 := (zsr_sections_le hK hw hw0 hA hv r' x.2).2
  have hd1 := zsr_comp_norm_le (ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := Phase) (F := Phase))
    (mul_nonneg (mul_nonneg hB hm) (hw0 x.1)) hj1
  have hd2 := zsr_comp_norm_le (ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := Phase) (F := Phase))
    (mul_nonneg (mul_nonneg hB hm) (hw0 x.2)) hj2
  have hup := (ContinuousLinearMap.le_opNorm (pr_U G r r') (kpSecL hK r' x.2)).trans
    (mul_le_mul hu hs2 (norm_nonneg _) hU)
  have hud := (ContinuousLinearMap.opNorm_comp_le (pr_U G r r') _).trans
    (mul_le_mul hu hd2 (norm_nonneg _) hU)
  unfold kpBd
  refine (norm_add_le _ _).trans (le_trans (b := U * (A * m * w x.2) * (B * m * w x.1) +
      (A * m * w x.1) * (U * (B * m * w x.2))) ?_ ?_)
  · apply add_le_add
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul hup hd1 (norm_nonneg _)
        (mul_nonneg hU (mul_nonneg (mul_nonneg hA hm) (hw0 x.2)))
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul hs1 hud (norm_nonneg _) (mul_nonneg (mul_nonneg hA hm) (hw0 x.1))
  · dsimp [m]
    ring_nf
    exact le_rfl

#print axioms zsr_kpLpD_le
#print axioms zsr_kpBd_le

end RieszChaos.ProofsB
