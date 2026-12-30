module

public import RieszChaos.ProofsB.ZeroSub.ZstIBP
public import RieszChaos.ProofsB.FlatDyson

@[expose] public section

open Filter MeasureTheory Set RieszChaos.Proofs RieszChaos.I1
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

theorem zst_dyson_projection {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hq : ContDiff ℝ 1 (fun x => I1.dysonSol α f D.Φ φ t s (D.Φ 0 s x))) {B : ℝ}
    (hb : ∀ x, ‖fderiv ℝ (fun w => I1.dysonSol α f D.Φ φ t s (D.Φ 0 s w)) x‖ ≤ B)
    (y : Phase) :
    let a := fun x => I1.dysonSol α f D.Φ φ t s (D.Φ 0 s x)
    genAct α f D.Φ s (I1.dysonSol α f D.Φ φ t s) (D.Φ 0 s y) =
      -(∫ x, fderiv ℝ a x (0, linearisedForceKernel α f s x y) ∂vlasovMeasure f s) := by
  let a (x : Phase) := I1.dysonSol α f D.Φ φ t s (D.Φ 0 s x)
  let K (x : Pos) := rieszKernel α (x - y.1) - rieszField α f s x
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  obtain ⟨C, hC, hcb⟩ := flat_dysonSol_bound hf h1 hm D.frame φ
  have ha (x : Phase) : |a x| ≤ C := hcb t ht s hs _
  obtain ⟨L, hL, hdec⟩ := fc_schwartz_decay_fderiv hf.schwartz
  obtain ⟨P, hP, hp⟩ := fc_schwartz_decay_value hf.schwartz
  have hKm : Measurable K := ((pr_rieszKernel_measurable α).comp
    (measurable_id.sub_const y.1)).sub (fc_field_measurable hf hs')
  let w (z : Pos) := (1 + ‖z‖) ^ (-(4 : ℝ))
  have hw (z : Pos) : 0 ≤ w z := Real.rpow_nonneg (by positivity) _
  let G (x : Phase) := (‖K x.1‖ * w x.1) * w x.2
  have hG : Integrable G := by
    rw [Measure.volume_eq_prod]
    exact (fc_force_weight_integrable hf hα D.frame hs' y.1).mul_prod pr_ipow4_integrable
  have hwG (x : Phase) : japaneseBracket x ^ (-(8 : ℝ)) * ‖K x.1‖ ≤ 2^8 * G x :=
    (mul_le_mul_of_nonneg_right (pr_jb_pow_bound x) (norm_nonneg _)).trans_eq (by
      change (2^8 * (w x.1 * w x.2)) * ‖K x.1‖ = _
      unfold G
      ring)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have h₁ : Integrable (fun x : Phase => f s x * fderiv ℝ a x (0, K x.1)) := by
    refine (hG.const_mul (P * B * 2^8)).mono'
      (((hf.schwartz.contDiff s hs').continuous.measurable).mul
        (be_measurable_fderiv_apply hKm)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    calc
      _ ≤ (P * japaneseBracket x ^ (-(8 : ℝ))) * (B * ‖K x.1‖) :=
        mul_le_mul (hp s hs' x) (((fderiv ℝ a x).le_opNorm _).trans (by
          simpa using mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (K x.1))))
          (norm_nonneg _) (mul_nonneg hP (Real.rpow_nonneg (japaneseBracket_pos x).le _))
      _ = P * B * (japaneseBracket x ^ (-(8 : ℝ)) * ‖K x.1‖) := by ring
      _ ≤ P * B * (2^8 * G x) := mul_le_mul_of_nonneg_left (hwG x) (by positivity)
      _ = _ := by ring
  have h₂ : Integrable (fun x : Phase => a x * fderiv ℝ (f s) x (0, K x.1)) := by
    refine (hG.const_mul (C * L * 2^8)).mono'
      (hq.continuous.measurable.mul (be_measurable_fderiv_apply hKm)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ C * ((L * japaneseBracket x ^ (-(8 : ℝ))) * ‖K x.1‖) :=
        mul_le_mul (ha x) (((fderiv ℝ (f s) x).le_opNorm _).trans (by
          simpa using mul_le_mul_of_nonneg_right (hdec s hs' x) (norm_nonneg (K x.1))))
          (norm_nonneg _) hC
      _ = C * L * (japaneseBracket x ^ (-(8 : ℝ)) * ‖K x.1‖) := by ring
      _ ≤ C * L * (2^8 * G x) := mul_le_mul_of_nonneg_left (hwG x) (by positivity)
      _ = _ := by ring
  have h₃ : Integrable (fun x : Phase => f s x * a x) :=
    ((hf.classical.integrable s hs').const_mul C).mono'
      (((hf.schwartz.contDiff s hs').continuous.measurable).mul hq.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hf.nonnegative s hs' x), Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (ha x) (hf.nonnegative s hs' x))
  have hibp := zst_flat_ibp hf hs' hq h₁ h₂ h₃
  have hzero := FlatM4.pr_zero_mem_interval hf
  have hΦ : D.Φ s 0 (D.Φ 0 s y) = y := D.frame.characteristics.inverse hs' hzero y
  change genAct α f D.Φ s (I1.dysonSol α f D.Φ φ t s) (D.Φ 0 s y) =
    -(∫ x, fderiv ℝ a x (0, K x.1) ∂vlasovMeasure f s)
  unfold genAct physAct
  rw [hΦ, hibp, neg_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm _ _

#print axioms zst_dyson_projection

end RieszChaos.ProofsB
