module

public import RieszChaos.ProofsB.ZeroSub.ZsbRegMix

/-! # The weighted fixed-radius bound and measurability of the generator -/
@[expose] public section

open MeasureTheory RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T R t : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase} {g : Phase → ℝ}

theorem zsb_reg_measurable (hχ : SmoothCutoff χ) (hR : 0 < R)
    (hf : Continuous (f t)) (hs : Measurable (velocityScore f t))
    (hΦ : Measurable (Φ t 0)) :
    Measurable (Function.uncurry (regularisedPulledBackKernel α χ R f Φ t)) := by
  have hk := pr_regKernel_measurable (α := α) hχ hR
  have hρ := zlg_rho_meas hf
  have hF : StronglyMeasurable (fun p : Pos × Pos =>
      spatialDensity f t p.2 • regularisedKernel α χ R (p.1 - p.2)) :=
    (hρ.comp_measurable measurable_snd).smul
      (hk.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  have hm : Measurable (regularisedRieszField α χ R f t) := hF.integral_prod_right'.measurable
  have hx := measurable_fst.comp hΦ
  exact (hs.comp (hΦ.comp measurable_fst)).inner
    ((hk.comp ((hx.comp measurable_fst).sub (hx.comp measurable_snd))).sub
      (hm.comp (hx.comp measurable_fst)))

theorem zsb_absorb_score {u v A : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huA : u ≤ A) (hvA : v ≤ A) :
    u ^ (-(1/8 : ℝ)) ≤ (A^(1/8 : ℝ) * A^(1/4 : ℝ)) *
      u ^ (-(2*(1/8 : ℝ))) * v ^ (-(2*(1/8 : ℝ))) := by
  have hA := hu.trans_le huA
  have h : u ^ (-(1/8 : ℝ)) = (u^(1/8 : ℝ) * v^(1/4 : ℝ)) *
      u ^ (-(2*(1/8 : ℝ))) * v ^ (-(2*(1/8 : ℝ))) := by
    rw [mul_right_comm (u ^ (1/8 : ℝ)), mul_assoc, ← Real.rpow_add hv, ← Real.rpow_add hu]
    norm_num
  rw [h]
  gcongr <;> norm_num

theorem zsb_reg_weight (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hχ : SmoothCutoff χ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T, ∀ z w,
      ‖regularisedPulledBackKernel α χ R (zsbF hα hf g n) Φ t z w‖ ≤
        C * (zsbF hα hf g n 0 z) ^ (-(2*(1/8 : ℝ))) *
          (zsbF hα hf g n 0 w) ^ (-(2*(1/8 : ℝ))) := by
  have H := zsb_family hα hf hg
  obtain ⟨A,hA,h⟩ := H.decay 0
  obtain ⟨K,hK,hs⟩ := H.score (1/8) (by norm_num) (by norm_num)
  refine ⟨K * (A^(1/8 : ℝ) * A^(1/4 : ℝ)) * (2 * R^(-α)), by positivity,
    fun n hn t ht z w => ?_⟩
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hp := (H.trans n hn).positive 0 h0
  have hb : ∀ x, zsbF hα hf g n 0 x ≤ A := fun x => by
    simpa only [zsbF,pow_zero,one_mul] using h n hn 0 h0 x
  have hx := (hs n hn t ht).1 (Φ t 0 z)
  rw [zsb_row_eq hα hf hΦ g _ ht] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left
    (zsb_absorb_score (hp z) (hp w) (hb z) (hb w)) hK)
  have hv := zsb_reg_force hα hχ hR (H.prob n t ht) (H.meas n t ht) (Φ t 0 z) (Φ t 0 w)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hy hv (norm_nonneg _) ((norm_nonneg _).trans hy)).trans ?_)
  unfold zsbF
  exact le_of_eq (by ring)

#print axioms zsb_reg_measurable
#print axioms zsb_absorb_score
#print axioms zsb_reg_weight

end RieszChaos.ProofsB
