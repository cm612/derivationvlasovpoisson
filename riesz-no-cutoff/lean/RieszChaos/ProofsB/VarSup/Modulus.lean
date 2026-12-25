module

public import RieszChaos.ProofsB.VarSup.AffinityFormula
public import RieszChaos.ProofsB.VarSup.Hellinger
public import RieszChaos.ProofsB.VarSup.Transport
public import RieszChaos.ProofsB.VarSup.ProductRate

/-! # Affinity variation from the initial transport rate and the reference rate -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

variable {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N} {f q r : Phase → ℝ}

theorem varSup_affinity_dist (hS : IsRieszParticleFlow α S)
    (hf : IsPositiveProbabilityDensity f) (hq : IsPositiveProbabilityDensity q)
    (hr : IsPositiveProbabilityDensity r)
    (hmf : Measurable f) (hmq : Measurable q) (hmr : Measurable r) (t s : ℝ) :
    |(measureAffinity (particleLaw S f t) (initialProductLaw q N)).toReal -
      (measureAffinity (particleLaw S f s) (initialProductLaw r N)).toReal| ≤
      Real.sqrt ((N:ℝ) * ∫ x, |q x - r x|) +
      Real.sqrt (∫ Z, |jointDensity S f t Z - jointDensity S f s Z|) := by
  obtain ⟨ht,hit,hmt⟩ := varSup_joint_prob hS hf hmf t
  obtain ⟨hs,his,_⟩ := varSup_joint_prob hS hf hmf s
  obtain ⟨hp,hip,_⟩ := varSup_product_prob N hq hmq
  obtain ⟨hv,hiv,hmv⟩ := varSup_product_prob N hr hmr
  have ha := varSup_hellinger volume _ _ _ (fun z => (ht z).le)
    (fun z => (hp z).le) (fun z => (hv z).le) hit hip hiv hmt
  have hb := varSup_hellinger volume _ _ _ (fun z => (hv z).le)
    (fun z => (ht z).le) (fun z => (hs z).le) hiv hit his hmv
  rw [varSup_affinity_formula hS hf hq hmf hmq, varSup_affinity_formula hS hf hr hmf hmr]
  simp_rw [mul_comm (productDensity r _) (jointDensity S f _ _)] at hb
  exact (abs_sub_le _ _ _).trans (add_le_add
    (ha.trans (Real.sqrt_le_sqrt (varSup_tensor_dist N hq hr hmq hmr))) hb)

theorem varSup_joint_dist (hS : IsRieszParticleFlow α S)
    (hf : IsPositiveProbabilityDensity f) (hd : ContDiff ℝ 1 f)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : (∫⁻ Z : Config N, ‖varSupRate α f Z‖ₑ) ≤ ENNReal.ofReal (C*N)) (t s : ℝ) :
    (∫ Z, |jointDensity S f t Z - jointDensity S f s Z|) ≤ C * ((N:ℝ) * |t-s|) := by
  have h (u v : ℝ) (hu : u ≤ v) :
      (∫⁻ Z, ‖jointDensity S f u Z - jointDensity S f v Z‖ₑ) ≤
        ENNReal.ofReal (C * ((N:ℝ) * |u-v|)) := by
    have ht := varSup_transport hS _ (varSup_prod_smooth hd N) _ (varSup_rate_meas α hd N)
      (fun _ => rfl) (-v) (-u) (neg_le_neg hu)
    refine (ht.trans (mul_le_mul' le_rfl hb)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (neg_le_neg hu)), abs_of_nonpos (sub_nonpos.mpr hu)]
    congr 1
    ring
  have hb' : (∫⁻ Z, ‖jointDensity S f t Z - jointDensity S f s Z‖ₑ) ≤
      ENNReal.ofReal (C * ((N:ℝ) * |t-s|)) := by
    rcases le_total t s with hs | ht
    · exact h t s hs
    · simpa only [← ofReal_norm, norm_sub_rev (jointDensity S f s _) (jointDensity S f t _),
        abs_sub_comm s t] using h s t ht
  have hi := ((varSup_joint_prob hS hf hd.continuous.measurable t).2.1.sub
    (varSup_joint_prob hS hf hd.continuous.measurable s).2.1).abs
  have hb'' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb'
  rw [ENNReal.toReal_ofReal (by positivity)] at hb''
  simp only [Real.eNorm_eq_ofReal_abs] at hb''
  refine le_trans (le_of_eq (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => abs_nonneg _) hi.aestronglyMeasurable)) hb''

theorem varSup_affinity_modulus (hS : IsRieszParticleFlow α S)
    (hf : IsPositiveProbabilityDensity f) (hd : ContDiff ℝ 1 f)
    (hq : IsPositiveProbabilityDensity q) (hr : IsPositiveProbabilityDensity r)
    (hmq : Measurable q) (hmr : Measurable r)
    {C D : ℝ} (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hb : (∫⁻ Z : Config N, ‖varSupRate α f Z‖ₑ) ≤ ENNReal.ofReal (C*N))
    (t s : ℝ) (hl : (∫ x, |q x - r x|) ≤ D * |t-s|) :
    |(measureAffinity (particleLaw S f t) (initialProductLaw q N)).toReal -
      (measureAffinity (particleLaw S f s) (initialProductLaw r N)).toReal| ≤
      (Real.sqrt D + Real.sqrt C) * Real.sqrt ((N:ℝ) * |t-s|) := by
  refine (varSup_affinity_dist hS hf hq hr hd.continuous.measurable hmq hmr t s).trans ?_
  rw [add_mul, ← Real.sqrt_mul hD, ← Real.sqrt_mul hc, mul_left_comm D]
  exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (by positivity)))
    (Real.sqrt_le_sqrt (varSup_joint_dist hS hf hd hc hb t s))

end RieszChaos.ProofsB
