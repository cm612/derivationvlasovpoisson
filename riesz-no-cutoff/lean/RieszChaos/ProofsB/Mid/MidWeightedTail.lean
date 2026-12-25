module

public import RieszChaos.ProofsB.Mid.MidIndependentVisit
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

/-- Integrate a normalized singular force using a mass bound below
unit level and the uniform t^(-3/2) tail above it. This includes α=2
and avoids any dyadic or exponent-dependent loss. -/
theorem mid_normalized_weighted_tail {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (F : X→ℝ) (hF : Integrable F μ)
    (hF0 : ∀ x,0≤F x) {M : ℝ} (hM : 0≤M)
    (hmass : μ.real univ≤M)
    (htail : ∀ t : ℝ,1<t→μ.real {x | t<F x}≤M*t^(-(3:ℝ)/2)) :
    ∫ x,F x ∂μ≤3*M := by
  let g : ℝ→ℝ := fun t=>μ.real {x | t<F x}
  have hg0 : ∀ t,0≤g t := fun _=>measureReal_nonneg
  have hg : Measurable g := (show Antitone (fun t : ℝ=>μ {x | t<F x}) from
    fun _ _ h=>measure_mono (fun _ hx=>h.trans_lt hx)).measurable.ennreal_toReal
  have hgi : ∀ t,g t≤M := fun t=>(measureReal_mono (subset_univ _)).trans hmass
  have hsmall : IntegrableOn g (Ioc (0:ℝ) 1) :=
    (integrableOn_const measure_Ioc_lt_top.ne).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (hg0 t)]; exact hgi t)
  have hpow : IntegrableOn (fun t : ℝ=>M*t^(-(3:ℝ)/2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1) zero_lt_one).const_mul M
  have hbig : IntegrableOn g (Ioi (1:ℝ)) :=
    hpow.mono' hg.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (hg0 t)]
      exact htail t ht)
  rw [hF.integral_eq_integral_meas_lt (ae_of_all _ hF0)]
  change (∫ t in Ioi 0,g t)≤_
  have hsplit : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h) <;> linarith
    · intro h
      by_cases h' : t≤1
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
  rw [←hsplit,setIntegral_union (by
    refine disjoint_left.2 ?_
    intro t h₁ h₂
    exact (not_lt_of_ge h₁.2) h₂) measurableSet_Ioi hsmall hbig]
  have Hs := setIntegral_mono_on hsmall
    (integrableOn_const measure_Ioc_lt_top.ne : IntegrableOn (fun _ : ℝ=>M) (Ioc 0 1))
    measurableSet_Ioc (fun t _=>hgi t)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc] at Hs
  norm_num at Hs
  have Hb := setIntegral_mono_on hbig hpow measurableSet_Ioi (fun t ht=>htail t ht)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1) zero_lt_one] at Hb
  norm_num at Hb
  linarith

end RieszChaos.ProofsB
