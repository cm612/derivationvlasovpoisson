module

public import RieszChaos.ProofsB.ZeroSub.ZskHS

/-! # Density spaces as subspaces of Lebesgue L² -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {g : ℝ → Phase → ℝ} {t : ℝ}

theorem zsk_scale_sq {a x : ℝ} (ha : 0 ≤ a) :
    ‖Real.sqrt a * x‖ₑ ^ 2 = ENNReal.ofReal a * ‖x‖ₑ ^ 2 := by
  rw [eNorm_mul, mul_pow, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ha]

theorem zsk_density_eLpNorm (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z)
    {u : Phase → ℝ} (hu : Measurable u) :
    eLpNorm (fun z => Real.sqrt (g t z) * u z) 2 volume =
      eLpNorm u 2 (vlasovMeasure g t) := by
  have hs : Measurable (fun z => Real.sqrt (g t z) * u z) :=
    (Real.continuous_sqrt.measurable.comp hm).mul hu
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hs.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul volume hm.ennreal_ofReal
    (hu.eNorm.pow_const 2)]
  congr 1
  exact lintegral_congr fun z => zsk_scale_sq (hn z)

theorem zsk_density_memLp (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z)
    (u : Lp ℝ 2 (vlasovMeasure g t)) :
    MemLp (fun z => Real.sqrt (g t z) * u z) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((zsk_density_eLpNorm hm hn (Lp.stronglyMeasurable u).measurable).trans_lt (Lp.eLpNorm_lt_top u))

theorem zsk_density_ae {P : Phase → Prop} (hm : Measurable (g t))
    (h : ∀ᵐ z ∂vlasovMeasure g t, P z) : ∀ᵐ z : Phase ∂volume, 0 < g t z → P z := by
  have h' := (ae_withDensity_iff (μ := (volume : Measure Phase)) hm.ennreal_ofReal).1 h
  exact h'.mono fun z hz hp => hz (ENNReal.ofReal_pos.mpr hp).ne'

/-- Multiplying by the square root of the density embeds the density L²
space isometrically into Lebesgue L², even if the density vanishes. -/
noncomputable def zskDensityEmbedding (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z) :
    Lp ℝ 2 (vlasovMeasure g t) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure Phase) where
  toFun u := (zsk_density_memLp hm hn u).toLp _
  map_add' u v := by
    ext1
    filter_upwards [(zsk_density_memLp hm hn u).coeFn_toLp,
      (zsk_density_memLp hm hn v).coeFn_toLp,
      (zsk_density_memLp hm hn (u + v)).coeFn_toLp,
      Lp.coeFn_add ((zsk_density_memLp hm hn u).toLp _)
        ((zsk_density_memLp hm hn v).toLp _),
      zsk_density_ae hm (Lp.coeFn_add u v)] with z hu hv huv hadd h
    rw [huv, hadd, Pi.add_apply, hu, hv]
    rcases eq_or_lt_of_le (hn z) with hz | hz
    · simp [← hz]
    · rw [h hz, Pi.add_apply, mul_add]
  map_smul' r u := by
    ext1
    filter_upwards [(zsk_density_memLp hm hn u).coeFn_toLp,
      (zsk_density_memLp hm hn (r • u)).coeFn_toLp,
      Lp.coeFn_smul r ((zsk_density_memLp hm hn u).toLp _),
      zsk_density_ae hm (Lp.coeFn_smul r u)] with z hu hru hsm h
    rw [RingHom.id_apply, hru, hsm, Pi.smul_apply, hu]
    rcases eq_or_lt_of_le (hn z) with hz | hz
    · simp [← hz]
    · rw [h hz, Pi.smul_apply]
      simp only [smul_eq_mul]
      ring
  norm_map' u := by
    change ‖(zsk_density_memLp hm hn u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def, zsk_density_eLpNorm hm hn (Lp.stronglyMeasurable u).measurable]

theorem zsk_densityEmbedding_apply_ae (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z)
    (u : Lp ℝ 2 (vlasovMeasure g t)) :
    zskDensityEmbedding hm hn u =ᵐ[volume] fun z => Real.sqrt (g t z) * u z :=
  (zsk_density_memLp hm hn u).coeFn_toLp

#print axioms zsk_scale_sq
#print axioms zsk_density_eLpNorm
#print axioms zsk_density_memLp
#print axioms zsk_density_ae
#print axioms zskDensityEmbedding
#print axioms zsk_densityEmbedding_apply_ae

end RieszChaos.ProofsB
