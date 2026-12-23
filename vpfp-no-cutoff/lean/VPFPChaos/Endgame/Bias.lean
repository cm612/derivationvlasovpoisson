module

public import VPFPChaos.Endgame.Setting
import VPFPChaos.Limit.Field
import VPFPChaos.Endgame.IidQ

/-! Uniform error of the sharp far-field cutoff. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory Set VPFPChaos.Hierarchy
open scoped NNReal ENNReal

/-- The discarded near-field convolution is uniformly of order
`Dd N ^ (d0 - 2)`. Both terms are absolutely integrable. -/
theorem bias_bound (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T → ∀ x : Pos,
    ‖(∫ y, KD I (Dd S.N) (x - y) ∂(S.rho t)) - canonicalField I S.f (t : ℝ) x‖
      ≤ C * Dd S.N ^ (d0 - 2) := by
  obtain ⟨C,hC,hnear⟩ := kconv_near_bound I
  obtain ⟨_,_,hkconv⟩ := kconv_bound I
  refine ⟨C * max Cρ 0,16,fun S hN t ht x => ?_⟩
  have htime : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.2, NNReal.coe_le_coe.mpr ht⟩
  have hρ : PosLaw I.geom (S.rho t) Cρ := S.hρ t htime
  haveI : IsProbabilityMeasure (S.f t) := S.hsol.choose_spec.isProbabilityMeasure t htime
  haveI : IsProbabilityMeasure (S.rho t) := by
    constructor
    change ((S.f t).map Prod.fst) univ = 1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
  obtain ⟨r,hr,hr0,hρr,hL⟩ := hρ.dens
  let μ := volume.restrict I.geom.cell
  have hrμ : S.rho t = μ.withDensity (fun y => ENNReal.ofReal (r y)) := by
    have he : (S.rho t).restrict I.geom.cell = S.rho t :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ.cell)
    conv_lhs => rw [← he, hρr, restrict_withDensity (measurableSet_cell I.geom)]
  have hL1 : eLpNorm r 1 μ < ⊤ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hr.aestronglyMeasurable]
    have he (y : Pos) : ‖r y‖ₑ = ENNReal.ofReal (r y) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hr0 y)]
    simp_rw [he]
    have hmass := withDensity_apply (μ := μ) (fun y => ENNReal.ofReal (r y)) MeasurableSet.univ
    rw [← hrμ, measure_univ, setLIntegral_univ] at hmass
    rw [← hmass]
    simp
  have hLp : eLpNorm r 256 μ < ⊤ := hL.trans_lt ENNReal.ofReal_lt_top
  let d := Dd S.N
  have hn : (16 : ℝ) ≤ S.N := by exact_mod_cast hN
  have hd0 : 0 < d := Real.rpow_pos_of_pos (by linarith) _
  have hd1 : d ≤ 1/2 := by
    change (S.N : ℝ) ^ (-(3 / 8 : ℝ)) ≤ _
    calc
      _ ≤ (S.N : ℝ) ^ (-(1/4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ (16 : ℝ) ^ (-(1/4 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by norm_num)
      _ = _ := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [Real.rpow_neg]
  let F (y : Pos) := r y • I.K (x - y)
  let G (y : Pos) := r y • KD I d (x - y)
  have hF : Integrable F μ := (hkconv r hr hL1 hLp x).1
  have hG : Integrable G μ := by
    refine hF.norm.mono' (hr.smul ((measurable_KD I d).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    by_cases hh : d ≤ dper I.geom (x-y)
    · simp [G, F, KD, hh]
    · simp [G, F, KD, hh]
  have htop : ∀ᵐ y ∂μ, ENNReal.ofReal (r y) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hconv (K : Pos → Pos) :
      (∫ y, K y ∂(S.rho t)) = ∫ y, r y • K y ∂μ := by
    rw [hrμ, integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal htop]
    simp_rw [ENNReal.toReal_ofReal (hr0 _)]
  rw [show canonicalField I S.f (t : ℝ) x = ∫ y, I.K (x-y) ∂(S.rho t) by rfl, hconv, hconv]
  change ‖(∫ y, G y ∂μ) - (∫ y, F y ∂μ)‖ ≤ _
  rw [← integral_sub hG hF]
  have hdiff : (fun y => G y - F y) = fun y =>
      -(if dper I.geom (x-y) < d then r y • I.K (x-y) else 0) := by
    funext y
    by_cases hh : d ≤ dper I.geom (x-y)
    · simp [G, F, KD, hh, not_lt_of_ge hh]
    · simp [G, F, KD, hh, lt_of_not_ge hh]
  rw [hdiff, integral_neg, norm_neg]
  calc
    _ ≤ C * d ^ (1 - 3 / (256 : ℝ)) * (eLpNorm r 256 μ).toReal := hnear r hr x d hd0 hd1 hLp
    _ ≤ C * d ^ (1 - 3 / (256 : ℝ)) * max Cρ 0 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (Real.rpow_nonneg hd0.le _))
      simpa [ENNReal.toReal_ofReal'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
    _ = _ := by
      rw [show d0 - 2 = 1 - 3 / (256 : ℝ) by norm_num [d0]]
      change _ = C * max Cρ 0 * d ^ (1 - 3 / (256 : ℝ))
      ring

end VPFPChaos.Endgame
