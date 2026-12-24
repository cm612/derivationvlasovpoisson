module
public import RepulsiveChaos.Step.Rest.DwellMeasure
public import RepulsiveChaos.Step.Rest.CoreVisit

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Dyadic shells towards zero: the untruncated time-gap gives a finite
inverse-power integral for every σ < 1. At radius zero the real-valued
expression is defined as zero; the zero set is null by the same gap. -/
theorem core_power_dwell (a b u A R σ : ℝ) (hu : 0 < u) (hA : 0 ≤ A) (hR : 0 < R)
    (hσ : 0 < σ) (hσ' : σ < 1)
    (ρ : ℝ → ℝ) (hm : Measurable ρ) (hn : ∀ t,0 ≤ ρ t)
    (hgap : ∀ t ∈ Icc a b,∀ v ∈ Icc a b, |t-v| ≤ A*(ρ t+ρ v)/u) :
    (∫⁻ t in Icc a b, {t | ρ t ≤ R}.indicator (fun t => ENNReal.ofReal ((R/ρ t)^σ)) t) ≤
      ENNReal.ofReal (2*A*R/u*2^σ/(1-2^(σ-1))) := by
  let radius (m : ℕ) := R/(2:ℝ)^m
  let S (m : ℕ) := {t : ℝ | ρ t ≤ radius m}
  let W (m : ℕ) := ENNReal.ofReal (((2:ℝ)^(m+1))^σ)
  have hrad (m : ℕ) : 0 < radius m := by dsimp [radius]; positivity
  have hmeas (m : ℕ) : MeasurableSet (S m) := measurableSet_le hm measurable_const
  have hterm (m : ℕ) : Measurable ((S m).indicator (fun _ : ℝ => W m)) :=
    measurable_const.indicator (hmeas m)
  have hpoint : ∀ t, {t | ρ t ≤ R}.indicator (fun t => ENNReal.ofReal ((R/ρ t)^σ)) t ≤
      ∑' m : ℕ,(S m).indicator (fun _ => W m) t := by
    intro t
    by_cases ht : ρ t ≤ R
    · rw [Set.indicator_of_mem (show t ∈ {t | ρ t ≤ R} from ht)]
      by_cases hz : ρ t = 0
      · simp [hz,Real.zero_rpow hσ.ne']
      · have hp : 0 < ρ t := lt_of_le_of_ne (hn t) (Ne.symm hz)
        obtain ⟨m,hm1,hm2⟩ := exists_nat_pow_near ((one_le_div hp).2 ht) (by norm_num : (1:ℝ)<2)
        have hmr : ρ t ≤ radius m := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^m)).2 (by
          have hh := (le_div_iff₀ hp).1 hm1
          linarith)
        refine le_trans ?_ (ENNReal.le_tsum m)
        rw [Set.indicator_of_mem (show t ∈ S m from hmr)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hm2.le hσ.le)
    · rw [Set.indicator_of_notMem (show t ∉ {t | ρ t ≤ R} from ht)]
      exact zero_le
  have hvol (m : ℕ) : volume (Icc a b ∩ S m) ≤ ENNReal.ofReal (2*A*radius m/u) :=
    dwell_sublevel_measure a b u A (radius m) hu hA (hrad m).le ρ hgap
  have hbase : 0 < (2:ℝ)^(σ-1) := by positivity
  have hbase' : (2:ℝ)^(σ-1) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  calc
    _ ≤ ∫⁻ t in Icc a b, ∑' m : ℕ,(S m).indicator (fun _ => W m) t := lintegral_mono hpoint
    _ = ∑' m : ℕ,∫⁻ t in Icc a b,(S m).indicator (fun _ => W m) t :=
      lintegral_tsum (fun m => (hterm m).aemeasurable)
    _ ≤ ∑' m : ℕ,ENNReal.ofReal (2*A*R/u*2^σ)*(ENNReal.ofReal ((2:ℝ)^(σ-1)))^m := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [lintegral_indicator (hmeas m),lintegral_const,Measure.restrict_restrict (hmeas m),
        Measure.restrict_apply MeasurableSet.univ,univ_inter,inter_comm]
      refine (mul_le_mul_right (hvol m) _).trans_eq ?_
      unfold W radius
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow hbase.le,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num),← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
      -- factor the geometric slope 2^(σ-1) to the m-th power
      rw [show (σ-1)*(m:ℝ)=(m:ℝ)*σ-(m:ℝ) by ring,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
      ring
    _ = _ := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ hbase.le,← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hbase'),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1

/-- Zero distance can occur at most once under the unclamped gap. -/
theorem core_zero_measure (a b u A : ℝ) (hu : 0 < u) (hA : 0 ≤ A)
    (ρ : ℝ → ℝ) (hgap : ∀ t ∈ Icc a b,∀ v ∈ Icc a b, |t-v| ≤ A*(ρ t+ρ v)/u) :
    volume {t ∈ Icc a b | ρ t=0} = 0 := by
  have hh : {t ∈ Icc a b | ρ t=0}.Subsingleton := by
    intro t ht v hv
    have h := hgap t ht.1 v hv.1
    rw [ht.2,hv.2,add_zero,mul_zero,zero_div] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  exact hh.measure_zero volume

/-- Core visits of a priced reference edge: the integrable majorant and
zero-set assertion used in RP7. Radius 2ε is used so the outer/core
transition is fully included. -/
theorem reference_core_power_dwell (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
    ∀ S : Finset (Fin N), ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ e ∈ internalEdges s S,
    let d := fun t => pairDist (refStep s back t) e.1 e.2
    let f := {t : ℝ | d t ≤ 2*coreRadius δ N}.indicator (fun t => ((2*coreRadius δ N)/d t)^σ)
    IntegrableOn f (Icc s.a s.b) ∧ (∫ t in Icc s.a s.b,f t) ≤ C*coreRadius δ N/edgeSpeed s back e ∧
      volume {t ∈ Icc s.a s.b | d t=0}=0 := by
  obtain ⟨N₀,hgap⟩ := reference_core_time_gap δ T pad Cdata cdata Cgeom Kgeom hδ hδ'
  have hbase : (2:ℝ)^(σ-1)<1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let C := 8*(2:ℝ)^σ/(1-2^(σ-1))
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr hbase)
  refine ⟨C,hC,max N₀ 2,?_⟩
  intro N hN s hs hδs S back hP e he
  dsimp
  let d := fun t : ℝ => pairDist (refStep s back t) e.1 e.2
  let f := {t : ℝ | d t ≤ 2*coreRadius δ N}.indicator (fun t => ((2*coreRadius δ N)/d t)^σ)
  change IntegrableOn f (Icc s.a s.b) ∧
    (∫ t in Icc s.a s.b,f t) ≤ C*coreRadius δ N/edgeSpeed s back e ∧ volume {t ∈ Icc s.a s.b | d t=0}=0
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hcore : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hext := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne
  have hu := hext.2.2.1
  let ρ := fun t : ℝ => d (max s.a (min t s.b))
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hsCopy
  have hc : ContinuousOn d (Icc s.a s.b) := by
    unfold d pairDist
    have hci (i : Fin N) : ContinuousOn (fun t => (refStep s back t i).1) (Icc s.a s.b) :=
      continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hb back i)
    exact ((hci e.1).sub (hci e.2)).norm
  have hclamp (v : ℝ) : max s.a (min v s.b) ∈ Icc s.a s.b := ⟨le_max_left _ _,max_le hb.1 (min_le_right _ _)⟩
  have hρ : Continuous ρ := hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp
  have heq (v : ℝ) (hv : v ∈ Icc s.a s.b) : ρ v=d v := by simp [ρ,min_eq_left hv.2,max_eq_right hv.1]
  have hn (v : ℝ) : 0 ≤ ρ v := norm_nonneg _
  by_cases hvisit : ∃ t ∈ Icc s.a s.b,d t ≤ 2*coreRadius δ N
  · obtain ⟨τ,hτ,hτd⟩ := hvisit
    have hr : edgeRadius s back e ≤ 2*coreRadius δ N := by
      refine (hext.1.2 ⟨τ,hτ,rfl⟩).trans ?_
      unfold edgeRho
      rw [hδs]
      exact max_le (by linarith) hτd
    have hg (t : ℝ) (ht : t ∈ Icc s.a s.b) (v : ℝ) (hv : v ∈ Icc s.a s.b) :
      |t-v| ≤ 2*(ρ t+ρ v)/edgeSpeed s back e := by
      rw [heq t ht,heq v hv]
      exact hgap N ((le_max_left _ _).trans hN) s hs hδs S back hP e he hr t ht v hv
    let F := {t : ℝ | ρ t ≤ 2*coreRadius δ N}.indicator (fun t => ((2*coreRadius δ N)/ρ t)^σ)
    have hfEq (t : ℝ) (ht : t ∈ Icc s.a s.b) : f t=F t := by
      unfold f F
      simp only [Set.indicator_apply,Set.mem_setOf_eq,heq t ht]
    have hFm : Measurable F := ((measurable_const.div hρ.measurable).pow_const σ).indicator
      (measurableSet_le hρ.measurable measurable_const)
    have hFn (t : ℝ) : 0 ≤ F t := by
      unfold F
      by_cases ht : ρ t ≤ 2*coreRadius δ N <;> simp [Set.indicator_apply,ht, Real.rpow_nonneg (div_nonneg (by positivity : 0 ≤ 2*coreRadius δ N) (hn t))]
    have hlin := core_power_dwell s.a s.b (edgeSpeed s back e) 2 (2*coreRadius δ N) σ hu (by norm_num)
      (by positivity) hσ hσ' ρ hρ.measurable hn hg
    have hl : (∫⁻ t in Icc s.a s.b,ENNReal.ofReal (F t)) ≤ ENNReal.ofReal (C*coreRadius δ N/edgeSpeed s back e) := by
      convert hlin using 1
      · apply lintegral_congr
        intro t
        unfold F
        by_cases h : ρ t ≤ 2*coreRadius δ N <;> simp [Set.indicator_apply,h]
      · congr 1
        unfold C
        ring
    have hIF : IntegrableOn F (Icc s.a s.b) := by
      refine ⟨hFm.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
      simp_rw [fun t => Real.enorm_eq_ofReal (hFn t)]
      exact hl.trans_lt ENNReal.ofReal_lt_top
    have hae : f =ᵐ[volume.restrict (Icc s.a s.b)] F := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
      exact hfEq t ht
    refine ⟨hIF.congr hae.symm,?_,?_⟩
    · rw [integral_congr_ae hae]
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*coreRadius δ N/edgeSpeed s back e)).mp
      rw [ofReal_integral_eq_lintegral_ofReal hIF (Filter.Eventually.of_forall hFn)]
      exact hl
    · have hz := core_zero_measure s.a s.b (edgeSpeed s back e) 2 hu (by norm_num) ρ hg
      have he : {t ∈ Icc s.a s.b | d t=0} = {t ∈ Icc s.a s.b | ρ t=0} := by
        ext t
        constructor <;> intro ht <;> exact ⟨ht.1,by simpa [heq t ht.1] using ht.2⟩
      rw [he]
      exact hz
  · have hzero (t : ℝ) (ht : t ∈ Icc s.a s.b) : f t=0 := by
      unfold f
      exact Set.indicator_of_notMem (fun hh => hvisit ⟨t,ht,hh⟩) _
    have hae : f =ᵐ[volume.restrict (Icc s.a s.b)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
      exact hzero t ht
    refine ⟨(integrable_zero ℝ ℝ (volume.restrict (Icc s.a s.b))).congr hae.symm,?_,?_⟩
    · rw [integral_congr_ae hae,integral_zero]
      positivity
    · have he : {t ∈ Icc s.a s.b | d t=0}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hvisit ⟨t,ht.1,by rw [ht.2]; positivity⟩
      rw [he,measure_empty]

end RepulsiveChaos.StepRest
