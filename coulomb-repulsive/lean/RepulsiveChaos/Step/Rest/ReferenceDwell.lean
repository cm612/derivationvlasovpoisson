module
public import RepulsiveChaos.Step.Rest.EdgePrices
public import RepulsiveChaos.Step.Rest.DwellMeasure
public import RepulsiveChaos.Step.Rest.DwellGap

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

theorem launch_mem_step {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c) (back : Bool) :
    stepLaunch s back ∈ Icc s.a s.b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,hb,_⟩ := hs
  unfold stepLaunch
  split_ifs
  · exact ⟨hb.1,le_rfl⟩
  · exact ⟨le_rfl,hb.1⟩

theorem step_time_padded {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c) (t : ℝ)
    (ht : t ∈ Icc s.a s.b) : t ∈ paddedWindow T pad := by
  obtain ⟨_,_,_,_,_,_,hd,_,_,ha,hb,_⟩ := hs
  exact paddedWindow_of_Icc hd.pad_pos ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩

theorem step_length_le_spacing {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c) :
    s.b-s.a ≤ spacingD N := by
  obtain ⟨_,_,_,_,_,ht,_,_,_,_,_,hlen⟩ := hs
  have hD : 0 ≤ spacingD N := by unfold spacingD; positivity
  have hside : 0 ≤ stepSide s.tuning N := by unfold stepSide; exact mul_nonneg ht.1.le hD
  exact hlen.trans ((mul_le_of_le_one_left hside ht.2.2.2.1).trans (mul_le_of_le_one_left hD ht.2.1))

theorem refStep_deriv {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (t : ℝ) (ht : t ∈ Icc s.a s.b) (i : Fin N) :
    HasDerivAt (fun u => refStep s back u i) ((refStep s back t i).2,E s.f t (refStep s back t i).1) t := by
  have hstart := step_time_padded T pad C c s hs _ (launch_mem_step T pad C c s hs back)
  have hnow := step_time_padded T pad C c s hs t ht
  obtain ⟨_,_,_,_,_,_,_,htr,_,_,_,_⟩ := hs
  exact htr.1.deriv _ hstart t hnow _

theorem refStep_pair_vel_change {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (e : EdgeLabel N) (t : ℝ) (ht : t ∈ Icc s.a s.b) :
    ‖((refStep s back t e.1).2-(refStep s back t e.2).2)-
      ((physical s (stepLaunch s back) e.1).2-(physical s (stepLaunch s back) e.2).2)‖ ≤ 2*C*spacingD N := by
  let W (t : ℝ) := (refStep s back t e.1).2-(refStep s back t e.2).2
  let G (t : ℝ) := E s.f t (refStep s back t e.1).1-E s.f t (refStep s back t e.2).1
  have hder (t : ℝ) (ht : t ∈ Icc s.a s.b) : HasDerivWithinAt W (G t) (Icc s.a s.b) t := by
    have hf (i : Fin N) : HasDerivAt (fun v => (refStep s back v i).2) (E s.f t (refStep s back t i).1) t :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (refStep_deriv T pad C c s hs back t ht i)
    exact ((hf e.1).sub (hf e.2)).hasDerivWithinAt
  have hdom (t : ℝ) (ht : t ∈ Icc s.a s.b) : ‖G t‖ ≤ 2*C := by
    have hd := hs.2.2.2.2.2.2.1
    have hh (i : Fin N) : ‖E s.f t (refStep s back t i).1‖ ≤ C := by
      have h := hd.field_score_derivatives t (step_time_padded T pad C c s hs t ht) (refStep s back t i) 0 (by omega)
      simp only [norm_iteratedFDeriv_zero] at h
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
    exact (norm_sub_le _ _).trans (by linarith [hh e.1,hh e.2])
  have hstart := launch_mem_step T pad C c s hs back
  have hh := (convex_Icc s.a s.b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hdom hstart ht
  rw [Real.norm_eq_abs] at hh
  have habs : |t-stepLaunch s back| ≤ s.b-s.a := abs_le.2 ⟨by linarith [ht.1,hstart.2],by linarith [ht.2,hstart.1]⟩
  have hC := hs.2.2.2.2.2.2.1.C_pos
  unfold W at hh
  rw [refStep_self T pad C c s hs back e.1,refStep_self T pad C c s hs back e.2] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (habs.trans (step_length_le_spacing T pad C c s hs)) (by positivity))

theorem reference_pair_time_gap (δ T pad Cdata cdata : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
      ∀ back : Bool, ∀ e : EdgeLabel N, e.1 ≠ e.2 →
      ∀ t ∈ Icc s.a s.b, ∀ v ∈ Icc s.a s.b,
        |t-v| ≤ 2*(edgeRho s back e t+edgeRho s back e v)/edgeSpeed s back e := by
  have he := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (he.eventually_ge_atTop (4*Cdata))
  refine ⟨max N₀ 2,?_⟩
  intro N hN s hs hδs back e hne
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) hN2)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hcore : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e hne
  have hr := hExt.2.1
  rw [hδs] at hr
  have hrp : 0 < edgeRadius s back e := hcore.trans_le hr
  have heq : coreRadius δ N/spacingD N = ((N:ℝ)^δ)*spacingD N := by
    unfold coreRadius spacingD
    rw [← Real.rpow_sub hNp,← Real.rpow_add hNp]
    congr 1; ring
  have hsmall : 2*Cdata*spacingD N ≤ edgeRadius s back e/spacingD N/2 := by
    have h := mul_le_mul_of_nonneg_right (hN₀ N ((le_max_left _ _).trans hN)) hD.le
    change 4*Cdata*spacingD N ≤ (N:ℝ)^δ*spacingD N at h
    rw [← heq] at h
    have hh := div_le_div_of_nonneg_right hr hD.le
    linarith
  let X (t : ℝ) := (refStep s back t e.1).1-(refStep s back t e.2).1
  let W (t : ℝ) := (refStep s back t e.1).2-(refStep s back t e.2).2
  let U := (physical s (stepLaunch s back) e.1).2-(physical s (stepLaunch s back) e.2).2
  have hder (t : ℝ) (ht : t ∈ Icc s.a s.b) : HasDerivWithinAt X (W t) (Icc s.a s.b) t :=
    by
      have hf (i : Fin N) : HasDerivAt (fun v => (refStep s back v i).1) (refStep s back t i).2 t :=
        (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (refStep_deriv T pad Cdata cdata s hs back t ht i)
      exact ((hf e.1).sub (hf e.2)).hasDerivWithinAt
  have hW (t : ℝ) (ht : t ∈ Icc s.a s.b) : ‖W t-U‖ ≤ max ‖U‖ (edgeRadius s back e/spacingD N)/2 :=
    (refStep_pair_vel_change T pad Cdata cdata s hs back e t ht).trans
      (hsmall.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)))
  have hmin (t : ℝ) (ht : t ∈ Icc s.a s.b) : edgeRadius s back e ≤ max (coreRadius s.δ N) ‖X t‖ :=
    hExt.1.2 ⟨t,ht,rfl⟩
  exact time_gap_from_velocity s.a s.b (spacingD N) (edgeRadius s back e) (coreRadius s.δ N) hD hrp
    (step_length_le_spacing T pad Cdata cdata s hs) X W U hder hW hmin

theorem reference_pair_dwell (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, ∀ e ∈ internalEdges s S,
      IntegrableOn (fun t => charge N/(edgeRho s back e t)^2) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b,charge N/(edgeRho s back e t)^2) ≤ C*logScale N*edgeImpulse s back e := by
  obtain ⟨N₀,hgap⟩ := reference_pair_time_gap δ T pad Cdata cdata hδ
  refine ⟨16,by norm_num,max N₀ 2,?_⟩
  intro N hN s hs hδs S hS back e he
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hL := step_logScale_one_le hN2
  have hNp : (0:ℝ)<N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) hN2)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne
  have hr : 0 < edgeRadius s back e := (show 0 < coreRadius s.δ N by unfold coreRadius; positivity).trans_le hExt.2.1
  have hu := hExt.2.2.1
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hsCopy
  have hc : ContinuousOn (edgeRho s back e) (Icc s.a s.b) := by
    unfold edgeRho pairDist
    have hci (i : Fin N) : ContinuousOn (fun t => (refStep s back t i).1) (Icc s.a s.b) :=
      continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hb back i)
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => coreRadius s.δ N) (Icc s.a s.b)).sup' ((hci e.1).sub (hci e.2)).norm
  let ρ (t : ℝ) := edgeRho s back e (max s.a (min t s.b))
  have hmem (t : ℝ) : max s.a (min t s.b) ∈ Icc s.a s.b := ⟨le_max_left _ _,max_le hb.1 (min_le_right _ _)⟩
  have hρ : Continuous ρ := hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have heq (t : ℝ) (ht : t ∈ Icc s.a s.b) : ρ t=edgeRho s back e t := by simp [ρ,min_eq_left ht.2,max_eq_right ht.1]
  have hmin (t : ℝ) (ht : t ∈ Icc s.a s.b) : edgeRadius s back e ≤ ρ t := by rw [heq t ht]; exact hExt.1.2 ⟨t,ht,rfl⟩
  have hg (t : ℝ) (ht : t ∈ Icc s.a s.b) (v : ℝ) (hv : v ∈ Icc s.a s.b) :
      |t-v| ≤ 2*(ρ t+ρ v)/edgeSpeed s back e := by
    rw [heq t ht,heq v hv]
    exact hgap N ((le_max_left _ _).trans hN) s hs hδs back e (internalEdges_mem s S he).2.2.1.ne t ht v hv
  have hh := dwell_inverse_square s.a s.b (edgeSpeed s back e) 2 (edgeRadius s back e) hu (by norm_num) hr ρ hρ.measurable hmin hg
  have hBound : (∫⁻ t in Icc s.a s.b,ENNReal.ofReal ((edgeRho s back e t)^(-2:ℝ))) ≤ ENNReal.ofReal (16/(edgeRadius s back e*edgeSpeed s back e)) := by
    refine le_trans (le_of_eq ?_) (hh.trans_eq (by norm_num))
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=s.a) (b:=s.b))] with t ht
    rw [heq t ht]
  have hI : IntegrableOn (fun t => charge N/(edgeRho s back e t)^2) (Icc s.a s.b) :=
    (continuousOn_const.div (hc.pow 2) (fun t ht => pow_ne_zero _ ((hr.trans_le (hExt.1.2 ⟨t,ht,rfl⟩))).ne')).integrableOn_Icc
  refine ⟨hI,?_⟩
  have hnon (t : ℝ) : 0 ≤ charge N/(edgeRho s back e t)^2 := div_nonneg hq (sq_nonneg _)
  have hB : 0 ≤ 16*logScale N*edgeImpulse s back e := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (edgeImpulse_nn s back e)
  apply (ENNReal.ofReal_le_ofReal_iff hB).1
  rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnon)]
  have hpoint (t : ℝ) : ENNReal.ofReal (charge N/(edgeRho s back e t)^2) =
      ENNReal.ofReal (charge N)*ENNReal.ofReal ((edgeRho s back e t)^(-2:ℝ)) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul hq,Real.rpow_neg (show 0 ≤ edgeRho s back e t from (norm_nonneg _).trans (le_max_right _ _)),Real.rpow_ofNat]
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hBound _).trans ?_
  rw [← ENNReal.ofReal_mul hq]
  apply ENNReal.ofReal_le_ofReal
  unfold edgeImpulse
  have hP : 0 ≤ charge N/(edgeRadius s back e*edgeSpeed s back e) := by positivity
  calc
    _ = 16*(charge N/(edgeRadius s back e*edgeSpeed s back e)) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hP]

end RepulsiveChaos.StepRest
