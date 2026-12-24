module
public import RepulsiveChaos.Step.Rest.ReferenceDwell
public import RepulsiveChaos.Step.Rest.DoubleDwell

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Number of dyadic shells sufficient for a polynomial ratio. -/
theorem dyadic_count_for_N (N : ℕ) (hN : 2 ≤ N) :
    ∃ J : ℕ, (N:ℝ)^2 < (2:ℝ)^J ∧ (J:ℝ) ≤ 5*logScale N := by
  let J := ⌈4*logScale N⌉₊
  have hL := step_logScale_one_le hN
  have hL0 : 0 ≤ 4*logScale N := by linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlogN : Real.log (N:ℝ) < logScale N := by
    unfold logScale
    rw [Real.log_mul (by norm_num) hNp.ne']
    linarith
  have hj : 4*logScale N ≤ (J:ℝ) := by
    dsimp [J]
    push_cast
    linarith [Nat.le_ceil (4*logScale N)]
  refine ⟨J,?_,?_⟩
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ (J:ℝ) by positivity)]
  · dsimp [J]
    push_cast
    have hh := Nat.ceil_lt_add_one hL0
    linarith

/-- Real-integral form of the two dyadic shell estimates. -/
theorem real_dwell_bounds (a b u A q r : ℝ) (hu : 0 < u) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hr : 0 < r) (J : ℕ) (ρ : ℝ → ℝ) (hc : Continuous ρ)
    (hp : ∀ w,0<ρ w) (hmin : ∀ w ∈ Icc a b,r ≤ ρ w)
    (hmax : ∀ w ∈ Icc a b,ρ w < (2:ℝ)^J*r)
    (hgap : ∀ t ∈ Icc a b,∀ v ∈ Icc a b, |t-v| ≤ A*(ρ t+ρ v)/u) :
      (∫ w in Icc a b,q/(ρ w)^2) ≤ 8*A*q/(r*u) ∧
      (∫ w in Icc a b,q/ρ w) ≤ 4*A*q*J/u := by
  have h2 := dwell_inverse_square a b u A r hu hA hr ρ hc.measurable hmin hgap
  have h1 := dwell_inverse_linear a b u A r hu hA hr J ρ hc.measurable hmin hmax hgap
  have hi2 : IntegrableOn (fun w => q/(ρ w)^2) (Icc a b) :=
    (continuous_const.div (hc.pow 2) (fun w => pow_ne_zero _ (hp w).ne')).continuousOn.integrableOn_compact isCompact_Icc
  have hi1 : IntegrableOn (fun w => q/ρ w) (Icc a b) :=
    (continuous_const.div hc (fun w => (hp w).ne')).continuousOn.integrableOn_compact isCompact_Icc
  have he2 (w : ℝ) : ENNReal.ofReal (q/(ρ w)^2) =
      ENNReal.ofReal q * ENNReal.ofReal ((ρ w)^(-2:ℝ)) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul hq,Real.rpow_neg (hp w).le,Real.rpow_ofNat]
  have he1 (w : ℝ) : ENNReal.ofReal (q/ρ w) = ENNReal.ofReal q * ENNReal.ofReal ((ρ w)⁻¹) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul hq]
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8*A*q/(r*u))).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun w => div_nonneg hq (sq_nonneg _))]
    simp_rw [he2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h2 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq]
    congr 1
    ring
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4*A*q*(J:ℝ)/u)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun w => div_nonneg hq (hp w).le)]
    simp_rw [he1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq]
    congr 1
    ring

/-- A uniform polynomial upper bound on the ratio of reference radii.
It uses the physical component diameter and the co-moving position error,
not absolute positions. -/
theorem reference_rho_ratio (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
      ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
        ∀ e ∈ internalEdges s S, ∀ t ∈ Icc s.a s.b,
          edgeRho s back e t ≤ (N:ℝ)^2*edgeRadius s back e := by
  obtain ⟨N₁,hN₁⟩ := relative_scale_facts δ hδ hδ' Cgeom Kgeom
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (logPow_rpow_small (4*Cgeom+2) 1 1 1 (by norm_num) (by norm_num))
  refine ⟨max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs S hS back e he t ht
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N:ℝ) := by linarith
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hcore : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hL := step_logScale_one_le hN2
  have hd : 0 < stepSide s.tuning N := by
    unfold stepSide
    exact mul_pos hs.2.2.2.2.2.1.1 hD
  have hside : stepSide s.tuning N ≤ spacingD N :=
    mul_le_of_le_one_left hD.le hs.2.2.2.2.2.1.2.1
  have ⟨hei,hej,hij,hcomp⟩ := internalEdges_mem s S he
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e hij.ne
  have hr : coreRadius δ N ≤ edgeRadius s back e := hδs ▸ hExt.2.1
  have hγ : ContinuousOn (physical s) (Icc s.a s.b) := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hdist := (component_geometry (physical s) s.a s.b (stepSide s.tuning N)
    (ht.1.trans ht.2) hd hγ).2.2.2.2 e.1 e.2 hcomp t t ht ht
  have hdist' : ‖(physical s t e.1).1-(physical s t e.2).1‖ ≤ 4*spacingD N*(Cgeom*logScale N) :=
    hdist.trans (mul_le_mul (mul_le_mul_of_nonneg_left hside (by norm_num)) (hS.2.2.1 e.1 hei) (by positivity) (by positivity))
  have hpos (i : Fin N) (hi : i ∈ S) : ‖(physical s t i).1-(refStep s back t i).1‖ ≤ spacingD N := by
    refine (hS.2.2.2.2.1 back i hi t ht).trans ?_
    rw [hδs]
    exact (hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.2.1
  have href : ‖(refStep s back t e.1).1-(refStep s back t e.2).1‖ ≤ (4*Cgeom+2)*logScale N*spacingD N := by
    calc
      _ = ‖((refStep s back t e.1).1-(physical s t e.1).1)+
        ((physical s t e.1).1-(physical s t e.2).1)+((physical s t e.2).1-(refStep s back t e.2).1)‖ := by congr 1; abel
      _ ≤ _ := by
        have hA := norm_add_le ((refStep s back t e.1).1-(physical s t e.1).1) ((physical s t e.1).1-(physical s t e.2).1)
        have hB := norm_add_le (((refStep s back t e.1).1-(physical s t e.1).1)+((physical s t e.1).1-(physical s t e.2).1)) ((physical s t e.2).1-(refStep s back t e.2).1)
        rw [norm_sub_rev] at hA
        nlinarith [hpos e.1 hei,hpos e.2 hej,mul_nonneg (sub_nonneg.mpr hL) hD.le]
  have hfactor : (4*Cgeom+2)*logScale N ≤ N := by
    have h := hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
    rw [pow_one,Real.rpow_neg_one,← div_eq_mul_inv] at h
    exact (div_le_iff₀ hp).mp h |>.trans_eq (by ring)
  have hratio : spacingD N ≤ (N:ℝ)*coreRadius δ N := by
    unfold spacingD coreRadius
    nth_rw 2 [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  unfold edgeRho pairDist
  rw [hδs]
  apply max_le
  · exact hr.trans (le_mul_of_one_le_left ((hcore.le).trans hr) (by nlinarith))
  · calc
      _ ≤ (4*Cgeom+2)*logScale N*spacingD N := href
      _ ≤ (N:ℝ)*spacingD N := mul_le_mul_of_nonneg_right hfactor hD.le
      _ ≤ (N:ℝ)*((N:ℝ)*coreRadius δ N) := mul_le_mul_of_nonneg_left hratio hp.le
      _ = (N:ℝ)^2*coreRadius δ N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- RP4: actual reference-path double dwell, uniformly in either launch
direction. Scale count is O(log N), including the near-core shell. -/
theorem reference_pair_double_dwell (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, ∀ e ∈ internalEdges s S, ∀ t ∈ Icc s.a s.b,
      (∫ v in Icc s.a t, ∫ w in Icc s.a v, charge N/(edgeRho s back e w)^2) ≤
        C*edgeRho s back e t*logScale N*edgeImpulse s back e/edgeSpeed s back e := by
  obtain ⟨N₁,hgap⟩ := reference_pair_time_gap δ T pad Cdata cdata hδ
  obtain ⟨N₂,hratio⟩ := reference_rho_ratio δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  refine ⟨112,by norm_num,max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs S hS back e he t ht
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hL := step_logScale_one_le hN2
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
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
  let ρ (v : ℝ) := edgeRho s back e (max s.a (min v s.b))
  have hmem (v : ℝ) : max s.a (min v s.b) ∈ Icc s.a s.b := ⟨le_max_left _ _,max_le hb.1 (min_le_right _ _)⟩
  have hρ : Continuous ρ := hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have heq (v : ℝ) (hv : v ∈ Icc s.a s.b) : ρ v=edgeRho s back e v := by simp [ρ,min_eq_left hv.2,max_eq_right hv.1]
  have hmin (v : ℝ) : edgeRadius s back e ≤ ρ v := hExt.1.2 ⟨_,hmem v,rfl⟩
  have hp (v : ℝ) : 0 < ρ v := hr.trans_le (hmin v)
  have hsub : Icc s.a t ⊆ Icc s.a s.b := fun v hv => ⟨hv.1,hv.2.trans ht.2⟩
  have hg (v : ℝ) (hv : v ∈ Icc s.a t) (w : ℝ) (hw : w ∈ Icc s.a t) :
      |v-w| ≤ 2*(ρ v+ρ w)/edgeSpeed s back e := by
    rw [heq v (hsub hv),heq w (hsub hw)]
    exact hgap N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs back e
      (internalEdges_mem s S he).2.2.1.ne v (hsub hv) w (hsub hw)
  obtain ⟨J,hJ,hJ'⟩ := dyadic_count_for_N N hN2
  have hmax (v : ℝ) (hv : v ∈ Icc s.a t) : ρ v < (2:ℝ)^J*edgeRadius s back e := by
    rw [heq v (hsub hv)]
    exact (hratio N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS back e he v (hsub hv)).trans_lt
      (mul_lt_mul_of_pos_right hJ hr)
  obtain ⟨h2,h1⟩ := real_dwell_bounds s.a t (edgeSpeed s back e) 2 (charge N) (edgeRadius s back e)
    hu (by norm_num) hq hr J ρ hρ hp (fun w _ => hmin w) hmax hg
  have hdouble := double_dwell_of_single s.a t (edgeSpeed s back e) 2 (charge N) (edgeRadius s back e) (J:ℝ) ht.1
    hu (by norm_num) hq hr (by positivity) ρ hρ hp (hmin t)
    (fun w hw => by
      have hh := hg t ⟨ht.1,le_rfl⟩ w hw
      rwa [abs_of_nonneg (sub_nonneg.mpr hw.2)] at hh) h2 h1
  have he : (∫ v in Icc s.a t, ∫ w in Icc s.a v, charge N/(edgeRho s back e w)^2) =
      ∫ v in Icc s.a t, ∫ w in Icc s.a v, charge N/(ρ w)^2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    change charge N/(edgeRho s back e w)^2 = charge N/(ρ w)^2
    rw [heq w ⟨hw.1,hw.2.trans (hv.2.trans ht.2)⟩]
  rw [he]
  refine hdouble.trans ?_
  rw [heq t ht]
  unfold edgeImpulse
  have hfac : 0 ≤ charge N*edgeRho s back e t/(edgeRadius s back e*(edgeSpeed s back e)^2) := by
    rw [← heq t ht]
    exact div_nonneg (mul_nonneg hq (hp t).le) (mul_nonneg hr.le (sq_nonneg _))
  calc
    _ = ((8+4*(J:ℝ))*4)*(charge N*edgeRho s back e t/(edgeRadius s back e*(edgeSpeed s back e)^2)) := by ring
    _ ≤ (112*logScale N)*(charge N*edgeRho s back e t/(edgeRadius s back e*(edgeSpeed s back e)^2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hfac
    _ = _ := by field_simp [hr.ne',hu.ne']

end RepulsiveChaos.StepRest
