module
public import RepulsiveChaos.Step.Rest.DoubleDwellActual

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Weighted single integral over the full step, controlling both launch
directions, from the same two dyadic bounds as RP4. -/
theorem weighted_dwell_of_single (a b t u A q r J : ℝ) (ht : t ∈ Icc a b)
    (hu : 0 < u) (hA : 0 ≤ A) (hq : 0 ≤ q) (hr : 0 < r) (hJ : 0 ≤ J)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hpos : ∀ w,0 < ρ w)
    (hmin : r ≤ ρ t) (hgap : ∀ w ∈ Icc a b, |t-w| ≤ A*(ρ t+ρ w)/u)
    (h2 : (∫ w in Icc a b,q/(ρ w)^2) ≤ 8*A*q/(r*u))
    (h1 : (∫ w in Icc a b,q/ρ w) ≤ 4*A*q*J/u) :
    (∫ w in Icc a b, |t-w| * (q/(ρ w)^2)) ≤
      (8+4*J)*A^2*q*ρ t/(r*u^2) := by
  let g : ℝ → ℝ := fun w => q/(ρ w)^2
  let f : ℝ → ℝ := fun w => q/ρ w
  have hg : Continuous g := continuous_const.div (hc.pow 2) fun w => pow_ne_zero _ (hpos w).ne'
  have hf : Continuous f := continuous_const.div hc fun w => (hpos w).ne'
  have hle : ∀ w ∈ Icc a b, |t-w| * g w ≤ (A/u)*(ρ t*g w+f w) := by
    intro w hw
    have hnon : 0 ≤ g w := div_nonneg hq (sq_nonneg _)
    calc
      _ ≤ (A*(ρ t+ρ w)/u)*g w := mul_le_mul_of_nonneg_right (hgap w hw) hnon
      _ = _ := by dsimp [g,f]; field_simp [hu.ne',(hpos w).ne']
  have hcg : Continuous (fun w => |t-w| * g w) := (continuous_const.sub continuous_id).abs.mul hg
  have hcf : Continuous (fun w => (A/u)*(ρ t*g w+f w)) :=
    continuous_const.mul ((continuous_const.mul hg).add hf)
  change (∫ w in Icc a b, |t-w| * g w) ≤ _
  calc
    _ ≤ ∫ w in Icc a b,(A/u)*(ρ t*g w+f w) :=
      setIntegral_mono_on (hcg.continuousOn.integrableOn_compact isCompact_Icc)
        (hcf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hle
    _ = (A/u)*(ρ t*(∫ w in Icc a b,g w)+∫ w in Icc a b,f w) := by
      rw [integral_const_mul,integral_add ((hg.continuousOn.integrableOn_compact isCompact_Icc).const_mul (ρ t))
        (hf.continuousOn.integrableOn_compact isCompact_Icc),integral_const_mul]
    _ ≤ (A/u)*(ρ t*(8*A*q/(r*u))+4*A*q*J/u) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (hpos t).le) h1) (div_nonneg hA hu.le)
    _ ≤ _ := by
      field_simp [hu.ne',hr.ne']
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) (mul_nonneg hq hJ)) (sub_nonneg.mpr hmin)]

theorem reference_pair_weighted_dwell (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, ∀ e ∈ internalEdges s S, ∀ t ∈ Icc s.a s.b,
      (∫ w in Icc s.a s.b, |t-w| * (charge N/(edgeRho s back e w)^2)) ≤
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
  have hg (v : ℝ) (hv : v ∈ Icc s.a s.b) (w : ℝ) (hw : w ∈ Icc s.a s.b) :
      |v-w| ≤ 2*(ρ v+ρ w)/edgeSpeed s back e := by
    rw [heq v hv,heq w hw]
    exact hgap N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs back e
      (internalEdges_mem s S he).2.2.1.ne v hv w hw
  obtain ⟨J,hJ,hJ'⟩ := dyadic_count_for_N N hN2
  have hmax (v : ℝ) (hv : v ∈ Icc s.a s.b) : ρ v < (2:ℝ)^J*edgeRadius s back e := by
    rw [heq v hv]
    exact (hratio N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS back e he v hv).trans_lt
      (mul_lt_mul_of_pos_right hJ hr)
  obtain ⟨h2,h1⟩ := real_dwell_bounds s.a s.b (edgeSpeed s back e) 2 (charge N) (edgeRadius s back e)
    hu (by norm_num) hq hr J ρ hρ hp (fun w _ => hmin w) hmax hg
  have hdouble := weighted_dwell_of_single s.a s.b t (edgeSpeed s back e) 2 (charge N) (edgeRadius s back e) (J:ℝ) ht
    hu (by norm_num) hq hr (by positivity) ρ hρ hp (hmin t) (hg t ht) h2 h1
  have he : (∫ w in Icc s.a s.b, |t-w| * (charge N/(edgeRho s back e w)^2)) =
      ∫ w in Icc s.a s.b, |t-w| * (charge N/(ρ w)^2) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    change |t-w| * (charge N/(edgeRho s back e w)^2) = |t-w| * (charge N/(ρ w)^2)
    rw [heq w hw]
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


theorem reference_pair_dist_upper (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
      ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
        ∀ e ∈ internalEdges s S, ∀ t ∈ Icc s.a s.b,
          pairDist (refStep s back t) e.1 e.2 ≤ (4*Cgeom+2)*logScale N*spacingD N := by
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
  exact href

theorem reference_pair_dwell_sharp (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, ∀ e ∈ internalEdges s S,
      IntegrableOn (fun t => charge N/(edgeRho s back e t)^2) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b,charge N/(edgeRho s back e t)^2) ≤ C*edgeImpulse s back e := by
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
  have hB : 0 ≤ 16*edgeImpulse s back e := mul_nonneg (by norm_num) (edgeImpulse_nn s back e)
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
    _ ≤ _ := le_rfl


end RepulsiveChaos.StepRest
