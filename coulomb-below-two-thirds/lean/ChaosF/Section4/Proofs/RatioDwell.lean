module
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section4.Proofs.RatioDwellCore
public import ChaosF.Section6.Proofs.CoarseScales
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem ratio_dyadic_count (N : ℕ) (hN : 2≤N) :
    ∃ J : ℕ, (N:ℝ)^2 < (2:ℝ)^J ∧ (J:ℝ)≤5*logScale N := by
  let J := ⌈4*logScale N⌉₊
  have ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN
  have hL0 : 0≤4*logScale N := by linarith
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlogN : Real.log (N:ℝ)<logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hn.ne']
    linarith
  have hj : 4*logScale N≤(J:ℝ) := Nat.le_ceil _
  refine ⟨J,?_,?_⟩
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hlog2 (show 0≤(J:ℝ) by positivity)]
  · have hh := Nat.ceil_lt_add_one hL0
    change (J:ℝ) < 4*logScale N+1 at hh
    linarith

/-- The two reference-pair impulse bounds needed by the relative
bootstrap. They hold independently of the physical path and the
bootstrap premise, on every one of the three step scales. -/
theorem ratio_pair_dwell (pad Cf cf : ℝ) (hCf : 0<Cf) :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → ∀ E : Env,
       E.Good pad Cf cf → I.InTime E.T → ∀ back : Bool, ∀ z z' : Phase,
       ‖z.2‖≤logScale N^2 → ‖z'.2‖≤logScale N^2 →
       let ρ := ratioRho I E back z z'
       let r := I.pr E back z z'
       let u := I.pu E back z z'
       let b := I.pb E back z z'
       (∫ v in Icc I.a I.b,charge N/(ρ v)^2)≤16*b ∧
       ∀ t∈Icc I.a I.b,
       (∫ v in Icc I.a I.b, |t-v| *(charge N/(ρ v)^2)) ≤
         112*logScale N*ρ t*b/u := by
  obtain ⟨N₁,hsm⟩ := ratio_small_steps Cf hCf
  obtain ⟨N₂,hsmall⟩ := RepulsiveChaos.polylog_le_rpow (0.1:ℝ) 1 (by norm_num) 2 one_pos.le
  refine ⟨max 6 (max N₁ N₂),?_⟩
  intro N hN hN2 I hI E hE ht back z z' hz hz'
  let ρ := ratioRho I E back z z'
  let r := I.pr E back z z'
  let u := I.pu E back z z'
  let b := I.pb E back z z'
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN6 : (6:ℝ)≤N := by exact_mod_cast (show 6≤N by omega)
  have hq : 0≤charge N := by unfold charge; positivity
  have he : 0<E.ε N := Real.rpow_pos_of_pos hn _
  obtain ⟨hh,hh1,_,_,_⟩ := miss_step_scales I hN2 hI
  obtain ⟨hsm1,hsm2⟩ := hsm N (by omega) hN2 I hI
  obtain ⟨hr,hu,hmin,hW,hgap⟩ := ratio_time_gap_speed I E hE ht hN2 hh hh1 hsm1 hsm2 back z z'
  obtain ⟨her,_,_,t₀,ht₀,ht₀r⟩ := ratio_price_min I E hE ht hN2 back z z'
  have hrho (v : ℝ) (hv : v∈Icc I.a I.b) : ρ v≤r+2*I.h*u := by
    let X := fun v => (I.path E back v z).1-(I.path E back v z').1
    have hwin := miss_padded hE ht
    have hs := miss_from_mem ht back
    have hX (v : ℝ) (hv : v∈Icc I.a I.b) :
        HasDerivWithinAt X ((I.path E back v z).2-(I.path E back v z').2) (Icc I.a I.b) v :=
      (((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv _ (hwin hs) v (hwin hv) z)).sub
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv _ (hwin hs) v (hwin hv) z'))).hasDerivWithinAt
    have hx := (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hX hW ht₀ hv
    have hlag : ‖v-t₀‖≤I.h := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hv.1,ht₀.2,ht.length],by linarith [hv.2,ht₀.1,ht.length]⟩
    have hh' := hx.trans (mul_le_mul_of_nonneg_left hlag (by positivity : 0≤2*u))
    have hxt : ‖X t₀‖≤r := by rw [show r=_ from ht₀r]; exact le_max_right _ _
    unfold ρ ratioRho
    exact max_le (her.trans (le_add_of_nonneg_right (by positivity))) (by
      change ‖X v‖≤_
      linarith [norm_sub_norm_le (X v) (X t₀)])
  have hlog := hsmall N (by omega)
  simp only [one_mul] at hlog
  have hεN : (N:ℝ)^(-0.739:ℝ) ≤ E.ε N := by
    unfold Env.ε coreRadius
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.beta.2])
  have hLr : logScale N^2≤(N:ℝ)*r := by
    calc
      _ ≤ (N:ℝ)^(0.1:ℝ) := hlog
      _ ≤ (N:ℝ)^(0.261:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (N:ℝ)*(N:ℝ)^(-0.739:ℝ) := by nth_rw 2 [←Real.rpow_one (N:ℝ)]; rw [←Real.rpow_add hn]; norm_num
      _ ≤ (N:ℝ)*r := mul_le_mul_of_nonneg_left (hεN.trans her) hn.le
  have hU : I.h*u≤2*(N:ℝ)*r := by
    unfold u Step.pu
    rw [mul_max_of_nonneg _ _ hh.le]
    apply max_le
    · have hW' := (norm_sub_le z.2 z'.2).trans (add_le_add hz hz')
      calc
        _ ≤ ‖z.2-z'.2‖ := mul_le_of_le_one_left (norm_nonneg _) hh1
        _ ≤ 2*logScale N^2 := hW'.trans_eq (by ring)
        _ ≤ _ := by linarith
    · rw [mul_div_cancel₀ _ hh.ne']
      nlinarith [mul_nonneg hr.le (show 0≤2*(N:ℝ)-1 by linarith)]
  obtain ⟨J,hJ,hJ'⟩ := ratio_dyadic_count N hN2
  have hmax (v : ℝ) (hv : v∈Icc I.a I.b) : ρ v < (2:ℝ)^J*r := by
    calc
      _ ≤ r+2*I.h*u := hrho v hv
      _ ≤ (N:ℝ)^2*r := by
        have h' : 1+4*(N:ℝ)≤(N:ℝ)^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h' hr.le,hU]
      _ < _ := mul_lt_mul_of_pos_right hJ hr
  let ρc := fun v => ρ (max I.a (min v I.b))
  have hmem (v : ℝ) : max I.a (min v I.b)∈Icc I.a I.b := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hρcont : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm
  have hc : Continuous ρc := hρcont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hρeq (v : ℝ) (hv : v∈Icc I.a I.b) : ρc v=ρ v := by simp [ρc,min_eq_left hv.2,max_eq_right hv.1]
  have hmin' (v : ℝ) : r≤ρc v := hmin _ (hmem _)
  have hpos (v : ℝ) : 0<ρc v := hr.trans_le (hmin' v)
  have hgap' (t : ℝ) (ht₁ : t∈Icc I.a I.b) (v : ℝ) (hv : v∈Icc I.a I.b) :
      |t-v|≤2*(ρc t+ρc v)/u := by rw [hρeq t ht₁,hρeq v hv]; exact hgap t ht₁ v hv
  obtain ⟨hd2,hd1⟩ := ratio_real_dwell_bounds I.a I.b u 2 (charge N) r hu (by norm_num) hq hr J ρc hc hpos
    (fun _ _ => hmin' _) (fun v hv => by rw [hρeq v hv]; exact hmax v hv) hgap'
  constructor
  · change (∫ v in Icc I.a I.b,charge N/(ρ v)^2) ≤ 16*b
    have heq : (∫ v in Icc I.a I.b,charge N/(ρ v)^2) = ∫ v in Icc I.a I.b,charge N/(ρc v)^2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      change charge N/(ρ v)^2=charge N/(ρc v)^2
      rw [hρeq v hv]
    rw [heq]
    exact hd2.trans_eq (by change _=16*(charge N/(r*u)); ring)
  · intro t ht₁
    have hd := ratio_weighted_dwell_of_single I.a I.b t u 2 (charge N) r J ht₁ hu (by norm_num) hq hr (by positivity)
      ρc hc hpos (hmin' t) (hgap' t ht₁) hd2 hd1
    change (∫ v in Icc I.a I.b, |t-v| *(charge N/(ρ v)^2)) ≤ 112*logScale N*ρ t*b/u
    have heq : (∫ v in Icc I.a I.b, |t-v| *(charge N/(ρ v)^2)) = ∫ v in Icc I.a I.b, |t-v| *(charge N/(ρc v)^2) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      change |t-v| *(charge N/(ρ v)^2)=|t-v| *(charge N/(ρc v)^2)
      rw [hρeq v hv]
    rw [heq]
    rw [hρeq t ht₁] at hd
    refine hd.trans ?_
    have hρ : 0<ρ t := hr.trans_le (hmin t ht₁)
    have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
    have hfac : 0≤charge N*ρ t/(r*u^2) := by positivity
    calc
      _ = ((8+4*(J:ℝ))*4)*(charge N*ρ t/(r*u^2)) := by ring
      _ ≤ (112*logScale N)*(charge N*ρ t/(r*u^2)) := mul_le_mul_of_nonneg_right (by linarith) hfac
      _ = _ := by change _=112*logScale N*ρ t*(charge N/(r*u))/u; field_simp [hr.ne',hu.ne']
end ChaosF.Proofs
