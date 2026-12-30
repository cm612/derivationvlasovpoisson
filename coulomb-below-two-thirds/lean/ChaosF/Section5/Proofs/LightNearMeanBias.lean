module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightPairSplit
public import ChaosF.Section5.Proofs.LightNearBounds
public import ChaosF.Section5.Proofs.LightFastMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- The original near response has a polynomial cap without any
velocity restriction; the squared moment is controlled separately. -/
theorem light_near_poly_cap {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2≤N) (I : Step N) (ht : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hpad : I.h<pad) (hε : 0<E.ε N) (back : Bool) :
    ∀ z z',‖lightNearRaw χ E I back z z'‖≤2*(N:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hqe : charge N≤E.ε N := by
    unfold charge Env.ε coreRadius
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.beta.2])
  have hq : 0<charge N := by unfold charge; positivity
  let K := radialForce χ (E.K N) I.h
  have hK : Continuous K := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε)
  have hKb (x : Pos) : ‖K x‖≤2/(E.ε N)^2 := by
    have hm : 0<max (E.ε N) ‖x‖ := hε.trans_le (le_max_left _ _)
    have he := (coef_near_force_bound hχ hE.cut hε (by positivity : 0<4*I.h) x).1
    rw [show 4*I.h/4=I.h by ring] at he
    exact (he.trans (cap_core_bound hE.cut hε x)).trans
      ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<2) (pow_pos hm 2) (pow_pos hε 2)).2
        (pow_le_pow_left₀ hε.le (le_max_left _ _) 2))
  intro z z'
  have h := light_kernel_impulse_cap hE I ht hh hpad K hK (2/(E.ε N)^2) (by positivity) hKb back z z'
  change ‖lightNearRaw χ E I back z z'‖≤_
  refine h.trans ?_
  calc
    _ ≤ charge N*I.h*(2/(charge N)^2) := by
      apply mul_le_mul_of_nonneg_left
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hq.le hqe 2)
      · positivity
    _ ≤ charge N*1*(2/(charge N)^2) := by gcongr
    _ = _ := by unfold charge; field_simp [hn.ne']

set_option maxHeartbeats 600000 in
theorem light_near_bias_raw {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (h2 : 2≤N) (I : Step N) (ht' : I.InTime E.T)
    (hh' : 0<I.h) (hh1' : I.h≤1) (hpad' : I.h<pad) (hε : 0<E.ε N)
    (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) (z : Phase)
    (C₀ : ℝ) (hC₀ : 0<C₀)
    (hm : Measurable (Function.uncurry (coefAbsImpulse E N Cf I.h I.b)))
    (hmom : ∀ z,∫ w,(coefAbsImpulse E N Cf I.h I.b z w)^2 ∂(RepulsiveChaos.markLaw E.f I.b)≤C₀*logScale N^3*charge N^2*I.h) :
    let μ := RepulsiveChaos.markLaw E.f I.b
    let c := max 1 CM
    let S := {w : Phase|‖w.2‖≤logScale N^2}
    ‖(∫ w,M z (lightNearRaw χ E I back z w) ∂μ)-
      (∫ w,lightNearClipped χ E I back M z w ∂μ)‖≤
      (c^2*C₀*logScale N^3*charge N^2*I.h)/(2*tStar N)+μ.real Sᶜ*(c*(2*(N:ℝ))) := by
  intro μ c S
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  have hbW : I.b∈paddedWindow E.T pad := ⟨by linarith [ht'.start,ht'.order,hE.data.pad_pos],by linarith [ht'.stop,hE.data.pad_pos]⟩
  have hcW : I.b-I.h∈paddedWindow E.T pad := ⟨by linarith [hE.data.pad_pos,ht'.start,ht'.order],by linarith [ht'.stop,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hbW).1
  have ht0 := (coef_large_scales N h2).1
  let A := fun w=>M z (lightNearRaw χ E I back z w)
  let U := fun w=>lightClip (2*tStar N) (A w)
  have hS : MeasurableSet S := measurableSet_le continuous_snd.norm.measurable measurable_const
  have hAm : Measurable A := hM.meas.comp (measurable_const.prodMk
    ((light_near_raw_meas hχ hE I ht' hε back).comp (measurable_const.prodMk measurable_id)))
  have hA (w : Phase) : ‖A w‖≤c*(2*(N:ℝ)) :=
    (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) CM) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (light_near_poly_cap hχ hE h2 I ht' hh' hh1' hpad' hε back z w) hc.le))
  have hi : Integrable A μ := (integrable_const _).mono' hAm.aestronglyMeasurable (ae_of_all _ hA)
  obtain ⟨hUm,hU⟩ := light_clip_facts (2*tStar N) (by positivity)
  have hUi : Integrable U μ := (integrable_const _).mono' (hUm.comp hAm).aestronglyMeasurable (ae_of_all _ fun w=>(hU (A w)).1)
  have h2i : Integrable (fun w=>‖A w‖^2) μ := (integrable_const ((c*(2*(N:ℝ)))^2)).mono'
    (hAm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w=>by simpa using pow_le_pow_left₀ (norm_nonneg _) (hA w) 2)
  let V := fun w=>c*coefAbsImpulse E N Cf I.h I.b z w
  have hV (w : Phase) : ‖A w‖≤V w := by
    refine (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) CM) (norm_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_left ((light_near_raw_bound hχ hE I ht' hh' hε hpad' back z w).trans
      (coef_near_abs_le (d:=4*I.h) hχ hE hε hh' (by positivity) hbW hcW z w).2) hc.le
  have hV0 (w : Phase) : 0≤V w := (norm_nonneg _).trans (hV w)
  have hVb (w : Phase) := (coef_abs_bound hE hε hh' hbW hcW z w).2
  have hVm : Measurable V := by
    have hs := hm.comp (show Measurable (fun w : Phase=>(z,w)) from measurable_const.prodMk measurable_id)
    change Measurable (fun w : Phase=>coefAbsImpulse E N Cf I.h I.b z w) at hs
    exact hs.const_mul c
  have hV2i : Integrable (fun w=>V w^2) μ := (integrable_const ((c*(charge N*(2/(E.ε N)^2*I.h)+2*Cf*charge N*I.h))^2)).mono'
    (hVm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w=>by
      simpa using pow_le_pow_left₀ (hV0 w) (mul_le_mul_of_nonneg_left (hVb w) hc.le) 2)
  have hsecond : (∫ w,‖A w‖^2 ∂μ)≤c^2*C₀*logScale N^3*charge N^2*I.h := by
    calc
      _ ≤ ∫ w,V w^2 ∂μ := integral_mono h2i hV2i (fun w=>pow_le_pow_left₀ (norm_nonneg _) (hV w) 2)
      _ = c^2*(∫ w,(coefAbsImpulse E N Cf I.h I.b z w)^2 ∂μ) := by unfold V; simp_rw [mul_pow,integral_const_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hmom z) (sq_nonneg _)).trans_eq (by ring)
  have hfastInt := (light_fast_integral_cap μ Sᶜ hS.compl A (c*(2*(N:ℝ))) (by positivity) hA).1
  have hclip := light_clip_mean_bias μ S hS A U hi hUi (2*tStar N) (by positivity) h2i (fun w=>(hU (A w)).2.2)
  have heq (w : Phase) : S.indicator U w=lightNearClipped χ E I back M z w := by
    by_cases hw : w∈S
    · simp [S,U,A,lightNearClipped,show ‖w.2‖≤logScale N^2 from hw]
    · simp [S,U,A,lightNearClipped,show ¬‖w.2‖≤logScale N^2 from hw]
  have heq' : S.indicator U=lightNearClipped χ E I back M z := funext heq
  rw [heq'] at hclip
  exact hclip.trans (add_le_add (div_le_div_of_nonneg_right hsecond (by positivity)) hfastInt)

theorem light_near_bias_arithmetic (N : ℕ) (h2 : 2≤N) (c C₀ K : ℝ)
    (hc : 0<c) (hC₀ : 0<C₀) (hK : 0≤K) :
    (N:ℝ)*((c^2*C₀*logScale N^3*charge N^2*scH N)/(2*tStar N)+
      K*(N:ℝ)^(-10:ℝ)*(c*(2*(N:ℝ))))≤(1+c^2*C₀+2*c*K)*logScale N^3*tStar N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hq : 0<charge N := by unfold charge; positivity
  have ht0 := (coef_large_scales N h2).1
  have hts : (N:ℝ)⁻¹≤tStar N := by
    have hqeq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
    rw [hqeq]
    unfold tStar likelihoodScale scRho scTau powScale
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hsmall := (coef_large_scales N h2).2.1
  have hsmall' : charge N*scH N≤(tStar N)^2 := by
    exact (div_le_one (by positivity)).mp (hsmall.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])))
  have hNq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have hL := mid_logScale_one_le N h2
  have hL3 : 1≤logScale N^3 := one_le_pow₀ hL
  have h1 : (N:ℝ)*((c^2*C₀*logScale N^3*charge N^2*scH N)/(2*tStar N))≤c^2*C₀*logScale N^3*tStar N := by
    calc
      _ = c^2*C₀*logScale N^3*(charge N*scH N)/(2*tStar N) := by unfold charge; field_simp [hn.ne'] <;> ring
      _ ≤ c^2*C₀*logScale N^3*(tStar N)^2/(2*tStar N) := by gcongr
      _ ≤ _ := by field_simp [ht0.ne']; nlinarith [show 0≤c^2*C₀*logScale N^3*(tStar N)^2 by positivity]
  have h2' : (N:ℝ)*(K*(N:ℝ)^(-10:ℝ)*(c*(2*(N:ℝ))))≤2*c*K*tStar N := by
    calc
      _ = 2*c*K*(N:ℝ)^(-8:ℝ) := by rw [show (-10:ℝ)=(-8)+(-2) by norm_num,Real.rpow_add hn,Real.rpow_neg hn.le,show (N:ℝ)^(-2:ℝ)=((N:ℝ)^2)⁻¹ by rw [Real.rpow_neg hn.le,Real.rpow_two]]; field_simp [hn.ne'] <;> ring
      _ ≤ 2*c*K*(N:ℝ)^(-1:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [Real.rpow_neg hn.le,Real.rpow_one]; exact hts) (by positivity)
  rw [mul_add]
  nlinarith only [h1,h2',mul_nonneg (show 0≤2*c*K*tStar N by positivity) (sub_nonneg.mpr hL3),
    show 0≤logScale N^3*tStar N by positivity]

/-- Clipping and fast-source restriction together change the
conditional near mean by at most a logarithmic multiple of tStar/N. -/
theorem light_near_mean_bias (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (T pad Cf cf CM : ℝ) (hp : 0<pad) (hCf : 0<Cf) (hcf : 0<cf) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ I : Step N,I.Inner→I.InTime T→∀ back M,IsRecv CM M→∀ z,
      let μ := RepulsiveChaos.markLaw E.f I.b
      (N:ℝ)*‖(∫ w,M z (lightNearRaw χ E I back z w) ∂μ)-
        (∫ w,lightNearClipped χ E I back M z w ∂μ)‖≤C*logScale N^3*tStar N := by
  obtain ⟨C₀,hC₀,Nm,hNm⟩ := coef_abs_moment T pad Cf cf hp hCf
  obtain ⟨K,hK,Nf,hNf⟩ := light_fast_mass T pad Cf cf hCf hcf
  let c := max 1 CM
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  let C := 1+c^2*C₀+2*c*K
  refine ⟨C,by positivity,max Nm Nf,?_⟩
  intro E hE hET N hN h2 I hI ht back M hM z μ
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hq : 0<charge N := by unfold charge; positivity
  have ht0 := (coef_large_scales N h2).1
  obtain ⟨hh,_,_,_,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hh' : 0<I.h := hI.1.symm ▸ hh
  have hh1' : I.h≤1 := hI.1.symm ▸ hh1
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  obtain ⟨hpad,hm,_,hmom⟩ := hNm E hE hET N (by omega) h2 I.b hb
  have hpad' : I.h<pad := hI.1.symm ▸ hpad
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hbW : I.b∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hraw := light_near_bias_raw hχ hE h2 I ht' hh' hh1' hpad' hε back M hM z C₀ hC₀ (hI.1.symm ▸ hm) (hI.1.symm ▸ hmom)
  have hfast := hNf E.f (hET ▸ hE.data) N (by omega) h2 I.b hb
  have he : {z : Phase|‖z.2‖≤logScale N^2}ᶜ={z : Phase|logScale N^2<‖z.2‖} := by ext z; simp [not_le]
  dsimp only at hraw
  rw [he] at hraw
  refine (mul_le_mul_of_nonneg_left hraw hn.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfast (by positivity))) hn.le).trans ?_
  rw [hI.1]
  exact light_near_bias_arithmetic N h2 c C₀ K hc hC₀ hK

end ChaosF.Proofs
