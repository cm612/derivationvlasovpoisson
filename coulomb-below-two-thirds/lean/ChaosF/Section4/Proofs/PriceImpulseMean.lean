module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PriceImpulseMajorant
public import ChaosF.Section4.Proofs.FreeFlight
public import ChaosF.Section4.Proofs.FarBSecond

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def priceImpulseMajor {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : ℝ :=
  64*I.h^2*(I.Bker E back (E.ε N) z z'+charge N/(max (E.ε N) ‖z.1-z'.1‖)^3)

noncomputable def priceImpulseCap {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : ℝ :=
  min (Omega (E.ε N) I.h N) (priceImpulseMajor I E back z z')

theorem price_core_range {N : ℕ} (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hN : 2≤N) :
    0<E.ε N ∧ E.ε N≤1 ∧ (N:ℝ)^(-1:ℝ)≤E.ε N := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  unfold Env.ε coreRadius
  exact ⟨Real.rpow_pos_of_pos hn _,Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [hE.beta.1]),
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.beta.2])⟩

theorem price_static_mean {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {s : ℝ} (hs : s∈paddedWindow T pad)
    (N : ℕ) (hN : 2≤N) (R : ℝ) (hR : 0<R) (hR1 : R≤1) (hRN : (N:ℝ)^(-1:ℝ)≤R)
    (x : Pos) :
    ∫⁻ z', ENNReal.ofReal (((max R ‖x-z'.1‖)^3)⁻¹) ∂RepulsiveChaos.markLaw f s ≤
      ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N) := by
  let μ := RepulsiveChaos.markLaw f s
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hs).1
  let d := fun z : Phase => ‖x-z.1‖
  have hdm : Measurable d := (measurable_const.sub measurable_fst).norm
  have hB := coarse_static_cube μ d hdm (fun _ => norm_nonneg _) R (coarseMassK Cf cf) hR hR1
    (coarseMassK_nonneg Cf cf hf.C_pos.le) (fun r hr _ => by
      simpa only [d,zero_smul,add_zero] using free_ball_mass hf hs x 0 r (hR.trans_le hr))
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlog : Real.logb 2 (1/R)≤2*logScale N := by
    have hlog2 : (1/2:ℝ)≤Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
      linarith
    have hdiv : 1/R≤(N:ℝ) := by
      rw [Real.rpow_neg_one] at hRN
      exact (div_le_iff₀ hR).mpr (by have h := mul_le_mul_of_nonneg_right hRN hn.le; rw [inv_mul_cancel₀ hn.ne'] at h; linarith)
    unfold Real.logb
    apply (div_le_iff₀ (by linarith : 0<Real.log 2)).mpr
    have h1 := Real.log_le_log (by positivity : 0<1/R) hdiv
    have h2 : Real.log (N:ℝ)≤logScale N := by
      unfold logScale RepulsiveChaos.logScale
      exact Real.log_le_log hn (by linarith)
    nlinarith
  have hC := coarseMassK_nonneg Cf cf hf.C_pos.le
  have hp (z' : Phase) : ((max R (d z'))^3)⁻¹≤8*((R+d z')^3)⁻¹ := by
    have hpos : 0 < max R (d z') := hR.trans_le (le_max_left _ _)
    have hd0 : 0≤d z' := norm_nonneg _
    have hpos' : 0<R+d z' := add_pos_of_pos_of_nonneg hR hd0
    have h := pow_le_pow_left₀ hpos'.le (show R+d z'≤2*max R (d z') by linarith [le_max_left R (d z'),le_max_right R (d z')]) 3
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hpos' 3)).2
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hpos 3)).2
    nlinarith
  change (∫⁻ z',ENNReal.ofReal (((max R (d z'))^3)⁻¹) ∂μ)≤_
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal (8*((R+d z')^3)⁻¹) ∂μ := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hp z')
    _ = ENNReal.ofReal 8 * ∫⁻ z', ENNReal.ofReal (((R+d z')^3)⁻¹) ∂μ := by
      simp_rw [ENNReal.ofReal_mul (show (0:ℝ)≤8 by norm_num)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (8*coarseMassK Cf cf*(Real.logb 2 (1/R)+2)+1) := by gcongr
    _ ≤ _ := by
      rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hlog hC,mul_le_mul_of_nonneg_left hL hC])

theorem price_impulse_cap_mean {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hI : I.Scales) (back : Bool) :
    let μ := RepulsiveChaos.markLaw E.f (I.from' back)
    let Ω := Omega (E.ε N) I.h N
    Measurable (Function.uncurry (priceImpulseCap I E back)) ∧
    (∀ z z',0≤priceImpulseCap I E back z z' ∧ priceImpulseCap I E back z z'≤Ω) ∧
    (∀ z z',priceImpulseCap I E back z z'=priceImpulseCap I E back z' z) ∧
    (∀ z, ∫⁻ z', ENNReal.ofReal (priceImpulseCap I E back z z') ∂μ ≤
      ENNReal.ofReal (128*(256*coarseMassK Cf cf+8)*logScale N*charge N*I.h^2)) := by
  obtain ⟨hh,_,_,_,_⟩ := miss_step_scales I hN hI
  obtain ⟨he,he1,heN⟩ := price_core_range E hE hN
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  let Ω := Omega (E.ε N) I.h N
  have hΩ : 0≤Ω := by unfold Ω Omega; exact add_nonneg zero_le_one (Real.rpow_nonneg (by unfold charge likelihoodScale; positivity) _)
  let K := (256*coarseMassK Cf cf+8)*logScale N*charge N
  have hq : 0≤charge N := by unfold charge; positivity
  obtain ⟨hm,hB,hsym⟩ := far_B_basic I E hE ht hh (E.ε N) he back
  have hstat (z z' : Phase) : 0≤charge N/(max (E.ε N) ‖z.1-z'.1‖)^3 := by positivity
  have hmstat : Measurable (fun p : Phase × Phase => charge N/(max (E.ε N) ‖p.1.1-p.2.1‖)^3) :=
    measurable_const.div ((measurable_const.max (measurable_fst.fst.sub measurable_snd.fst).norm).pow_const _)
  refine ⟨measurable_const.min (measurable_const.mul (hm.add hmstat)),?_,?_,?_⟩
  · intro z z'
    exact ⟨le_min hΩ (mul_nonneg (by positivity) (add_nonneg (hB _ _).1 (hstat _ _))),min_le_left _ _⟩
  · intro z z'
    unfold priceImpulseCap priceImpulseMajor
    rw [hsym z z',norm_sub_rev z.1 z'.1]
  · intro z
    have h1 := (far_B_mean I E hE ht hN hI (E.ε N) he he1 heN back z).2.2
    have h2 := price_static_mean hE.data (miss_padded hE ht (miss_from_mem ht back)) N hN (E.ε N) he he1 heN z.1
    have h2' : ∫⁻ z',ENNReal.ofReal (charge N/(max (E.ε N) ‖z.1-z'.1‖)^3) ∂μ≤ENNReal.ofReal K := by
      simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul hq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc
        _ ≤ ENNReal.ofReal (charge N)*ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N) := by gcongr
        _ = _ := by rw [←ENNReal.ofReal_mul hq]; congr 1; unfold K; ring
    have hmeas : Measurable (fun z' : Phase => ENNReal.ofReal (I.Bker E back (E.ε N) z z')) := (hm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    calc
      _ ≤ ∫⁻ z',ENNReal.ofReal (priceImpulseMajor I E back z z') ∂μ := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (64*I.h^2)*((∫⁻ z',ENNReal.ofReal (I.Bker E back (E.ε N) z z') ∂μ)+
        ∫⁻ z',ENNReal.ofReal (charge N/(max (E.ε N) ‖z.1-z'.1‖)^3) ∂μ) := by
          have heq (z' : Phase) : ENNReal.ofReal (priceImpulseMajor I E back z z') = ENNReal.ofReal (64*I.h^2)*(ENNReal.ofReal (I.Bker E back (E.ε N) z z')+ENNReal.ofReal (charge N/(max (E.ε N) ‖z.1-z'.1‖)^3)) := by
            unfold priceImpulseMajor
            rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (hB z z').1 (hstat z z')]
          simp_rw [heq]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hmeas]
      _ ≤ ENNReal.ofReal (64*I.h^2)*(ENNReal.ofReal K+ENNReal.ofReal K) := by gcongr
      _ = _ := by
        have hK : 0≤K := by
          unfold K
          have hc := coarseMassK_nonneg Cf cf hE.data.C_pos.le
          have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
          positivity
        rw [←ENNReal.ofReal_add hK hK,←ENNReal.ofReal_mul (by positivity : 0≤64*I.h^2)]
        congr 1
        unfold K
        ring
end ChaosF.Proofs
