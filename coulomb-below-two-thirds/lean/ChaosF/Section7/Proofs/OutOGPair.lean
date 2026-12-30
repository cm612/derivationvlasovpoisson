module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutODrow
public import ChaosF.Section7.Proofs.OutORepeatShift

/-! # The exterior pair impulse as an occupation majorant -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

noncomputable def out_o_G {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (x z : Phase) :=
  charge N * ∫ u in L.I.a..L.I.b,
    ((rr L + ‖(F.E.φ u (L.I.from' b) x - F.E.φ u (L.I.from' b) z).1‖)^2)⁻¹

theorem out_o_G_majorant {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf : ℝ}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (hab : L.I.a ≤ L.I.b)
    (hh : 0 ≤ L.I.h) (hstart : F.α ≤ L.I.a) (hend : L.I.b ≤ F.θ)
    {G J : Finset ℝ} (hg : arr_RepGrid N G J) (_houter : L.Outer) (hrR : scRf N ≤ rr L)
    (x z : Phase) (hbox : ∀ t ∈ Icc F.α F.θ,
      ‖(F.E.φ t (L.I.from' b) x - F.E.φ t (L.I.from' b) z).1‖ ≤ (N:ℝ)^6) :
    ENNReal.ofReal (out_o_G F L b x z) ≤ ∑ r ∈ G, ENNReal.ofReal (32*charge N/r^2) *
      signedOcc F.E.φ (L.I.from' b) (L.I.a-L.I.h) L.I.b x (4*r) z := by
  let s := L.I.from' b
  let I := Icc L.I.a L.I.b
  let ν := volume.restrict I
  let R := scRf N
  let q := charge N
  let d (t : ℝ) := ‖(F.E.φ t s x-F.E.φ t s z).1‖
  let f (t : ℝ) := q*((rr L+d t)^2)⁻¹
  let w (r : ℝ) := ENNReal.ofReal (32*q/r^2)
  let g (r t : ℝ) := if d t ≤ 4*r then (1:ℝ≥0∞) else 0
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.pop; omega)
  have hNp := zero_lt_one.trans_le hN
  have hR : 0 < R := Real.rpow_pos_of_pos hNp _
  have hrr : 0 < rr L := hR.trans_le hrR
  have hq : 0 ≤ q := inv_nonneg.mpr hNp.le
  have hR₁ : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num [eta])
  have hR₀ : ((N:ℝ)^10)⁻¹ ≤ R := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])
  have hsub : I ⊆ Icc F.α F.θ := Icc_subset_Icc hstart hend
  have hwin (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad :=
    dns_stop_padded h.env.data.toDensData (h.in_time ht)
  have hφ (v : Phase) : ContinuousOn (fun t => F.E.φ t s v) I := fun t ht =>
    (h.env.flow.deriv _ (hwin s h.time) t (hwin t (hsub ht)) v).continuousAt.continuousWithinAt
  have hd : ContinuousOn d I := ((hφ x).sub (hφ z)).fst.norm
  have hf : ContinuousOn f I := continuousOn_const.mul
    (((continuousOn_const.add hd).pow 2).inv₀ fun t _ =>
      (pow_pos (add_pos_of_pos_of_nonneg hrr (norm_nonneg _)) _).ne')
  have hf₀ (u : ℝ) : 0 ≤ f u := by dsimp [f]; positivity
  have hg' (r : ℝ) : AEMeasurable (g r) ν := by
    change AEMeasurable ({t | d t ≤ 4*r}.indicator (fun _ => (1:ℝ≥0∞))) ν
    exact aemeasurable_const.indicator₀
      (nullMeasurableSet_le (hd.aemeasurable measurableSet_Icc) aemeasurable_const)
  have hpt (t : ℝ) (ht : t ∈ I) : ENNReal.ofReal (f t) ≤ ∑ r ∈ G, w r*g r t := by
    let a := max R (d t)
    have ha : a ∈ Icc (((N:ℝ)^10)⁻¹) ((N:ℝ)^6) := ⟨hR₀.trans (le_max_left _ _),
      max_le (hR₁.trans (one_le_pow₀ hN)) (hbox t (hsub ht))⟩
    obtain ⟨r,hr,har,hra⟩ := hg.cover a ha
    have hr₀ := hg.past r hr
    have hdist : d t ≤ 4*r := (le_max_right _ _).trans (har.trans (by linarith))
    have hrad : r ≤ 2*(rr L+d t) := hra.trans (mul_le_mul_of_nonneg_left
      (max_le ((by exact hrR : R ≤ rr L).trans (le_add_of_nonneg_right (norm_nonneg _)))
        (le_add_of_nonneg_left hrr.le)) (by norm_num))
    have hc : f t ≤ 32*q/r^2 := by
      rw [show f t = q/(rr L+d t)^2 by rfl]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hrad 2) hq
      have hn := mul_nonneg hq (sq_nonneg (rr L+d t))
      nlinarith only [hm,hn]
    exact ((ENNReal.ofReal_le_ofReal hc).trans_eq
      (by simp only [w,g,ite_eq_left hdist,mul_one])).trans
      (Finset.single_le_sum (f := fun r => w r*g r t) (fun _ _ => bot_le) hr)
  calc
    _ = ∫⁻ t, ENNReal.ofReal (f t) ∂ν := by
      unfold out_o_G
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
      exact ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_compact isCompact_Icc) (ae_of_all _ hf₀)
    _ ≤ ∫⁻ t, ∑ r ∈ G, w r*g r t ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      exact hpt t ht
    _ ≤ _ := by
      have hm (r : ℝ) : AEMeasurable (fun t => w r*g r t) ν :=
        aemeasurable_const.mul (hg' r)
      rw [lintegral_finsetSum' G (fun r _ => hm r)]
      apply Finset.sum_le_sum
      intro r _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_of_nonneg_left _ bot_le
      unfold signedOcc
      calc
        _ ≤ ∫⁻ t in Icc (L.I.a-L.I.h) L.I.b, g r t :=
          lintegral_mono_set (Icc_subset_Icc (sub_le_self _ hh) le_rfl)
        _ = _ := by
          apply lintegral_congr
          intro t
          dsimp only [g,d,s,Prod.fst_sub]
          have hn := norm_sub_rev (F.E.φ t (L.I.from' b) x).1 (F.E.φ t (L.I.from' b) z).1
          by_cases h₁ : ‖(F.E.φ t (L.I.from' b) x).1-(F.E.φ t (L.I.from' b) z).1‖ ≤ 4*r
          · have h₂ : ‖(F.E.φ t (L.I.from' b) z).1-(F.E.φ t (L.I.from' b) x).1‖ ≤ 4*r :=
              hn ▸ h₁
            rw [if_pos h₁, if_pos h₂]
          · have h₂ : ¬‖(F.E.φ t (L.I.from' b) z).1-(F.E.φ t (L.I.from' b) x).1‖ ≤ 4*r :=
              hn ▸ h₁
            rw [if_neg h₁, if_neg h₂]

theorem out_o_G_bounds {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T) (hr : 0 < rr L) :
    Measurable (Function.uncurry (out_o_G F L b)) ∧
      ∀ x z, 0 ≤ out_o_G F L b x z ∧ out_o_G F L b x z ≤ charge N * L.I.h / (rr L)^2 := by
  let I := L.I
  let s := I.from' b
  let r := rr L
  have hpad := miss_padded hE ht
  have hs := hpad (miss_from_mem ht b)
  let c (u : ℝ) := max I.a (min u I.b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (u : ℝ) : c u ∈ Icc I.a I.b := ⟨le_max_left _ _, max_le ht.order (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc I.a I.b) : c u = u := by
    simp [c, min_eq_left hu.2, max_eq_right hu.1]
  have hflow := visit_flow_continuous_on_clock hE.flow hs c hc (fun u => hpad (hcm u))
  let g (p : (Phase × Phase) × ℝ) :=
    ((r + ‖(F.E.φ (c p.2) s p.1.1 - F.E.φ (c p.2) s p.1.2).1‖)^2)⁻¹
  have hg : Measurable g := by
    have h₁ : Continuous (fun p : (Phase × Phase) × ℝ => F.E.φ (c p.2) s p.1.1) :=
      hflow.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h₂ : Continuous (fun p : (Phase × Phase) × ℝ => F.E.φ (c p.2) s p.1.2) :=
      hflow.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact ((measurable_const.add (h₁.sub h₂).fst.norm.measurable).pow_const 2).inv
  let ν := (volume : Measure ℝ).restrict (Ioc I.a I.b)
  have : IsFiniteMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hν : ν univ = ENNReal.ofReal (I.b-I.a) := by
    rw [show ν = volume.restrict (Ioc I.a I.b) from rfl, Measure.restrict_apply_univ, Real.volume_Ioc]
  have he (x z : Phase) : out_o_G F L b x z = charge N * ∫ t, g ((x,z),t) ∂ν := by
    unfold out_o_G
    rw [intervalIntegral.integral_of_le ht.order]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [g, r, s, I, hce t ⟨ht.1.le,ht.2⟩])
  have hq : 0 ≤ charge N := by unfold charge; positivity
  refine ⟨?_, ?_⟩
  · change Measurable (fun p : Phase × Phase => out_o_G F L b p.1 p.2)
    simp_rw [he]
    exact measurable_const.mul (hg.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  · intro x z
    rw [he]
    have hg₀ (t : ℝ) : 0 ≤ g ((x,z),t) := by dsimp [g]; positivity
    refine ⟨mul_nonneg hq (integral_nonneg hg₀), ?_⟩
    have hgb (t : ℝ) : g ((x,z),t) ≤ (r^2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right (norm_nonneg _)) 2)
    have hB := integral_mono_of_nonneg (μ := ν) (Filter.Eventually.of_forall hg₀)
      (integrable_const ((r^2)⁻¹)) (Filter.Eventually.of_forall hgb)
    rw [integral_const, Measure.real, hν, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.order), smul_eq_mul] at hB
    exact (mul_le_mul_of_nonneg_left hB hq).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.length (by positivity : 0 ≤ (r^2)⁻¹)) hq).trans_eq
        (by change _ = charge N*I.h/r^2; ring))

end ChaosF.Proofs
