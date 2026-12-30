module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtTilt
public import ChaosF.Section7.Proofs.ArrExtCube
public import ChaosF.Section7.Proofs.ArrRepeatDefs
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import ChaosF.Section3.Proofs.SparseCells

/-! # Capped coarse rows under the ordinary and tilted laws -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

private lemma arr_ext_log_ratio {N : ℕ} (hN : 2 ≤ N) :
    Real.logb 2 ((N : ℝ) / scRf N) + 2 ≤ 6 * logScale N := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hinv : (N : ℝ)⁻¹ ≤ scRf N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hratio : (N : ℝ) / scRf N ≤ (N : ℝ)^2 := by
    refine (div_le_div_of_nonneg_left hn₀.le (inv_pos.mpr hn₀) hinv).trans_eq ?_
    rw [div_inv_eq_mul, pow_two]
  have hlog : Real.log ((N : ℝ) / scRf N) ≤ 2 * logScale N := by
    refine (Real.log_le_log (div_pos hn₀ hR) hratio).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn₀ (show (N : ℝ) ≤ 2*N by linarith)) (by norm_num)
  have hL := st_logScale_one hN
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb]
  have hh := (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    (hlog.trans (show 2*logScale N ≤ 4*logScale N*Real.log 2 by
      linarith [mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 4*logScale N by linarith)]))
  linarith

private lemma arr_ext_row_aux {F : Pred} {N : ℕ} (L : Restart N) (b : Bool)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (μ : Measure Phase) [IsFiniteMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (hμ : μ univ ≤ ENNReal.ofReal ((N : ℝ)^3))
    (hm : ∀ t ∈ Icc F.α F.θ, ∀ x : Pos, ∀ r : ℝ, 0 < r →
      μ {w | ‖x-(F.E.φ t (L.I.from' b) w).1‖ ≤ r} ≤ ENNReal.ofReal (M*logScale N*r^3))
    (x : Phase) :
    (∫⁻ y, ENNReal.ofReal (arr_rep_tw F L b x y) ∂μ) ≤
      ENNReal.ofReal ((48*M+1)*logScale N^2*charge N*scTau N^2) := by
  let s := L.I.from' b
  let I := Icc F.α F.θ
  let ν := (volume : Measure ℝ).restrict I
  let R := scRf N
  let A := 48*M+1
  let q := charge N*scTau N
  have hq : 0 ≤ q := by unfold q charge scTau powScale; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hL := st_logScale_one h.two
  have hL₀ : 0 ≤ logScale N := zero_le_one.trans hL
  have hL₂ := one_le_pow₀ (n := 2) hL
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR : 0 < R := Real.rpow_pos_of_pos hn₀ _
  have hRA : R ≤ (N : ℝ) := (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])).trans hn₁
  haveI : IsFiniteMeasure ν := ⟨by unfold ν I; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  obtain ⟨k, _, _, hke, hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  let g (p : Phase × ℝ) := ((R+‖(F.E.φ (k p.2) s x).1-(F.E.φ (k p.2) s p.1).1‖)^3)⁻¹
  have hg : Measurable g :=
    ((measurable_const.add ((hc.measurable.comp (measurable_const.prodMk measurable_snd)).fst.sub
      hc.measurable.fst).norm).pow_const _).inv
  have hg₀ (p : Phase × ℝ) : 0 ≤ g p := by unfold g; positivity
  have hgB (p : Phase × ℝ) : g p ≤ (R^3)⁻¹ := by
    unfold g
    apply inv_anti₀ (pow_pos hR _)
    exact pow_le_pow_left₀ hR.le (le_add_of_nonneg_right (norm_nonneg _)) _
  have hsub : I ⊆ F.hor N := Icc_subset_Icc le_rfl (by linarith [h.ok.length])
  have hB : ∀ᵐ t ∂ν, ∫⁻ y, ENNReal.ofReal (g (y,t)) ∂μ ≤ ENNReal.ofReal (A*logScale N^2) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    let d (y : Phase) := ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖
    have hct : Continuous (F.E.φ t s) := by
      have h' := hc.comp (continuous_id.prodMk (continuous_const (y := t)))
      simpa only [Function.comp_def, id_eq, hke t (hsub ht)] using h'
    have hdm : Measurable d := (measurable_const.sub hct.measurable.fst).norm
    have he : (fun y => ENNReal.ofReal (g (y,t))) = fun y => ENNReal.ofReal (((R+d y)^3)⁻¹) := by
      funext y
      simp only [g, d, hke t (hsub ht)]
    rw [he]
    have hc' := arr_ext_cube μ d hdm (fun y => norm_nonneg _) R (M*logScale N) (N : ℝ)
      hR hRA (mul_nonneg hM hL₀) hμ (fun r hr _ => hm t ht _ r (hR.trans_le hr))
    refine hc'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh := mul_le_mul_of_nonneg_left (arr_ext_log_ratio h.two)
      (show 0 ≤ 8*(M*logScale N) by positivity)
    unfold A R at *
    nlinarith only [hh,hL₂]
  have hton := coarse_row_tonelli μ ν g hg hg₀ _ hgB _ hB
  have he (y : Phase) : arr_rep_tw F L b x y = min 1 (q * ∫ t, g (y,t) ∂ν) := by
    unfold arr_rep_tw q ν I
    congr 2
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [g, R, s, Prod.fst_sub, hke t (hsub ht)]
  have hmass : ν univ ≤ ENNReal.ofReal (scTau N) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal h.ok.length
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal q * ENNReal.ofReal (∫ t, g (y,t) ∂ν) ∂μ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (arr_rep_tw F L b x y) ≤
        ENNReal.ofReal q * ENNReal.ofReal (∫ t, g (y,t) ∂ν)
      rw [he, ← ENNReal.ofReal_mul hq]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal q * (∫⁻ y, ENNReal.ofReal (∫ t, g (y,t) ∂ν) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (A*logScale N^2) * ENNReal.ofReal (scTau N)) := by
      gcongr
      exact hton.trans (by gcongr)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hA (sq_nonneg _)), ← ENNReal.ofReal_mul hq]
      congr 1
      unfold q A
      ring

private lemma arr_ext_tilt_total {N : ℕ} (hn : 2 ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] (v : Pos) :
    (μ.withDensity (fun w => ENNReal.ofReal ((scTau N^3+‖v-w.2‖)⁻¹))) univ ≤
      ENNReal.ofReal ((N : ℝ)^3) := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hh : (N : ℝ)⁻¹ ≤ scTau N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _w, ENNReal.ofReal ((N : ℝ)^3) ∂μ := by
      apply lintegral_mono
      intro w
      apply ENNReal.ofReal_le_ofReal
      refine (inv_anti₀ (pow_pos (inv_pos.mpr hn₀) 3) ?_).trans_eq ?_
      · exact (pow_le_pow_left₀ (inv_nonneg.mpr hn₀.le) hh 3).trans
          (le_add_of_nonneg_right (norm_nonneg _))
      · rw [inv_pow, inv_inv]
    _ = _ := by simp

theorem arr_ext_row (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) → ∀ (x : Phase) (v : Pos),
        let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
        let H := ENNReal.ofReal (C*logScale N^2*charge N*scTau N^2)
        (∫⁻ y, ENNReal.ofReal (arr_rep_tw F L b x y) ∂μ) ≤ H ∧
        (∫⁻ y, ENNReal.ofReal (arr_rep_tw F L b x y)
          ∂(μ.withDensity (fun w => ENNReal.ofReal ((scTau N^3+‖v-w.2‖)⁻¹)))) ≤ H := by
  obtain ⟨K, hK, n, htilt⟩ := arr_ext_tilt P Bs T pad Cf cf
  obtain ⟨n', hpad⟩ := arr_probe_window P Bs T pad Cf cf
  let B := max K (coarseMassK Cf cf)
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  refine ⟨48*B+1, by positivity, n+n', ?_⟩
  intro F N L b hN h _ x v
  let s := L.I.from' b
  let μ := RepulsiveChaos.markLaw F.E.f s
  let ν := μ.withDensity (fun w => ENNReal.ofReal ((scTau N^3+‖v-w.2‖)⁻¹))
  have hwin (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,ht.1], by linarith [h.ok.stop,ht.2]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s (hwin s h.mem)).1
  have hν : ν univ ≤ ENNReal.ofReal ((N : ℝ)^3) := arr_ext_tilt_total h.two μ v
  letI : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  have hμ₀ : μ univ ≤ ENNReal.ofReal ((N : ℝ)^3) := by
    rw [measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by exact_mod_cast (show 1 ≤ N from (by decide : 1 ≤ 2).trans h.two)))
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw F.E.f s := by simp [μ]
  have hp := (hpad F N s (by omega) h).1
  have hlog := st_logScale_one h.two
  refine ⟨arr_ext_row_aux L b P Bs T pad Cf cf h hp μ B hB.le hμ₀ ?_ x,
    arr_ext_row_aux L b P Bs T pad Cf cf h hp ν B hB.le hν ?_ x⟩
  · intro t ht y r hr
    have hh := coarse_one_mass h.env.data h.env.flow (hwin s h.mem) (hwin t ht) μ 1 zero_le_one hμ y r hr
    rw [one_mul] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right K _).trans (le_mul_of_one_le_right hB.le hlog)) (pow_nonneg hr.le _)))
  · intro t ht y r hr
    refine (htilt F N s (by omega) h t ht y v r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans hlog)) (pow_nonneg hr.le _)

end ChaosF.Proofs
