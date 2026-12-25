module

public import ChaosF.Section4.Proofs.SttE
public import ChaosF.Section4.Proofs.SttA
public import ChaosF.Section4.Proofs.PairEnvelopeIntegral
public import ChaosF.Section4.Proofs.TubeSelection
public import RepulsiveChaos.Restart.Pure.Canon

/-! # `signed_to_triple`, P2b: the integrated Taylor remainder of one near pair (`stt_PairRem`) -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter ChaosF.S4

/-- Core powers are dominated by the square-root envelope at the smaller scale `r`. -/
theorem stt_core_le {ε r a σ G : ℝ} (hε : 0 < ε) (hr : 0 < r) (ha : 0 < a) (har : a < 2 * r)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) (hG : r⁻¹ ^ 2 * Real.sqrt (r / a) ≤ G) :
    ε⁻¹ ^ 2 * (ε / a) ^ σ ≤ 2 * ε⁻¹ ^ 2 * r ^ 2 * (ε / r) ^ σ * G := by
  have hra : 0 ≤ r / a := (div_pos hr ha).le
  have h1 : (ε / a) ^ σ = (ε / (2 * r)) ^ σ * (2 * r / a) ^ σ := by
    rw [← Real.mul_rpow (div_nonneg hε.le (by positivity)) (div_nonneg (by positivity) ha.le)]
    congr 1
    field_simp
  have h2 : (ε / (2 * r)) ^ σ ≤ (ε / r) ^ σ :=
    Real.rpow_le_rpow (div_nonneg hε.le (by positivity)) (div_le_div_of_nonneg_left hε.le hr (by linarith)) hσ
  have h3 : (2 * r / a) ^ σ ≤ 2 * Real.sqrt (r / a) := by
    have h4 : 1 ≤ 2 * r / a := by rw [le_div_iff₀ ha]; linarith
    refine (Real.rpow_le_rpow_of_exponent_le h4 hσ1).trans ?_
    rw [← Real.sqrt_eq_rpow, show 2 * r / a = 2 * (r / a) by ring, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
  have h5 : Real.sqrt (r / a) ≤ r ^ 2 * G := by
    have h := mul_le_mul_of_nonneg_left hG (sq_nonneg r)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul] at h
  rw [h1]
  have h6 := mul_le_mul h2 (h3.trans (mul_le_mul_of_nonneg_left h5 (by norm_num)))
    (Real.rpow_nonneg (div_nonneg (by positivity) ha.le) _) (Real.rpow_nonneg (div_nonneg hε.le hr.le) _)
  exact (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)).trans_eq (by ring)

/-- **P2b**. -/
theorem stt_pairRem (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml : ℕ) : stt_PairRem χ T pad Cf cf Cl ml := by
  obtain ⟨C, hC, n₁, hTay⟩ := stt_taylor χ hχ pad Cf cf
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨n₂, hScales⟩ := pair_inner_scales Cf hCf
  obtain ⟨n₃, hl₁⟩ := RepulsiveChaos.polylog_le_rpow (700 * eta) |Cl| (by norm_num [eta]) ml (abs_nonneg _)
  obtain ⟨n₄, hn₄⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0:ℝ) < 10350 * eta by norm_num [eta])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2)
  refine ⟨104 * C, by positivity, 0, n₁ + n₂ + n₃ + n₄ + 2, ?_⟩
  intro E hE hET N hN h2 I hI ht Z hZ back S₀ hPrices i hi j hj hij hnear Δ hΔ hΔ1 hDisp hRel
  have ht' : I.InTime E.T := by rw [hET]; exact ht
  obtain ⟨hh, hh1, hsm1, hsm2, hε0, hR, hfastscale⟩ := hScales N (by omega) h2 E.β hE.beta
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hIh : I.h = scH N := hI.1
  let z := Z (I.from' back)
  let X := fun s => (I.path E back s (z i)).1 - (I.path E back s (z j)).1
  let V := fun s => (I.path E back s (z i)).2 - (I.path E back s (z j)).2
  let Y := fun t => (Z t i).1 - (Z t j).1
  let ρ := fun t => max (E.ε N) ‖X t‖
  set r := I.pr E back (z i) (z j) with hrd
  set u := I.pu E back (z i) (z j) with hud
  set q := charge N with hqd
  set ε := E.ε N with hεd
  have hε : 0 < ε := hε0
  have hq : 0 < q := by rw [hqd]; unfold charge; positivity
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  obtain ⟨hr, hεr, hu, hρ, hMin, ⟨t₀, ht₀, heq, hGap⟩, hXd, hVc, hClose⟩ :=
    pair_reference_geometry I E hE ht' h2 (by rw [hIh]; exact hh) (by rw [hIh]; exact hh1)
      (by rw [hIh]; exact hsm1) (by rw [hIh]; exact hsm2) back (z i) (z j)
  rw [← hrd] at hr hεr hMin heq
  rw [← hud] at hu hGap hClose
  have hFast : r ≤ 2 * ε → u = ‖(z i).2 - (z j).2‖ := by
    intro hnr
    have hprice := hPrices.max₁ i hi j hj hij hnear
    change (q / (r * u)) ^ 2 / u ≤ I.h / likelihoodScale N at hprice
    exact pair_fast_core hr (by rw [hIh]; exact hh) hε hp hq hnr rfl hprice (by rw [hIh]; exact hfastscale)
  -- the scales of the gain
  set ρ₀ := powScale (-10350) N with hρ0d
  have hρ0 : 0 < ρ₀ := by rw [hρ0d]; unfold powScale; exact Real.rpow_pos_of_pos hn _
  have hρ1 : ρ₀ ≤ 1 := by
    rw [hρ0d]; unfold powScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  set rs := stt_r E N with hrsd
  have hrs : rs = ε * ρ₀ := rfl
  have hrs0 : 0 < rs := by rw [hrs]; positivity
  set Λ := Cl * logScale N ^ ml with hΛd
  set δ₀ := Λ * powScale (-20700) N with hδ0d
  have hL : 1 ≤ logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h2; exact hL
  have hΛle : Λ ≤ powScale 700 N := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg (by linarith) _)).trans ?_
    have h := hl₁ N (by omega)
    exact h
  have hua : I.a ∈ Icc I.a I.b := ⟨le_rfl, ht.order⟩
  have hδ00 : 0 ≤ δ₀ := by
    have h := (norm_nonneg _).trans (hRel I.a hua)
    have hm : 0 < max ε ‖X I.a‖ := lt_of_lt_of_le hε (le_max_left _ _)
    exact nonneg_of_mul_nonneg_left (show 0 ≤ δ₀ * max ε ‖X I.a‖ from h) hm
  set δ := min Δ δ₀ with hδd
  have hδ : 0 ≤ δ := le_min hΔ hδ00
  have hpw (a b : ℤ) : powScale a N * powScale b N = powScale (a + b) N := by
    unfold powScale
    rw [← Real.rpow_add hn]; congr 1; push_cast; ring
  have hpm (a b : ℤ) (h : a ≤ b) : powScale a N ≤ powScale b N := by
    unfold powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by norm_num [eta]))
  have hpos (a : ℤ) : 0 ≤ powScale a N := by unfold powScale; positivity
  have hδ0b : δ₀ ≤ powScale (-20000) N := by
    refine (mul_le_mul_of_nonneg_right hΛle (hpos _)).trans ?_
    rw [hpw]
    exact hpm _ _ (by norm_num)
  have hδs : δ ≤ powScale (-20000) N := (min_le_right _ _).trans hδ0b
  have hDc (t : ℝ) (htm : t ∈ Icc I.a I.b) : ‖Y t - X t‖ ≤ δ * max ε ‖X t‖ := by
    have hm : 0 ≤ max ε ‖X t‖ := le_trans hε.le (le_max_left _ _)
    rw [hδd, min_mul_of_nonneg _ _ hm]
    exact le_min (hDisp t htm) (hRel t htm)
  have hXc : ContinuousOn X (Icc I.a I.b) := fun t ht => (hXd t ht).continuousAt.continuousWithinAt
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ.2 t).continuousAt
  have hYc : Continuous Y := ((continuous_apply i).comp hZc).fst.sub (((continuous_apply j).comp hZc).fst)
  -- the integrals
  have hFar := pair_far_integral ht.order ht₀ r u hr hu ρ hρ hMin hGap
  obtain ⟨G, hG, hGn, hGi, hGa⟩ := pair_envelope_integral ht.order ε r u hε hr hu X V ((z i).2 - (z j).2) hXd hVc hClose hMin hFast
  have hcoreG : ∃ G' : ℝ → ℝ, IntervalIntegrable G' volume I.a I.b ∧
      (∫ t in I.a..I.b, G' t) ≤ 48 * ρ₀ ^ (1 - sigmaStar) / (r * u) ∧
      ∀ᵐ t ∂volume.restrict (Ioc I.a I.b), X t ≠ 0 →
        (if ‖X t‖ < 2 * rs then ε⁻¹ ^ 2 * (ε / ‖X t‖) ^ sigmaStar else 0) ≤ G' t := by
    by_cases hv : ∃ t ∈ Icc I.a I.b, ‖X t‖ < 2 * rs
    swap
    · refine ⟨fun _ => 0, intervalIntegrable_const, ?_, ?_⟩
      · rw [intervalIntegral.integral_zero]
        exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hρ0.le _)) (mul_nonneg hr.le hu.le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htm _
        rw [if_neg (fun h => hv ⟨t, Ioc_subset_Icc_self htm, h⟩)]
    obtain ⟨t₁, ht₁, hlt⟩ := hv
    have h2rs : 2 * rs ≤ ε := by
      have h : ρ₀ ≤ 1 / 2 := by
        have h4 : (2:ℝ) ≤ (N:ℝ) ^ (10350 * eta) := hn₄ N (by omega)
        have h2' : ρ₀ * (N:ℝ) ^ (10350 * eta) = 1 := by
          rw [hρ0d]; unfold powScale; rw [← Real.rpow_add hn]
          norm_num
        have h3 := mul_le_mul_of_nonneg_left h4 hρ0.le
        linarith
      rw [hrs]
      have := mul_le_mul_of_nonneg_left h hε.le
      linarith
    have hrε : r = ε := by
      have h1 := hMin t₁ ht₁
      have h3 : max ε ‖X t₁‖ = ε := max_eq_left (by linarith)
      change r ≤ max ε ‖X t₁‖ at h1
      rw [h3] at h1
      exact le_antisymm h1 hεr
    have hu' : u = ‖(z i).2 - (z j).2‖ := hFast (by linarith)
    obtain ⟨G', hG', _, hGi', hGa'⟩ := pair_envelope_integral ht.order rs rs u hrs0 hrs0 hu X V ((z i).2 - (z j).2) hXd hVc hClose
      (fun t _ => le_max_left _ _) (fun _ => hu')
    set K := 2 * ε⁻¹ ^ 2 * rs ^ 2 * (ε / rs) ^ sigmaStar with hKd
    have hK0 : 0 ≤ K := mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hε.le hrs0.le) _)
    refine ⟨fun t => K * |G' t|, hG'.abs.const_mul K, ?_, ?_⟩
    · rw [intervalIntegral.integral_const_mul]
      have habs : (∫ t in I.a..I.b, |G' t|) = ∫ t in I.a..I.b, G' t := by
        refine intervalIntegral.integral_congr fun t htm => abs_of_nonneg ?_
        rw [uIcc_of_le ht.order] at htm
        exact ‹∀ t ∈ Icc I.a I.b, 0 ≤ G' t› t htm
      rw [habs]
      refine (mul_le_mul_of_nonneg_left hGi' hK0).trans_eq ?_
      have e : (ε / rs) ^ sigmaStar = ρ₀ ^ (-sigmaStar) := by
        rw [hrs, div_mul_cancel_left₀ hε.ne', Real.inv_rpow hρ0.le, Real.rpow_neg hρ0.le]
      have e1 : ρ₀ ^ (1 - sigmaStar) = ρ₀ * ρ₀ ^ (-sigmaStar) := by
        rw [sub_eq_add_neg, Real.rpow_add hρ0, Real.rpow_one]
      rw [hKd, e, e1, hrε, hrs]
      field_simp
      ring
    · filter_upwards [hGa'] with t htG h0
      split_ifs with h
      · have hb := htG.2 h.le
        refine (stt_core_le hε hrs0 (norm_pos_iff.mpr h0) h stt_sigma.1.le stt_sigma.2.le hb).trans ?_
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hK0
      · exact mul_nonneg hK0 (abs_nonneg _)
  obtain ⟨G', hG', hGi', hGa'⟩ := hcoreG
  have hρI : IntervalIntegrable (fun t => (ρ t ^ 2)⁻¹) volume I.a I.b :=
    (ContinuousOn.inv₀ (hρ.pow 2) (fun t ht => pow_ne_zero _ (hr.trans_le (hMin t ht)).ne')).intervalIntegrable_of_Icc ht.order
  let f := fun t => q * ‖stt_rem E χ N (Y t) (X t)‖
  have hf : IntervalIntegrable f volume I.a I.b := by
    refine (continuousOn_const.mul (ContinuousOn.norm ?_)).intervalIntegrable_of_Icc ht.order
    have hK := stt_nearK_cont hE hχ hε
    have hD := (stt_sharp_cont hE hχ hε hrs0).comp_continuousOn hXc
    exact ((hK.comp hYc).continuousOn.sub (hK.comp_continuousOn hXc)).sub (hD.clm_apply (hYc.continuousOn.sub hXc))
  set k := δ * ε / rs with hkd
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg hδ hε.le) hrs0.le
  set D := q * (C * δ) with hDd
  have hD0 : 0 ≤ D := mul_nonneg hq.le (mul_nonneg hC.le hδ)
  have hb : ∀ᵐ t ∂volume.restrict (Ioc I.a I.b), f t ≤ D * (k * ((ρ t ^ 2)⁻¹ + G t) + G' t) := by
    filter_upwards [hGa, hGa', ae_restrict_mem measurableSet_Ioc] with t htG htG' htm
    have htm' := Ioc_subset_Icc_self htm
    have h := hTay E hE N (by omega) (Y t) (X t) htG.1 δ hδ hδs (hDc t htm')
    have he : stt_env ε (X t) ≤ (ρ t ^ 2)⁻¹ + G t := by
      unfold stt_env
      split_ifs with h
      · exact (htG.2 h).trans (le_add_of_nonneg_left (inv_nonneg.mpr (sq_nonneg _)))
      · have hrho : ρ t = ‖X t‖ := max_eq_right (by linarith [lt_of_not_ge h])
        rw [hrho]
        exact le_add_of_nonneg_right (hGn t htm')
    have h' := add_le_add (mul_le_mul_of_nonneg_left he hk0) (htG' htG.1)
    have := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h' (mul_nonneg hC.le hδ))) hq.le
    exact this.trans_eq (by rw [hDd]; ring)
  have hInt : (∫ t in I.a..I.b, f t) ≤ ∫ t in I.a..I.b, D * (k * ((ρ t ^ 2)⁻¹ + G t) + G' t) := by
    rw [intervalIntegral.integral_of_le ht.order, intervalIntegral.integral_of_le ht.order]
    exact setIntegral_mono_ae_restrict hf.1 ((((hρI.add hG).const_mul k).add hG').const_mul D).1 hb
  change (∫ t in I.a..I.b, f t) ≤ 104 * C * logScale N ^ 0 * (q / (r * u) * Δ) * powScale (-9600) N
  rw [pow_zero, mul_one]
  have hsum : (∫ t in I.a..I.b, D * (k * ((ρ t ^ 2)⁻¹ + G t) + G' t)) ≤
      D * (k * (32 / (r * u) + 24 / (r * u)) + 48 * ρ₀ ^ (1 - sigmaStar) / (r * u)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hρI.add hG).const_mul k) hG',
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hρI hG]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hFar hGi) hk0) hGi') hD0
  have hkb : k ≤ powScale (-9600) N := by
    have h1 : k = δ / ρ₀ := by rw [hkd, hrs]; field_simp
    rw [h1, div_le_iff₀ hρ0, hρ0d, hpw]
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right hΛle (hpos _)).trans ?_)
    rw [hpw]
    exact hpm _ _ (by norm_num)
  have hgb : ρ₀ ^ (1 - sigmaStar) ≤ powScale (-9600) N := by
    rw [hρ0d]; unfold powScale
    rw [← Real.rpow_mul hn.le]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    norm_num [sigmaStar, eta]
  refine hInt.trans (hsum.trans ?_)
  have hru : 0 < r * u := mul_pos hr hu
  have h1 : k * (32 / (r * u) + 24 / (r * u)) + 48 * ρ₀ ^ (1 - sigmaStar) / (r * u) ≤ 104 * powScale (-9600) N / (r * u) := by
    have e : k * (32 / (r * u) + 24 / (r * u)) + 48 * ρ₀ ^ (1 - sigmaStar) / (r * u) =
        (56 * k + 48 * ρ₀ ^ (1 - sigmaStar)) / (r * u) := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hru.le
  refine (mul_le_mul_of_nonneg_left h1 hD0).trans ?_
  have h2' : D ≤ q * (C * Δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le) hq.le
  refine (mul_le_mul_of_nonneg_right h2' (div_nonneg (mul_nonneg (by norm_num) (hpos _)) hru.le)).trans_eq ?_
  ring

end ChaosF.Proofs
