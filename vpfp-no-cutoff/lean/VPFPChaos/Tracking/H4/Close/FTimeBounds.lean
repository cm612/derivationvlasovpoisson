module

public import VPFPChaos.Tracking.H4.Close.FTimeMain
public import VPFPChaos.Tracking.H4.Close.FLam

/-!
# H4 closing: time bounds for `U`, `g_1`, `g_2` (item 2)

For the velocity gradient `G` of the backward equation (identified with the A4 object through
`hG`), the maximal function `U`, and the weighted norms `g_1`, `g_2`, the bounds
`0 ≤ U s ≤ C a^{-2}/√(ν(t-s))`, `∫_0^t U ≤ C a^{-2}/√ν`, `∫_0^t g_1 ≤ C L`,
`ν ∫_0^t g_2 ≤ C/a` hold with a constant `C` fixed before `N`, `ν` and the other data.

Main declaration: `trkH4f_time_bounds`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Almost every point of `[0,t]` lies in `(0,t)`. -/
lemma trkH4f_ae_Icc_Ioo (t : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)), s ∈ Ioo (0 : ℝ) t := by
  have h1 : Ioo (0 : ℝ) t =ᵐ[volume] Icc 0 t := Ioo_ae_eq_Icc
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h1] with x hx
  intro hxI
  rw [hx]
  exact hxI

/-- The weight `trkH4_w` is nonnegative. -/
lemma trkH4f_w_nonneg (m lam : ℝ) (z : Phase) : 0 ≤ trkH4_w m lam z := by
  unfold trkH4_w
  positivity

/-- **Item 2: time bounds.** The constant `Cb` depends only on `T, C0, m, κ, φ, lam0`. -/
theorem trkH4f_time_bounds (hA4 : trkA4All) {T C0 m κ lam0 : ℝ} (hT : 0 < T) (hm : 3 < m)
    (hκ : 0 < κ) {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) (hl0 : 0 < lam0)
    (hlκ : lam0 ≤ κ / 2) (hl1 : lam0 ≤ 1 / 2) :
    ∃ Cb : ℝ, 0 < Cb ∧
      ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
      ∀ (ν t : ℝ), 0 < ν → ν ≤ 1 → t ∈ Icc (0 : ℝ) T →
      ∀ (E : ℝ → Pos → Pos), Measurable (fun p : ℝ × Pos => E p.1 p.2) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ C0) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E s x - E s y‖ ≤ C0 * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase), trkA4_Flow ν T E W Φ →
      ∀ (y0 : Pos) (jc0 : Fin 3) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
      trkH4_Backward ν t E u Gfun →
      (∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
        Gfun s z = trkA4_G φ (trkA4_a N) W Φ s t y0 jc0 z) →
      IntervalIntegrable (trkH4_U Gfun) volume 0 t ∧
      IntervalIntegrable (fun s => trkH4_gj m (trkH4_q N) 1 (lam T) Gfun s) volume 0 t ∧
      IntervalIntegrable (fun s => trkH4_gj m (trkH4_q N) 2 (lam T) Gfun s) volume 0 t ∧
      (∀ s ∈ Ico (0 : ℝ) t, 0 ≤ trkH4_U Gfun s ∧
        trkH4_U Gfun s ≤ Cb * ((trkH4_a N ^ 2)⁻¹ / Real.sqrt (ν * (t - s)))) ∧
      ∫ s in (0 : ℝ)..t, trkH4_U Gfun s ≤ Cb * ((trkH4_a N ^ 2)⁻¹ / Real.sqrt ν) ∧
      ∫ s in (0 : ℝ)..t, trkH4_gj m (trkH4_q N) 1 (lam T) Gfun s ≤ Cb * trkH4_L N ∧
      ν * ∫ s in (0 : ℝ)..t, trkH4_gj m (trkH4_q N) 2 (lam T) Gfun s ≤
        Cb * (trkH4_a N)⁻¹ := by
  obtain ⟨lamT, hlamT⟩ : ∃ lamT : ℝ, lamT = lam0 / (1 + 64 * lam0 * T) := ⟨_, rfl⟩
  have hden : (1 : ℝ) ≤ 1 + 64 * lam0 * T := by nlinarith
  have hlamT_pos : 0 < lamT := by rw [hlamT]; exact div_pos hl0 (by linarith)
  have hlamT_le : lamT ≤ lam0 := by rw [hlamT]; exact div_le_self hl0.le hden
  have hφA : trkA4_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  obtain ⟨C, hC, hCb⟩ := hA4 T C0 m κ hT hm hκ φ hφA lamT hlamT_pos
    (hlamT_le.trans hlκ) (hlamT_le.trans hl1)
  refine ⟨C * (2 * Real.sqrt T + T ^ 2 + 1), mul_pos hC (by positivity), ?_⟩
  intro lam hlam h0 ν t hν0 hν1 ht E hEm hEb hEl W hW N hN Φ hFlow y0 jc0 u Gfun hB hG
  have hLam : lam T = lamT := by rw [hlamT]; exact trkH4f_lam_value hT.le hlam h0
  rw [hLam]
  have hAa : trkH4_a N = trkA4_a N := rfl
  have hLa : trkH4_L N = trkA4_L N := rfl
  rw [hAa, hLa]
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq2 : 2 ≤ trkH4_q N := trkH4f_two_le_q hN
  have hL0 : 0 ≤ trkA4_L N := by
    unfold trkA4_L
    exact Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have ha0 : 0 ≤ trkA4_a N := by
    unfold trkA4_a
    exact Real.rpow_nonneg (div_nonneg (sq_nonneg _) (by linarith)) _
  have hbd := hCb ν hν0 hν1 E hEm hEb hEl W hW N hN Φ hFlow y0 jc0 t ht0 htT
  dsimp only at hbd
  obtain ⟨hpt, hnu⟩ := hbd
  -- pointwise bound on the gradient
  have hX0 : ∀ s : ℝ, 0 ≤ (trkA4_a N ^ 2)⁻¹ / Real.sqrt (ν * (t - s)) := fun s =>
    div_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.sqrt_nonneg _)
  have hGpt : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      ‖Gfun s z‖ ≤ C * ((trkA4_a N ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
    intro s hs z
    rw [hG s hs z]
    exact ((hpt s hs.1 hs.2).1 z).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hU_le : ∀ s ∈ Icc (0 : ℝ) t,
      trkH4_U Gfun s ≤ C * ((trkA4_a N ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
    intro s hs
    unfold trkH4_U
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    exact hGpt s hs z
  have hU_nn : ∀ s, 0 ≤ trkH4_U Gfun s := fun s => by
    unfold trkH4_U
    apply Real.sSup_nonneg
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  -- uniform bound of G, and integrability of U
  obtain ⟨Mg, hMg⟩ := hB.grad_bounded
  have hUM : ∀ s ∈ Icc (0 : ℝ) t, trkH4_U Gfun s ≤ Mg := by
    intro s hs
    unfold trkH4_U
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    exact hMg s hs z
  obtain ⟨Ut, hUm, hUeq⟩ := trkH4f_U_measurable hB hMg
  have hUint : IntervalIntegrable (trkH4_U Gfun) volume 0 t :=
    trkH4f_intervalIntegrable_of_ae (M := |Mg|) ht0 hUm
      (fun s hs => abs_le.2 ⟨by linarith [hU_nn s, abs_nonneg Mg],
        (hUM s (Ioo_subset_Icc_self hs)).trans (le_abs_self Mg)⟩) hUeq
  -- the weighted norms g_j
  have hgj_nn : ∀ (j : ℕ) (s : ℝ), 0 ≤ trkH4_gj m (trkH4_q N) j lamT Gfun s := fun j s => by
    unfold trkH4_gj
    exact Real.rpow_nonneg (integral_nonneg fun z =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (trkH4f_w_nonneg m lamT z)) _
  have hgj_bd : ∀ j : ℕ, ∃ Bj : ℝ, ∀ s ∈ Ioo (0 : ℝ) t,
      |trkH4_gj m (trkH4_q N) j lamT Gfun s| ≤ Bj := by
    intro j
    refine ⟨(|Mg| ^ ((j : ℝ) * (((trkH4_q N : ℕ) : ℝ) / (((trkH4_q N : ℕ) : ℝ) - 1))) *
      ∫ z : Phase, trkH4_w m lamT z) ^
        (1 / (((trkH4_q N : ℕ) : ℝ) / (((trkH4_q N : ℕ) : ℝ) - 1)) : ℝ), fun s hs => ?_⟩
    rw [abs_of_nonneg (hgj_nn j s)]
    exact trkH4f_gj_bdd hm hlamT_pos hq2 (G := Gfun s) (abs_nonneg Mg)
      (fun z => (hMg s (Ioo_subset_Icc_self hs) z).trans (le_abs_self Mg))
  have hgj_int : ∀ j : ℕ,
      IntervalIntegrable (fun s => trkH4_gj m (trkH4_q N) j lamT Gfun s) volume 0 t := by
    intro j
    obtain ⟨gt, hgt, heq⟩ := trkH4f_gj_measurable hB m lamT (trkH4_q N) j
      (trkH4f_exp_nonneg hq2)
    obtain ⟨Bj, hBj⟩ := hgj_bd j
    exact trkH4f_intervalIntegrable_of_ae ht0 hgt (fun s hs => hBj s hs) heq
  -- identification of the A4 weighted norms with g_j
  have hGc : ∀ s ∈ Ioo (0 : ℝ) t, Continuous (Gfun s) := by
    intro s hs
    have hc0 := trkH4f_G_contOn hB
    have hcz : Continuous (fun z : Phase => (s, z)) := continuous_const.prodMk continuous_id
    exact hc0.comp_continuous hcz (fun z => ⟨hs, mem_univ z⟩)
  have hconv : ∀ (jr : ℝ) (j : ℕ), jr = (j : ℝ) → ∀ s ∈ Ioo (0 : ℝ) t,
      trkA4_g φ (trkA4_a N) W Φ m lamT (trkA4_q' N) jr s t y0 jc0 =
        ENNReal.ofReal (trkH4_gj m (trkH4_q N) j lamT Gfun s) := by
    intro jr j hjr s hs
    subst hjr
    have hsI := Ioo_subset_Icc_self hs
    have hGeq : ∀ z, Gfun s z = trkA4_G φ (trkA4_a N) W Φ s t y0 jc0 z := hG s hsI
    unfold trkA4_g trkH4_gj
    simp only [← hGeq]
    exact trkH4f_A4g_eq (j : ℝ) rfl hm hlamT_pos hq2 (hGc s hs) (abs_nonneg Mg)
      (fun z => (hMg s hsI z).trans (le_abs_self Mg))
  -- pointwise bounds
  have hCCb : C ≤ C * (2 * Real.sqrt T + T ^ 2 + 1) :=
    le_mul_of_one_le_right hC.le (by linarith [Real.sqrt_nonneg T, sq_nonneg T])
  have hUpt : ∀ s ∈ Ico (0 : ℝ) t, 0 ≤ trkH4_U Gfun s ∧
      trkH4_U Gfun s ≤ C * (2 * Real.sqrt T + T ^ 2 + 1) *
        ((trkA4_a N ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := fun s hs =>
    ⟨hU_nn s, (hU_le s (Ico_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_right hCCb (hX0 s))⟩
  -- the integral bound for U
  have hinvint : IntervalIntegrable
      (fun s : ℝ => C * (trkA4_a N ^ 2)⁻¹ * (Real.sqrt (ν * (t - s)))⁻¹) volume 0 t :=
    (trkH4f_inv_sqrt_intervalIntegrable hν0 ht0).const_mul _
  have hIU : ∫ s in (0 : ℝ)..t, trkH4_U Gfun s ≤
      C * (2 * Real.sqrt T + T ^ 2 + 1) * ((trkA4_a N ^ 2)⁻¹ / Real.sqrt ν) := by
    have h1 : ∫ s in (0 : ℝ)..t, trkH4_U Gfun s ≤
        ∫ s in (0 : ℝ)..t, C * (trkA4_a N ^ 2)⁻¹ * (Real.sqrt (ν * (t - s)))⁻¹ :=
      intervalIntegral.integral_mono_on ht0 hUint hinvint (fun s hs => by
        calc trkH4_U Gfun s ≤ C * ((trkA4_a N ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) :=
              hU_le s hs
          _ = C * (trkA4_a N ^ 2)⁻¹ * (Real.sqrt (ν * (t - s)))⁻¹ := by ring)
    rw [intervalIntegral.integral_const_mul, trkH4f_inv_sqrt_integral hν0 ht0] at h1
    have h2 : 2 * Real.sqrt t ≤ 2 * Real.sqrt T + T ^ 2 + 1 := by
      linarith [Real.sqrt_le_sqrt htT, sq_nonneg T]
    have hY : 0 ≤ (trkA4_a N ^ 2)⁻¹ / Real.sqrt ν :=
      div_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.sqrt_nonneg _)
    calc ∫ s in (0 : ℝ)..t, trkH4_U Gfun s
        ≤ C * (trkA4_a N ^ 2)⁻¹ * (2 * Real.sqrt t / Real.sqrt ν) := h1
      _ = C * (2 * Real.sqrt t) * ((trkA4_a N ^ 2)⁻¹ / Real.sqrt ν) := by ring
      _ ≤ C * (2 * Real.sqrt T + T ^ 2 + 1) * ((trkA4_a N ^ 2)⁻¹ / Real.sqrt ν) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) hY
  -- the integral bound for g_1
  have hg1pt : ∀ s ∈ Ioo (0 : ℝ) t,
      trkH4_gj m (trkH4_q N) 1 lamT Gfun s ≤ C * ((t - s) * trkA4_L N) := by
    intro s hs
    have h1 := (hpt s (Ioo_subset_Icc_self hs).1 (Ioo_subset_Icc_self hs).2).2
    rw [hconv 1 1 (by norm_num) s hs] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le
      (mul_nonneg (by linarith [hs.2]) hL0))).1 h1
  have hcont1 : Continuous (fun s : ℝ => C * ((t - s) * trkA4_L N)) := by fun_prop
  have hcont2 : Continuous (fun _ : ℝ => C * (T * trkA4_L N)) := continuous_const
  have hii1 : IntervalIntegrable (fun s : ℝ => C * ((t - s) * trkA4_L N)) volume 0 t :=
    hcont1.intervalIntegrable 0 t
  have hii2 : IntervalIntegrable (fun _ : ℝ => C * (T * trkA4_L N)) volume 0 t :=
    hcont2.intervalIntegrable 0 t
  have hIg1 : ∫ s in (0 : ℝ)..t, trkH4_gj m (trkH4_q N) 1 lamT Gfun s ≤
      ∫ s in (0 : ℝ)..t, C * ((t - s) * trkA4_L N) := by
    apply intervalIntegral.integral_mono_ae_restrict ht0 (hgj_int 1) hii1
    filter_upwards [trkH4f_ae_Icc_Ioo t] with s hs
    exact hg1pt s hs
  have hIg1' : ∫ s in (0 : ℝ)..t, C * ((t - s) * trkA4_L N) ≤
      t * (C * (T * trkA4_L N)) := by
    have h := intervalIntegral.integral_mono_on ht0 hii1 hii2
      (fun s hs => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [hs.1]) hL0) hC.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h
  have hfinal1 : t * (C * (T * trkA4_L N)) ≤
      C * (2 * Real.sqrt T + T ^ 2 + 1) * trkA4_L N := by
    have e1 : t * (C * (T * trkA4_L N)) ≤ T * (C * (T * trkA4_L N)) :=
      mul_le_mul_of_nonneg_right htT (mul_nonneg hC.le (mul_nonneg hT.le hL0))
    have e2 : T * (C * (T * trkA4_L N)) = C * T ^ 2 * trkA4_L N := by ring
    have hT2 : T ^ 2 ≤ 2 * Real.sqrt T + T ^ 2 + 1 := by linarith [Real.sqrt_nonneg T]
    have e3 : C * T ^ 2 * trkA4_L N ≤ C * (2 * Real.sqrt T + T ^ 2 + 1) * trkA4_L N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2 hC.le) hL0
    linarith
  have hIg1full : ∫ s in (0 : ℝ)..t, trkH4_gj m (trkH4_q N) 1 lamT Gfun s ≤
      C * (2 * Real.sqrt T + T ^ 2 + 1) * trkA4_L N := by
    linarith
  -- the ν-weighted bound for g_2
  have hint2 : IntegrableOn (fun s => trkH4_gj m (trkH4_q N) 2 lamT Gfun s) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).1 (hgj_int 2)
  have hnn2 : 0 ≤ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => trkH4_gj m (trkH4_q N) 2 lamT Gfun s) :=
    Filter.Eventually.of_forall (fun s => hgj_nn 2 s)
  have hlin : ∫⁻ s in Ioc 0 t, trkA4_g φ (trkA4_a N) W Φ m lamT (trkA4_q' N) 2 s t y0 jc0 =
      ENNReal.ofReal (∫ s in Ioc 0 t, trkH4_gj m (trkH4_q N) 2 lamT Gfun s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint2 hnn2]
    apply lintegral_congr_ae
    filter_upwards [trkH4f_ae_Ioc_Ioo t] with s hs
    exact hconv 2 2 (by norm_num) s hs
  have hnu' := hnu
  rw [hlin, ← ENNReal.ofReal_mul hν0.le] at hnu'
  have ha_inv_nn : 0 ≤ C * (trkA4_a N)⁻¹ := mul_nonneg hC.le (inv_nonneg.2 ha0)
  have hI2 := (ENNReal.ofReal_le_ofReal_iff ha_inv_nn).1 hnu'
  have hCa : C * (trkA4_a N)⁻¹ ≤ C * (2 * Real.sqrt T + T ^ 2 + 1) * (trkA4_a N)⁻¹ :=
    mul_le_mul_of_nonneg_right hCCb (inv_nonneg.2 ha0)
  have hg2full : ν * ∫ s in (0 : ℝ)..t, trkH4_gj m (trkH4_q N) 2 lamT Gfun s ≤
      C * (2 * Real.sqrt T + T ^ 2 + 1) * (trkA4_a N)⁻¹ := by
    rw [intervalIntegral.integral_of_le ht0]
    linarith
  exact ⟨hUint, hgj_int 1, hgj_int 2, hUpt, hIU, hIg1full, hg2full⟩

end VPFPChaos.Tracking.H4.Close
