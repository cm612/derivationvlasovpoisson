module

public import VPFPChaos.Tracking.H3.Close.FiniteDensity
public import VPFPChaos.Tracking.H3.Close.H3Closing

/-!
# H3 finite-moment residual

Discharges `trkH3Close_FiniteInput` without extra hypotheses, using the stopped
density bound and the pointwise bounds on the energy and spatial weight on the
compact separated support.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos VPFPChaos.Tracking VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support

/-- **Discharge of the H3 finite-moment residual.** -/
theorem trkH3Fin_finiteInput : trkH3Close_FiniteInput := by
  intro T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt b hb
  refine ⟨2 * b + 2, by linarith, ?_⟩
  intro N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
    lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf s hs l hl α hα
  classical
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
  have hlam_s_pos : 0 < lam s := hlam.1 s hsT
  have hq2 : 2 ≤ q := trkP3_q_ge_two hN hqeq
  have hqne : q ≠ 0 := by omega
  obtain ⟨D, hDne, _hle, _hfin, hdens_le, hdens_zero⟩ :=
    trkH3Fin_density_bound (M0 := M0) (L0 := 2 * b + 2) hT hm hκ hφ (by linarith) hN hrange
      hD hnlo hZ ht hB mfun hs hl hα
  let h_l := trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s
  have hdens_le_real : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z ≤ D.toReal := by
    filter_upwards [hdens_le] with z hz
    unfold trkH3_hdens
    exact ENNReal.toReal_mono hDne hz
  have hdens_zero_real : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      z ∉ trkH3Fin_support N m l →
        trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z = 0 := by
    filter_upwards [hdens_zero] with z hz hnot
    unfold trkH3_hdens
    rw [hz hnot]
    simp
  let B : Set Phase := trkH3Fin_box N m
  let BL : Set (Fin l → Phase) := Set.univ.pi fun _ : Fin l => B
  have hBvol_lt : (volume : Measure Phase) B < ⊤ := by
    dsimp [B, trkH3Fin_box]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hBL_vol_lt : (volume : Measure (Fin l → Phase)) BL < ⊤ := by
    have hvolBL : (volume : Measure (Fin l → Phase)) BL = (volume B) ^ l := by
      dsimp [BL]
      change (Measure.pi fun _ : Fin l => (volume : Measure Phase))
          (Set.univ.pi fun _ => B) = _
      rw [Measure.pi_pi]
      simp
    rw [hvolBL]
    exact ENNReal.pow_lt_top hBvol_lt
  have hS_subset : trkH3Fin_support N m l ⊆ BL := fun z hz i _ => hz.1 i
  have hSvol_lt : (volume : Measure (Fin l → Phase))
      (trkH3Fin_support N m l) < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_subset) hBL_vol_lt
  let Dreal : ℝ := D.toReal
  have hDreal_nn : 0 ≤ Dreal := ENNReal.toReal_nonneg
  let Hbd : ℝ := (l : ℝ) * (N : ℝ) ^ 2 + 2 * (l : ℝ) ^ 2 * (N : ℝ) ^ 3
  let Ebd : ℝ := Real.exp (lam s * Hbd)
  let Wbd : ℝ := ((1 + ((N : ℝ) ^ (trkH3_J m)) ^ 2) ^
    (m * ((q : ℝ) - 1) / 2)) ^ l
  have hEbd_nn : 0 ≤ Ebd := (Real.exp_pos _).le
  have hWbd_nn : 0 ≤ Wbd := by
    dsimp [Wbd]
    exact pow_nonneg (Real.rpow_nonneg (by positivity) _) l
  let Cfin : ℝ := (Ebd * Dreal) ^ q * Wbd
  have hCfin_nn : 0 ≤ Cfin := by
    dsimp [Cfin]
    exact mul_nonneg (pow_nonneg (mul_nonneg hEbd_nn hDreal_nn) q) hWbd_nn
  have hdom : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N l z) *
          trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z) ^ q *
          trkH3_Wcal m q l z) ≤
        (trkH3Fin_support N m l).indicator (fun _ => ENNReal.ofReal Cfin) z := by
    filter_upwards [hdens_le_real, hdens_zero_real] with z hz_le hz_zero
    by_cases hzS : z ∈ trkH3Fin_support N m l
    · rw [Set.indicator_of_mem hzS]
      have hHk := trkH3Fin_Hk_le_on_support (φ := φ) hφ hm hN hzS
      have hW := trkH3Fin_Wcal_le_on_support (m := m) (N := N) (l := l) (q := q)
        hm hN hq2 hzS
      have hhd_nn : 0 ≤ trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
          fIn W Z t s z :=
        trkSupport_trkH3_hdens_nonneg φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z
      have hW_nn : 0 ≤ trkH3_Wcal m q l z := trkH3_m6_Wcal_nonneg m q l z
      have hexp_le : Real.exp (lam s * trkH3_Hk φ N l z) ≤ Ebd := by
        dsimp [Ebd]
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_left hHk hlam_s_pos.le
      have hmul1 : Real.exp (lam s * trkH3_Hk φ N l z) *
            trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z ≤
          Ebd * Dreal :=
        mul_le_mul hexp_le hz_le hhd_nn hEbd_nn
      have hmul1_nn : 0 ≤ Real.exp (lam s * trkH3_Hk φ N l z) *
          trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z :=
        mul_nonneg (Real.exp_pos _).le hhd_nn
      have hpow_le := pow_le_pow_left₀ hmul1_nn hmul1 q
      have hprod_le :
          (Real.exp (lam s * trkH3_Hk φ N l z) *
              trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z) ^ q *
            trkH3_Wcal m q l z ≤ Cfin := by
        dsimp [Cfin]
        calc (Real.exp (lam s * trkH3_Hk φ N l z) *
              trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z) ^ q *
              trkH3_Wcal m q l z
            ≤ (Ebd * Dreal) ^ q * trkH3_Wcal m q l z :=
              mul_le_mul_of_nonneg_right hpow_le hW_nn
          _ ≤ (Ebd * Dreal) ^ q * Wbd :=
              mul_le_mul_of_nonneg_left hW (pow_nonneg (mul_nonneg hEbd_nn hDreal_nn) q)
      exact ENNReal.ofReal_le_ofReal hprod_le
    · rw [Set.indicator_of_notMem hzS]
      have hzero : trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
          fIn W Z t s z = 0 := hz_zero hzS
      have hleft : ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N l z) *
          trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z) ^ q *
          trkH3_Wcal m q l z) = 0 := by
        simp [hzero, hqne]
      rw [hleft]
  have hInt_le : (∫⁻ w : Fin l → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N l w) *
        trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q l w) ∂(volume : Measure (Fin l → Phase))) ≤
      ∫⁻ z : Fin l → Phase,
        (trkH3Fin_support N m l).indicator (fun _ => ENNReal.ofReal Cfin) z
          ∂(volume : Measure (Fin l → Phase)) :=
    lintegral_mono_ae hdom
  have hRHS : (∫⁻ z : Fin l → Phase,
      (trkH3Fin_support N m l).indicator (fun _ => ENNReal.ofReal Cfin) z
        ∂(volume : Measure (Fin l → Phase))) =
      ENNReal.ofReal Cfin * volume (trkH3Fin_support N m l) := by
    rw [lintegral_indicator (trkH3Fin_support_measurable N m l)
      (fun _ => ENNReal.ofReal Cfin), setLIntegral_const]
  have hRHS_lt : ENNReal.ofReal Cfin * volume (trkH3Fin_support N m l) < ⊤ :=
    ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hSvol_lt
  have hInt_lt : (∫⁻ w : Fin l → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N l w) *
        trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q l w) ∂(volume : Measure (Fin l → Phase))) < ⊤ := by
    refine lt_of_le_of_lt hInt_le ?_
    rwa [hRHS]
  exact ne_top_of_lt hInt_lt

/-- Plug the discharged finite-moment residual into `trkH3Close_all_of_residuals`,
given the other three residuals. -/
theorem trkH3Fin_all_of_other_residuals
    (hMom : trkH3Close_MomentInput) (hFlux : trkH3Close_FluxRepInput)
    (hExt : trkH3Close_ExtNormInput) :
    VPFPChaos.Tracking.Interface.trkH3All :=
  trkH3Close_all_of_residuals ⟨hMom, trkH3Fin_finiteInput, hFlux, hExt⟩

end VPFPChaos.Tracking.H3Close
