module

public import VPFPChaos.Endgame.OccMaj
public import VPFPChaos.Stops.FirstDual

/-! # Time spent by a pair at short distances: the dual bound, for both signs

`pair_dual_integralE` is `pair_dual_integral` of `Stops/FirstDual.lean` with the kernel `ε c / |x|`; the proofs are the same. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Stops CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Endgame

variable {I : Interaction}

/-- The integrand of the relative variables on the right side, for both signs. -/
noncomputable def relKerH (ε lam a : ℝ) (h : Phase → ℝ≥0∞) (q : Phase) : ℝ≥0∞ := h q ^ (256 / 255 : ℝ) * relKerE ε lam a q

theorem measurable_relKerH (ε lam a : ℝ) {h : Phase → ℝ≥0∞} (hh : Measurable h) : Measurable (relKerH ε lam a h) :=
  (hh.pow_const _).mul (measurable_relKerE ε lam a)

theorem repulsive_pole_near (I : Interaction) (he : I.ε = 1) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧
      ∀ x : Pos, 0 < perDist I x → perDist I x ≤ r → I.c / perDist I x - B ≤ I.g x := by
  by_cases hw : I.geom = .whole
  · refine ⟨1,0,by norm_num,le_rfl,fun x hx _ => ?_⟩
    have h : perDist I x = ‖x‖ := by simp [perDist,hw,Geometry.periods]
    rw [h] at hx ⊢
    rw [I.g_whole hw x (norm_pos_iff.mp hx),he,one_mul,sub_zero]
  · have ht : I.geom = .torus := by cases h : I.geom <;> simp_all
    obtain ⟨r,hr,f,hfd,hf⟩ := I.g_singular ht
    have hs : closedBall (0 : Pos) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Pos) (r/2)).exists_bound_of_continuousOn
      (hfd.continuousOn.mono hs)
    refine ⟨r/2,|M|,by linarith,abs_nonneg _,fun x hx hxr => ?_⟩
    obtain ⟨y,hy,hd⟩ := (isClosed_periods I.geom).exists_infDist_eq_dist (periods_nonempty I) x
    have hdn : perDist I x = ‖x-y‖ := by rw [perDist,hd,dist_eq_norm]
    rw [hdn] at hx hxr ⊢
    have hy' : y ∈ Geometry.lattice := by simpa [ht,Geometry.periods] using hy
    have hg := I.g_periodic ht (x-y) y hy'
    rw [sub_add_cancel] at hg
    rw [hg,hf (x-y) (hs (mem_closedBall_zero_iff.mpr hxr)) (norm_pos_iff.mp hx),he,one_mul]
    have hM' := hM (x-y) (mem_closedBall_zero_iff.mpr hxr)
    rw [Real.norm_eq_abs] at hM'
    linarith [neg_abs_le (f (x-y)),le_abs_self M]

/-- The potential is above its pole for both signs. -/
theorem g_pole_lower (I : Interaction) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
    I.ε * I.c / Metric.infDist x I.geom.periods - Cg ≤ I.g x := by
  rcases I.ε_eq with h | h
  · obtain ⟨r, B, hr, hB, h1⟩ := repulsive_pole_near I h
    obtain ⟨C, hC, h2⟩ := g_lower_rep I h
    have hc := I.c_pos
    refine ⟨max B (C + I.c / r), le_max_of_le_left hB, fun x hx => ?_⟩
    rw [h, one_mul]
    rcases le_total (Metric.infDist x I.geom.periods) r with h3 | h3
    · have := h1 x hx h3
      unfold perDist at this
      linarith [le_max_left B (C + I.c / r)]
    · have h4 : I.c / Metric.infDist x I.geom.periods ≤ I.c / r := div_le_div_of_nonneg_left hc.le hr h3
      linarith [h2 x hx, le_max_right B (C + I.c / r)]
  · obtain ⟨C, hC, h1⟩ := g_lower_attr I h
    refine ⟨C, hC, fun x hx => ?_⟩
    have := h1 x hx
    rw [h, show (-1 : ℝ) * I.c / Metric.infDist x I.geom.periods = -(I.c / Metric.infDist x I.geom.periods) by ring]
    exact this

/-- (3) Upper bound of the weight. `omegaFac_rpow_eq`, `Hk` for `k = 2` (`Fin.sum_univ_two`), `g_lower_attr`. -/
theorem wk_inv_leE {Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ x : Pos, 0 < Metric.infDist x I.geom.periods → I.ε * I.c / Metric.infDist x I.geom.periods - Cg ≤ I.g x)
    {N : ℕ} (hN : 1 ≤ N) {l0 κ t : ℝ} (hl0 : 0 < l0) (hlam : lam l0 κ t ∈ Set.Icc (l0 / 2) l0) (w : Fin 2 → Phase)
    (hr : 0 < rd I.geom (w 0).1 (w 1).1) :
    ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (pairWeight I.geom (w 0).1 (w 1).1 *
        (ENNReal.ofReal (Real.exp ((-I.ε * lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 - lam l0 κ t * ‖(relOf w).2‖ ^ 2 / 2) / 255)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hl_lo, hl_hi⟩ := hlam
  have hlam0 : 0 ≤ lam l0 κ t := by linarith
  have hω : 0 < omegaFac I.geom (by norm_num : 0 < 2) w := omegaFac_pos I.geom (by norm_num) w
  have hgl : I.ε * I.c / rd I.geom (w 0).1 (w 1).1 - Cg ≤ I.g ((w 0).1 - (w 1).1) := hg _ hr
  have h2N : 0 ≤ 2 / (N : ℝ) := by positivity
  have h2N' : 2 / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hN0]
    linarith
  have hrel : (relOf w).2 = (w 0).2 - (w 1).2 := rfl
  rw [hrel]
  have hHk : Hk I N w = ‖(w 0).2‖ ^ 2 + ‖(w 1).2‖ ^ 2 + 2 / (N : ℝ) * I.g ((w 0).1 - (w 1).1) := by
    unfold Hk
    simp [Fin.sum_univ_two]
  have hHkl : lam l0 κ t * (‖(w 0).2‖ ^ 2 + ‖(w 1).2‖ ^ 2) + lam l0 κ t * (2 / (N : ℝ)) *
      (I.ε * I.c / rd I.geom (w 0).1 (w 1).1 - Cg) ≤ lam l0 κ t * Hk I N w := by
    rw [hHk]
    have := mul_le_mul_of_nonneg_left hgl (mul_nonneg hlam0 h2N)
    linarith
  have hvs : lam l0 κ t * (‖(w 0).2‖ ^ 2 + ‖(w 1).2‖ ^ 2) =
      lam l0 κ t * (‖(w 0).2 - (w 1).2‖ ^ 2 / 2) +
        lam l0 κ t * (2 * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2) := by
    rw [vel_split (w 0).2 (w 1).2]
    ring
  have hs0 : 0 ≤ ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2 := by positivity
  have f1 : 0 ≤ (2 * lam l0 κ t - l0) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2 :=
    mul_nonneg (by linarith) hs0
  have f2 : 0 ≤ lam l0 κ t * (2 - 2 / (N : ℝ)) * Cg :=
    mul_nonneg (mul_nonneg hlam0 (by linarith)) hCg
  have f3 : 0 ≤ (l0 - lam l0 κ t) * Cg := mul_nonneg (by linarith) hCg
  have hwk : wk I N (k := 2) (by norm_num) l0 κ t w =
      omegaFac I.geom (by norm_num : 0 < 2) w * Real.exp (lam l0 κ t * Hk I N w) := rfl
  rw [hwk, ENNReal.ofReal_rpow_of_pos (mul_pos hω (Real.exp_pos _)),
    Real.mul_rpow hω.le (Real.exp_pos _).le, ← Real.exp_mul,
    ← omegaFac_rpow_eq I.geom (by norm_num) w]
  unfold qv
  have hE1 : 0 ≤ Real.exp (2 * l0 * Cg / 255) := (Real.exp_pos _).le
  have hP : 0 ≤ omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) :=
    Real.rpow_nonneg hω.le _
  have hE2 : 0 ≤ Real.exp ((-I.ε * lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
      lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) := (Real.exp_pos _).le
  have hexp : Real.exp (lam l0 κ t * Hk I N w * (-(1 / 255 : ℝ))) ≤
      Real.exp (2 * l0 * Cg / 255) * (Real.exp ((-I.ε * lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
        lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) *
        Real.exp (-(2 * l0 / 510) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [div_eq_mul_inv] at hHkl hvs f1 f2 f3 ⊢
    linarith [hHkl, hvs, f1, f2, f3]
  have hreal : omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) *
      Real.exp (lam l0 κ t * Hk I N w * (-(1 / 255 : ℝ))) ≤
      Real.exp (2 * l0 * Cg / 255) * (omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) *
      (Real.exp ((-I.ε * lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
        lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) *
        Real.exp (-(2 * l0 / 510) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2))) := by
    calc _ ≤ omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) *
          (Real.exp (2 * l0 * Cg / 255) * (Real.exp ((-I.ε * lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
          lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) *
          Real.exp (-(2 * l0 / 510) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp hP
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hE1, ENNReal.ofReal_mul hP, ENNReal.ofReal_mul hE2]

/-- (4) The integrand, pointwise: (1), (3) and `ENNReal.le_tsum`. -/
theorem pair_integrand_leE {Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ x : Pos, 0 < Metric.infDist x I.geom.periods → I.ε * I.c / Metric.infDist x I.geom.periods - Cg ≤ I.g x)
    {N : ℕ} (hN : 1 ≤ N) {l0 κ t : ℝ} (hl0 : 0 < l0) (hlam : lam l0 κ t ∈ Set.Icc (l0 / 2) l0) {h : Phase → ℝ≥0∞}
    (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) (w : Fin 2 → Phase) (hr : 0 < rd I.geom (w 0).1 (w 1).1) :
    perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
  have hw := wk_inv_leE hCg hg hN hl0 hlam w hr
  rcases perSum_cases I.geom hs (relOf w).1 (relOf w).2 with h0 | ⟨n, hn, hdn, hpn⟩
  · have hz : perSum I.geom h (relOf w) = 0 := h0
    rw [hz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 256 / 255), zero_mul]
    exact zero_le
  · have hpn' : perSum I.geom h (relOf w) = h ((relOf w).1 - n, (relOf w).2) := hpn
    have hrd : rd I.geom (w 0).1 (w 1).1 = ‖(relOf w).1 - n‖ := hdn
    rw [hpn']
    rw [hrd] at hw
    have hT : relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2) ≤
        ∑' m : I.geom.periods, relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (m : Pos), (relOf w).2) :=
      le_tsum (f := fun m : I.geom.periods =>
        relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (m : Pos), (relOf w).2)) (⟨n, hn⟩ : I.geom.periods)
    calc _ ≤ h ((relOf w).1 - n, (relOf w).2) ^ (256 / 255 : ℝ) *
          (ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (pairWeight I.geom (w 0).1 (w 1).1 *
          (ENNReal.ofReal (Real.exp ((-I.ε * lam l0 κ t * (2 * I.c / N) / ‖(relOf w).1 - n‖ -
            lam l0 κ t * ‖(relOf w).2‖ ^ 2 / 2) / 255)) * qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)))) :=
          by gcongr
      _ = ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
          relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
          dsimp only [relKerH, relKerE]
          ring
      _ ≤ ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
          ∑' m : I.geom.periods, relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (m : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
          gcongr

/-- `pair_dual_integral` for both signs. -/
theorem pair_dual_integralE (I : Interaction) (l0 : ℝ) (hl0 : 0 < l0) : ∃ Cd : ℝ≥0∞, Cd ≠ ⊤ ∧ ∀ (N : ℕ) (A κ t : ℝ), 1 ≤ N →
    lam l0 κ t ∈ Icc (l0 / 2) l0 → ∀ H : Phase → ℝ≥0∞, Measurable H → (∀ z u, 1 / 8 < ‖z‖ → H (z, u) = 0) →
      ∫⁻ w in Aset I.ε I.geom N A 2, perSum I.geom H (relOf w) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
        Cd * ∫⁻ q : Phase, H q ^ (256 / 255 : ℝ) * relKerE I.ε (lam l0 κ t) (2 * I.c / N) q := by
  obtain ⟨Cg, hCg, hg⟩ := g_pole_lower I
  refine ⟨ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (latC * ∫⁻ y, qv (2 * l0) y),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top latC_ne_top (qv_lintegral_lt_top (by positivity)).ne), ?_⟩
  intro N A κ t hN hl h hm hs
  have hA : MeasurableSet (Aset I.ε I.geom N A 2) := measurableSet_Aset _ _ _ _ _
  have : NeZero N := ⟨by omega⟩
  have hr0 : 0 ≤ rStarE N I.ε := rStarE_nonneg _ _
  calc _ ≤ ∫⁻ w in Aset I.ε I.geom N A 2, ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
        refine setLIntegral_mono' hA fun w hw => ?_
        have := pair_integrand_leE hCg hg hN hl0 hl hs w (hr0.trans_lt (hw.1 0 1 (by decide)))
        exact this
    _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ∫⁻ w, ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKerH I.ε (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (latC * (∫⁻ y, qv (2 * l0) y) * ∫⁻ q : Phase, relKerH I.ε (lam l0 κ t) (2 * I.c / N) h q) :=
        mul_le_mul_right (pair_split_integral I.geom (measurable_relKerH _ _ _ hm) (measurable_qv _)) _
    _ = _ := by rw [← mul_assoc]; rfl


end VPFPChaos.Endgame
