module

public import RieszChaos.ProofsB.Lead.CrcMain1
public import RieszChaos.ProofsB.Lead.CrsScore
public import RieszChaos.ProofsB.Lead.CrcKernel

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

set_option maxHeartbeats 800000 in
/-- Pointwise comparison of the physical and the free integrand on the good set. -/
lemma crc_pointwise {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d r h ρ B L Cd C8 CT C1 : ℝ}
    (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hχ : SmoothCutoff χ)
    (hr : r ∈ softTimeInterval T0) (hrh : r + h ∈ softTimeInterval T0)
    (hd : 0 < d) (hh : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hL : 0 ≤ L) (hCd : 0 ≤ Cd) (hCT : 0 ≤ CT) (hC8 : 0 ≤ C8) (hC1 : 0 ≤ C1) (hB : 0 ≤ B)
    (h2d : 2 * d ≤ ρ * h) (hCh : Cd * h ≤ ρ)
    (hBs : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hLs : ∀ z z' : Phase, ‖velocityScore f r z - velocityScore f r z'‖ ≤ L * phaseDist z z')
    (hdisp : ∀ z z' : Phase,
      ‖((Φ (r + h) r z).1 - (Φ (r + h) r z').1) - ((z.1 - z'.1) + (r + h - r) • (z.2 - z'.2))‖
        ≤ Cd * (r + h - r) ^ 2)
    (hTr : ∀ z : Phase, japaneseBracket z ^ 8 *
      (f r z * ‖velocityScore f (r + h) (Φ (r + h) r z) - velocityScore f r z‖) ≤ CT * (r + h - r))
    (hR0 : ∀ z : Phase, japaneseBracket z ^ 8 * f r z ≤ C8)
    (hC1' : ∀ z : Phase, japaneseBracket z ^ 4 * ‖iteratedFDeriv ℝ 1 (f r) z‖ ≤ C1)
    (p : CrsVar) (hp : p ∈ crsGood ρ) :
    |crsPhys χ d f Φ r h p - crsFree f r p| ≤
      (4 * (64 * C8 ^ 2) * B * L + 16 * (64 * C8 ^ 2) * B ^ 2 * Cd
        + 2 * B * (128 * C8 * CT) + 4 * (64 * C8 * C1) * B ^ 2) * (h * (ρ⁻¹) ^ 5) *
      (((1 + ‖p.1.1‖) ^ 4)⁻¹ * ((1 + ‖p.1.2‖) ^ 4)⁻¹ * ((1 + ‖p.2.1‖) ^ 4)⁻¹) := by
  rcases p with ⟨⟨x, v⟩, ⟨w, y⟩⟩
  simp only [crsGood, Set.mem_setOf_eq] at hp
  obtain ⟨hy1, hy2, hy3⟩ := hp
  have hR1 : 1 ≤ ρ⁻¹ := by
    rw [one_le_inv₀ hρ]; exact hρ1
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy1
    linarith
  have hne' : y + (v - w) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy3
    linarith
  have hdisp' : ∀ z z' : Phase,
      ‖((Φ (r + h) r z).1 - (Φ (r + h) r z').1) - ((z.1 - z'.1) + h • (z.2 - z'.2))‖
        ≤ Cd * h ^ 2 := by
    intro z z'
    have := hdisp z z'
    rwa [show r + h - r = h by ring] at this
  have hTr' : ∀ z : Phase, japaneseBracket z ^ 8 *
      (f r z * ‖velocityScore f (r + h) (Φ (r + h) r z) - velocityScore f r z‖) ≤ CT * h := by
    intro z
    have := hTr z
    rwa [show r + h - r = h by ring] at this
  have hfpos : ∀ z : Phase, 0 < f r z := fun z => crs_f_pos hb hΦ hT0 r hr z
  have hfposr : ∀ z : Phase, 0 ≤ f r z := fun z => (hfpos z).le
  -- the displaced point
  have hYeq : crsY Φ r h ((x, v), (w, y)) - (y + (v - w)) =
      h⁻¹ • (((Φ (r + h) r (x, v)).1 - (Φ (r + h) r (x - h • y, w)).1) -
        (h • y + h • (v - w))) := by
    unfold crsY
    simp only [crsSnd]
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  have hYq : ‖crsY Φ r h ((x, v), (w, y)) - (y + (v - w))‖ ≤ Cd * h := by
    rw [hYeq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
    have hd2 := hdisp' (x, v) (x - h • y, w)
    dsimp only at hd2
    rw [sub_sub_cancel] at hd2
    calc h⁻¹ * ‖((Φ (r + h) r (x, v)).1 - (Φ (r + h) r (x - h • y, w)).1) -
          (h • y + h • (v - w))‖ ≤ h⁻¹ * (Cd * h ^ 2) :=
          mul_le_mul_of_nonneg_left hd2 (inv_nonneg.2 hh.le)
      _ = Cd * h := by field_simp
  set Y := crsY Φ r h ((x, v), (w, y)) with hY
  have hYn : ρ ≤ ‖Y‖ := by
    have h1 := norm_sub_norm_le (y + (v - w)) Y
    rw [norm_sub_rev] at h1
    linarith
  have hY0 : Y ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hYn; linarith
  have hyh : 2 * d ≤ ‖h • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    nlinarith
  have hYh : 2 * d ≤ ‖h • Y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    nlinarith
  have hy' : ρ ≤ ‖y + (v - w)‖ := by linarith
  -- physical integrand
  have hPhys : crsPhys χ d f Φ r h ((x, v), (w, y)) =
      f r (x, v) * f r (x - h • y, w) *
        (inner ℝ (velocityScore f r (x, v) - velocityScore f r (x - h • y, w))
            (rieszKernel 2 y) *
          inner ℝ (velocityScore f (r + h) (Φ (r + h) r (x, v)) -
              velocityScore f (r + h) (Φ (r + h) r (x - h • y, w))) (rieszKernel 2 Y)) := by
    unfold crsPhys
    simp only [crsSnd]
    rw [crc_phys_kernel hχ hd hh hyh, crc_phys_kernel hχ hd hh hYh]
  have hFree : crsFree f r ((x, v), (w, y)) =
      f r (x, v) * f r (x, w) *
        (inner ℝ (velocityScore f r (x, v) - velocityScore f r (x, w)) (rieszKernel 2 y) *
          inner ℝ (velocityScore f r (x, v) - velocityScore f r (x, w))
            (rieszKernel 2 (y + (v - w)))) := by
    unfold crsFree
    ring
  have hsplit_eq : crsPhys χ d f Φ r h ((x, v), (w, y)) - crsFree f r ((x, v), (w, y)) =
      f r (x, v) * f r (x - h • y, w) * inner ℝ (velocityScore f r (x, v) - velocityScore f r (x - h • y, w)) (rieszKernel 2 y) * inner ℝ (velocityScore f (r + h) (Φ (r + h) r (x, v)) - velocityScore f (r + h) (Φ (r + h) r (x - h • y, w))) (rieszKernel 2 Y)
      - f r (x, v) * f r (x, w) * inner ℝ (velocityScore f r (x, v) - velocityScore f r (x, w)) (rieszKernel 2 y) * inner ℝ (velocityScore f r (x, v) - velocityScore f r (x, w)) (rieszKernel 2 (y + (v - w))) := by
    rw [hPhys, hFree]; ring
  rw [hsplit_eq]
  dsimp only
  have hFb0 : 0 ≤ f r (x, v) * f r (x - h • y, w) := mul_nonneg (hfposr _) (hfposr _)
  have hD0 : ‖velocityScore f r (x, v) - velocityScore f r (x, w)‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hBs r hr (x, v), hBs r hr (x, w)])
  have hD : ‖velocityScore f r (x, v) - velocityScore f r (x - h • y, w)‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hBs r hr (x, v), hBs r hr (x - h • y, w)])
  have hD' : ‖velocityScore f (r + h) (Φ (r + h) r (x, v)) -
      velocityScore f (r + h) (Φ (r + h) r (x - h • y, w))‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by
      linarith [hBs (r + h) hrh (Φ (r + h) r (x, v)), hBs (r + h) hrh (Φ (r + h) r (x - h • y, w))])
  have hu : ‖rieszKernel 2 y‖ ≤ ρ⁻¹ ^ 2 := by
    rw [crc_kernel_norm hy0, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hy1.le 2)
  have hu' : ‖rieszKernel 2 (y + (v - w))‖ ≤ ρ⁻¹ ^ 2 := by
    rw [crc_kernel_norm hne', inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hy' 2)
  have hU : ‖rieszKernel 2 Y‖ ≤ ρ⁻¹ ^ 2 := by
    rw [crc_kernel_norm hY0, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hYn 2)
  have hnorm_hy : ‖h • y‖ ≤ h * ρ⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left hy2.le hh.le
  have hbc : ‖(x - h • y, w) - (x, w)‖ ≤ h * ρ⁻¹ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_sub_cancel_left, norm_neg]
    exact max_le hnorm_hy (by positivity)
  have hpd : phaseDist (x, w) (x - h • y, w) ≤ h * ρ⁻¹ := by
    have e1 : ((x, w) - (x - h • y, w) : Phase) = (h • y, 0) := by ext <;> simp
    unfold phaseDist phaseNorm phaseNormSq
    rw [e1]
    dsimp only
    rw [norm_zero]
    calc Real.sqrt (‖h • y‖ ^ 2 + 0 ^ 2) ≤ Real.sqrt ((h * ρ⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (h • y)])
      _ = h * ρ⁻¹ := Real.sqrt_sq (by positivity)
  have hDD0 : ‖(velocityScore f r (x, v) - velocityScore f r (x - h • y, w)) -
      (velocityScore f r (x, v) - velocityScore f r (x, w))‖ ≤ L * (h * ρ⁻¹) := by
    have e2 : (velocityScore f r (x, v) - velocityScore f r (x - h • y, w)) -
        (velocityScore f r (x, v) - velocityScore f r (x, w)) =
        velocityScore f r (x, w) - velocityScore f r (x - h • y, w) := by abel
    rw [e2]
    exact (hLs _ _).trans (mul_le_mul_of_nonneg_left hpd hL)
  have hUu : ‖rieszKernel 2 Y - rieszKernel 2 (y + (v - w))‖ ≤ 4 * ρ⁻¹ ^ 3 * (Cd * h) :=
    (crc_kernel_lip hρ hYn hy').trans (by
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left hYq (by positivity))
  have hsplit : (velocityScore f (r + h) (Φ (r + h) r (x, v)) -
      velocityScore f (r + h) (Φ (r + h) r (x - h • y, w))) -
      (velocityScore f r (x, v) - velocityScore f r (x, w)) =
      ((velocityScore f (r + h) (Φ (r + h) r (x, v)) - velocityScore f r (x, v)) -
        (velocityScore f (r + h) (Φ (r + h) r (x - h • y, w)) - velocityScore f r (x - h • y, w))) +
      ((velocityScore f r (x, v) - velocityScore f r (x - h • y, w)) -
        (velocityScore f r (x, v) - velocityScore f r (x, w))) := by abel
  -- weights
  have hA1n : 0 ≤ ((1 + ‖x‖) ^ 4)⁻¹ := by positivity
  have hA2n : 0 ≤ ((1 + ‖v‖) ^ 4)⁻¹ := by positivity
  have hB1n : 0 ≤ ((1 + ‖w‖) ^ 4)⁻¹ := by positivity
  have hfbB : f r (x - h • y, w) ≤ 4 * C8 * ((1 + ‖w‖) ^ 4)⁻¹ :=
    crc_wt_snd8 (z := (x - h • y, w)) hC8 (hfposr _) (hR0 (x - h • y, w))
  have hfaA : f r (x, v) ≤ 16 * C8 * ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ :=
    crc_wt_pair (z := (x, v)) hC8 (hR0 (x, v))
  have hfaT : f r (x, v) * ‖velocityScore f (r + h) (Φ (r + h) r (x, v)) -
      velocityScore f r (x, v)‖ ≤ 16 * (CT * h) * ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ :=
    crc_wt_pair (z := (x, v)) (mul_nonneg hCT hh.le) (hTr' (x, v))
  have hfbT : f r (x - h • y, w) * ‖velocityScore f (r + h) (Φ (r + h) r (x - h • y, w)) -
      velocityScore f r (x - h • y, w)‖ ≤ 4 * (CT * h) * ((1 + ‖w‖) ^ 4)⁻¹ :=
    crc_wt_snd8 (z := (x - h • y, w)) (mul_nonneg hCT hh.le) (mul_nonneg (hfposr _) (norm_nonneg _))
      (hTr' (x - h • y, w))
  have hfa0 : 0 ≤ 16 * C8 * ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC8) hA1n) hA2n
  have hfb0 : 0 ≤ 4 * C8 * ((1 + ‖w‖) ^ 4)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) hC8) hB1n
  have hTa : f r (x, v) * f r (x - h • y, w) * ‖velocityScore f (r + h) (Φ (r + h) r (x, v)) -
      velocityScore f r (x, v)‖ ≤
      64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by
    calc f r (x, v) * f r (x - h • y, w) * ‖velocityScore f (r + h) (Φ (r + h) r (x, v)) -
          velocityScore f r (x, v)‖
        = f r (x - h • y, w) * (f r (x, v) * ‖velocityScore f (r + h) (Φ (r + h) r (x, v)) -
          velocityScore f r (x, v)‖) := by ring
      _ ≤ (4 * C8 * ((1 + ‖w‖) ^ 4)⁻¹) * (16 * (CT * h) * ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹) :=
          mul_le_mul hfbB hfaT (mul_nonneg (hfposr (x, v)) (norm_nonneg _)) hfb0
      _ = 64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by ring
  have hTb : f r (x, v) * f r (x - h • y, w) * ‖velocityScore f (r + h) (Φ (r + h) r (x - h • y, w)) -
      velocityScore f r (x - h • y, w)‖ ≤
      64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by
    calc f r (x, v) * f r (x - h • y, w) * ‖velocityScore f (r + h) (Φ (r + h) r (x - h • y, w)) -
          velocityScore f r (x - h • y, w)‖
        = f r (x, v) * (f r (x - h • y, w) * ‖velocityScore f (r + h) (Φ (r + h) r (x - h • y, w)) -
          velocityScore f r (x - h • y, w)‖) := by ring
      _ ≤ (16 * C8 * ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹) * (4 * (CT * h) * ((1 + ‖w‖) ^ 4)⁻¹) :=
          mul_le_mul hfaA hfbT (mul_nonneg (hfposr (x - h • y, w)) (norm_nonneg _)) hfa0
      _ = 64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by ring
  have hTel := crc_telescope (Fb := f r (x, v) * f r (x - h • y, w)) (Fc := f r (x, v) * f r (x, w))
    (Bd := 2 * B) (M := ρ⁻¹ ^ 2) (δ := L * (h * ρ⁻¹)) (δ' := 4 * ρ⁻¹ ^ 3 * (Cd * h))
    (ta := 64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹))
    (tb := 64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹))
    (D := velocityScore f r (x, v) - velocityScore f r (x - h • y, w))
    (D0 := velocityScore f r (x, v) - velocityScore f r (x, w))
    (D' := velocityScore f (r + h) (Φ (r + h) r (x, v)) -
      velocityScore f (r + h) (Φ (r + h) r (x - h • y, w)))
    (Ta := velocityScore f (r + h) (Φ (r + h) r (x, v)) - velocityScore f r (x, v))
    (Tb := velocityScore f (r + h) (Φ (r + h) r (x - h • y, w)) - velocityScore f r (x - h • y, w))
    (u := rieszKernel 2 y) (u' := rieszKernel 2 (y + (v - w))) (U := rieszKernel 2 Y)
    hFb0 (by linarith) (by positivity) hD0 hD hD' hu hu' hU hDD0 hUu hsplit hTa hTb
  have hFbG : f r (x, v) * f r (x - h • y, w) ≤
      64 * C8 ^ 2 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by
    calc f r (x, v) * f r (x - h • y, w)
        ≤ (16 * C8 * ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹) * (4 * C8 * ((1 + ‖w‖) ^ 4)⁻¹) :=
          mul_le_mul hfaA hfbB (hfposr _) hfa0
      _ = 64 * C8 ^ 2 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by ring
  have hFbc : |f r (x, v) * f r (x - h • y, w) - f r (x, v) * f r (x, w)| ≤
      64 * C8 * C1 * (h * ρ⁻¹) * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by
    have hlip := crc_f_lip_x hb hr hC1 hC1' w (b := (x - h • y, w)) (c := (x, w)) rfl rfl
    have hlip' : |f r (x - h • y, w) - f r (x, w)| ≤ 4 * C1 * ((1 + ‖w‖) ^ 4)⁻¹ * (h * ρ⁻¹) := by
      rw [Real.norm_eq_abs] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hbc (by positivity))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hfposr _)]
    calc f r (x, v) * |f r (x - h • y, w) - f r (x, w)|
        ≤ (16 * C8 * ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹) * (4 * C1 * ((1 + ‖w‖) ^ 4)⁻¹ * (h * ρ⁻¹)) :=
          mul_le_mul hfaA hlip' (abs_nonneg _) hfa0
      _ = 64 * C8 * C1 * (h * ρ⁻¹) * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) := by ring
  refine le_trans hTel ?_
  have hR5 : 0 ≤ h * ρ⁻¹ ^ 5 := by positivity
  have hG : 0 ≤ ((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹ := by positivity
  have hR4 : ρ⁻¹ ^ 4 ≤ ρ⁻¹ ^ 5 := pow_le_pow_right₀ hR1 (by norm_num)
  have e1 : 2 * (f r (x, v) * f r (x - h • y, w)) * (L * (h * ρ⁻¹)) * (2 * B) * (ρ⁻¹ ^ 2) ^ 2 ≤
      4 * (64 * C8 ^ 2) * B * L * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by
    have hpos : 0 ≤ 4 * B * L * (h * ρ⁻¹ ^ 5) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hB) hL) hR5
      linarith
    calc 2 * (f r (x, v) * f r (x - h • y, w)) * (L * (h * ρ⁻¹)) * (2 * B) * (ρ⁻¹ ^ 2) ^ 2
        = (4 * B * L * (h * ρ⁻¹ ^ 5)) * (f r (x, v) * f r (x - h • y, w)) := by ring
      _ ≤ (4 * B * L * (h * ρ⁻¹ ^ 5)) * (64 * C8 ^ 2 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) :=
          mul_le_mul_of_nonneg_left hFbG hpos
      _ = 4 * (64 * C8 ^ 2) * B * L * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by ring
  have e2 : f r (x, v) * f r (x - h • y, w) * (2 * B) ^ 2 * ρ⁻¹ ^ 2 * (4 * ρ⁻¹ ^ 3 * (Cd * h)) ≤
      16 * (64 * C8 ^ 2) * B ^ 2 * Cd * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by
    have hpos : 0 ≤ 16 * B ^ 2 * Cd * (h * ρ⁻¹ ^ 5) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hCd) hR5
    calc f r (x, v) * f r (x - h • y, w) * (2 * B) ^ 2 * ρ⁻¹ ^ 2 * (4 * ρ⁻¹ ^ 3 * (Cd * h))
        = (16 * B ^ 2 * Cd * (h * ρ⁻¹ ^ 5)) * (f r (x, v) * f r (x - h • y, w)) := by ring
      _ ≤ (16 * B ^ 2 * Cd * (h * ρ⁻¹ ^ 5)) * (64 * C8 ^ 2 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) :=
          mul_le_mul_of_nonneg_left hFbG hpos
      _ = 16 * (64 * C8 ^ 2) * B ^ 2 * Cd * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by ring
  have e3 : (2 * B) * (ρ⁻¹ ^ 2) ^ 2 * (64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) +
      64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) ≤
      2 * B * (128 * C8 * CT) * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by
    have hpos : 0 ≤ 128 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC8) hCT) hh.le) hG
    have hR45 : (2 * B) * ρ⁻¹ ^ 4 ≤ (2 * B) * ρ⁻¹ ^ 5 :=
      mul_le_mul_of_nonneg_left hR4 (by linarith)
    calc (2 * B) * (ρ⁻¹ ^ 2) ^ 2 * (64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) +
          64 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹))
        = ((2 * B) * ρ⁻¹ ^ 4) * (128 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by ring
      _ ≤ ((2 * B) * ρ⁻¹ ^ 5) * (128 * C8 * CT * h * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) :=
          mul_le_mul_of_nonneg_right hR45 hpos
      _ = 2 * B * (128 * C8 * CT) * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by ring
  have e4 : |f r (x, v) * f r (x - h • y, w) - f r (x, v) * f r (x, w)| * (2 * B) ^ 2 * (ρ⁻¹ ^ 2) ^ 2 ≤
      4 * (64 * C8 * C1) * B ^ 2 * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by
    have hpos : 0 ≤ 4 * (64 * C8 * C1) * B ^ 2 * (h * ρ⁻¹ ^ 5) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hC8) hC1)) (sq_nonneg B)) hR5
    have hpos' : 0 ≤ 64 * C8 * C1 * (h * ρ⁻¹) * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC8) hC1) (mul_nonneg hh.le (inv_nonneg.2 hρ.le))) hG
    calc |f r (x, v) * f r (x - h • y, w) - f r (x, v) * f r (x, w)| * (2 * B) ^ 2 * (ρ⁻¹ ^ 2) ^ 2
        ≤ (64 * C8 * C1 * (h * ρ⁻¹) * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) * (2 * B) ^ 2 * (ρ⁻¹ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFbc (sq_nonneg _)) (sq_nonneg _)
      _ = 4 * (64 * C8 * C1) * B ^ 2 * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by ring
  have hkc : (4 * (64 * C8 ^ 2) * B * L + 16 * (64 * C8 ^ 2) * B ^ 2 * Cd
        + 2 * B * (128 * C8 * CT) + 4 * (64 * C8 * C1) * B ^ 2) * (h * ρ⁻¹ ^ 5) *
      (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹) =
      4 * (64 * C8 ^ 2) * B * L * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) +
      16 * (64 * C8 ^ 2) * B ^ 2 * Cd * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) +
      2 * B * (128 * C8 * CT) * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) +
      4 * (64 * C8 * C1) * B ^ 2 * (h * ρ⁻¹ ^ 5 * (((1 + ‖x‖) ^ 4)⁻¹ * ((1 + ‖v‖) ^ 4)⁻¹ * ((1 + ‖w‖) ^ 4)⁻¹)) := by ring
  rw [hkc]
  linarith [e1, e2, e3, e4]

end RieszChaos.ProofsB
