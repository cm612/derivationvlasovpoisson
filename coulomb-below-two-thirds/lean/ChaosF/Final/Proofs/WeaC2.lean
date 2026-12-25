module

public import ChaosF.Final.Proofs.WeaC2A
public import ChaosF.Final.Proofs.WeaC2B

/-! # Part W2: `wea_c2`, the cut-off error `O(eps^2)` (prefix `wc2_`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

theorem wc2_coul_norm (u : Pos) : ‖CoulombCutoff.coulombKernel 1 u‖ = ‖u‖ ^ (-2 : ℝ) := by
  by_cases hu : u = 0
  · subst hu
    simp [CoulombCutoff.coulombKernel, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  unfold CoulombCutoff.coulombKernel
  rw [norm_smul, Real.rpow_neg hr.le, Real.rpow_two, one_mul, norm_inv, norm_pow, norm_norm]
  field_simp

theorem wc2_K_meas : Measurable (CoulombCutoff.coulombKernel 1) := by
  unfold CoulombCutoff.coulombKernel
  exact (measurable_const.mul ((measurable_norm.pow_const 3).inv)).smul measurable_id

theorem wc2_core_eq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {u : Pos} (hu : ε ≤ ‖u‖) :
    coreForce ζ ε u = CoulombCutoff.coulombKernel 1 u := by
  have hr : 0 < ‖u‖ := lt_of_lt_of_le hε hu
  have hu0 : u ≠ 0 := norm_pos_iff.1 hr
  have hs : 1 ≤ ‖u‖ / ε := (one_le_div hε).2 hu
  have hz : ζ (‖u‖ / ε) = 0 := hζ.zero_of_ge _ hs
  have hp : coreProfile ζ (‖u‖ / ε) = (‖u‖ / ε) ^ (-2 : ℝ) := by
    unfold coreProfile
    rw [hz]
    ring
  have hpε : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [Real.rpow_neg hε.le, Real.rpow_two]
  have hpr : ‖u‖ ^ (-2 : ℝ) = (‖u‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]
  unfold coreForce CoulombCutoff.coulombKernel
  rw [if_neg hu0, hp, smul_smul]
  congr 1
  rw [Real.div_rpow hr.le hε.le, hpε, hpr]
  field_simp

theorem wc2_D_zero_far {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {u : Pos} (hu : ε ≤ ‖u‖) :
    wc2_D ζ ε u = 0 := by
  unfold wc2_D
  rw [wc2_core_eq hζ hε hu, sub_self]

theorem wc2_D_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (u : Pos) :
    ‖wc2_D ζ ε u‖ ≤ 2 * ‖u‖ ^ (-2 : ℝ) := by
  unfold wc2_D
  calc ‖coreForce ζ ε u - CoulombCutoff.coulombKernel 1 u‖
      ≤ ‖coreForce ζ ε u‖ + ‖CoulombCutoff.coulombKernel 1 u‖ := norm_sub_le _ _
    _ ≤ ‖u‖ ^ (-2 : ℝ) + ‖u‖ ^ (-2 : ℝ) :=
        add_le_add (wcb_coreForce_le hζ hε u) (le_of_eq (wc2_coul_norm u))
    _ = 2 * ‖u‖ ^ (-2 : ℝ) := by ring

theorem wc2_D_neg (ζ : ℝ → ℝ) (ε : ℝ) (u : Pos) : wc2_D ζ ε (-u) = -wc2_D ζ ε u := by
  unfold wc2_D
  rw [wc3_core_neg]
  have hK : CoulombCutoff.coulombKernel 1 (-u) = -CoulombCutoff.coulombKernel 1 u := by
    simp [CoulombCutoff.coulombKernel, norm_neg, smul_neg]
  rw [hK]
  abel

theorem wc2_D_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) : Measurable (wc2_D ζ ε) :=
  (ChaosF.Proofs.cp_core_continuous hζ hε).measurable.sub wc2_K_meas

/-- Integrability of `<k(x-y), J y>` for a kernel `k` with `|k(u)| <= |u|^(-2)` and an exponentially decaying `J`. -/
theorem wc2_kint {c : ℝ} (hc : 0 < c) {k : Pos → Pos} (hkm : Measurable k)
    (hkb : ∀ u : Pos, ‖k u‖ ≤ ‖u‖ ^ (-2 : ℝ)) {J : Pos → Pos} (hJm : Measurable J) {M : ℝ} (hM : 0 ≤ M)
    (hJb : ∀ y : Pos, ‖J y‖ ≤ M * Real.exp (-(c * ‖y‖))) (x : Pos) :
    Integrable (fun y : Pos => inner ℝ (k (x - y)) (J y)) ∧
      ‖∫ y : Pos, inner ℝ (k (x - y)) (J y)‖ ≤ M * (4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) := by
  have hE : Integrable (fun y : Pos => Real.exp (-(c * ‖y‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hF := (wc3_ind_int hc x)
  have hFi : Integrable (fun y : Pos => (ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y +
      Real.exp (-(c * ‖y‖))) := hF.1
  have hbd : ∀ y : Pos, ‖inner ℝ (k (x - y)) (J y)‖ ≤
      M * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) := by
    intro y
    calc ‖inner ℝ (k (x - y)) (J y)‖ ≤ ‖k (x - y)‖ * ‖J y‖ := norm_inner_le_norm _ _
      _ ≤ ‖x - y‖ ^ (-2 : ℝ) * (M * Real.exp (-(c * ‖y‖))) :=
          mul_le_mul (hkb _) (hJb y) (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = M * (‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖))) := by ring
      _ ≤ M * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) :=
          mul_le_mul_of_nonneg_left (wcb_kernel_major hc x y) hM
  have hmeas : Measurable (fun y : Pos => inner ℝ (k (x - y)) (J y)) :=
    Measurable.inner (𝕜 := ℝ) (hkm.comp (measurable_const.sub measurable_id)) hJm
  have hint : Integrable (fun y : Pos => inner ℝ (k (x - y)) (J y)) :=
    Integrable.mono' (hFi.const_mul M) hmeas.aestronglyMeasurable (ae_of_all _ hbd)
  refine ⟨hint, ?_⟩
  calc ‖∫ y : Pos, inner ℝ (k (x - y)) (J y)‖
      ≤ ∫ y : Pos, M * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) :=
        norm_integral_le_of_norm_le (hFi.const_mul M) (ae_of_all _ hbd)
    _ = M * (4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) := by
        rw [integral_const_mul, hF.2]

/-- Integrability of `w(y) k(x-y)` for a weight `|w(y)| <= M e^(-c|y|)`. -/
theorem wc2_sint {c : ℝ} (hc : 0 < c) {k : Pos → Pos} (hkm : Measurable k)
    (hkb : ∀ u : Pos, ‖k u‖ ≤ ‖u‖ ^ (-2 : ℝ)) {w : Pos → ℝ} (hwm : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hwb : ∀ y : Pos, |w y| ≤ M * Real.exp (-(c * ‖y‖))) (x : Pos) :
    Integrable (fun y : Pos => w y • k (x - y)) := by
  have hE : Integrable (fun y : Pos => Real.exp (-(c * ‖y‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hF := wc3_ind_int hc x
  have hFi : Integrable (fun y : Pos => (ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y +
      Real.exp (-(c * ‖y‖))) := hF.1
  have hbd : ∀ y : Pos, ‖w y • k (x - y)‖ ≤
      M * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    calc |w y| * ‖k (x - y)‖ ≤ (M * Real.exp (-(c * ‖y‖))) * ‖x - y‖ ^ (-2 : ℝ) :=
          mul_le_mul (hwb y) (hkb _) (norm_nonneg _) (mul_nonneg hM (Real.exp_pos _).le)
      _ = M * (‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖))) := by ring
      _ ≤ M * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) :=
          mul_le_mul_of_nonneg_left (wcb_kernel_major hc x y) hM
  have hmeas : Measurable (fun y : Pos => w y • k (x - y)) :=
    hwm.smul (hkm.comp (measurable_const.sub measurable_id))
  exact Integrable.mono' (hFi.const_mul M) hmeas.aestronglyMeasurable (ae_of_all _ hbd)

/-- Fubini: the cut field is the density-weighted convolution. -/
theorem wc2_E_eq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    weaCutField ζ ε f t x = ∫ y : Pos, (∫ v : Pos, f t (y, v)) • coreForce ζ ε (x - y) := by
  unfold weaCutField
  have hI : Integrable (fun z : Phase => f t z • coreForce ζ ε (x - z.1)) := wc3_wcf_int hζ hε hf ht x
  have hI' : Integrable (fun z : Phase => f t z • coreForce ζ ε (x - z.1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [Measure.volume_eq_prod, integral_prod _ hI']
  congr 1
  funext y
  exact integral_smul_const (fun v : Pos => f t (y, v)) (coreForce ζ ε (x - y))

theorem wc2_E_diff {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    weaCutField ζ ε f t x - E f t x = ∫ y : Pos, (∫ v : Pos, f t (y, v)) • wc2_D ζ ε (x - y) := by
  have hc : 0 < c := hf.c_pos
  have hM : 0 ≤ C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) := mul_nonneg hf.C_pos.le
    (integral_nonneg (fun v => (Real.exp_pos _).le))
  have hwb : ∀ y : Pos, |∫ v : Pos, f t (y, v)| ≤ C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖y‖)) := by
    intro y
    rw [← Real.norm_eq_abs]
    exact (wc2b_slice_int hf ht y).2
  have hK0 : E f t x = ∫ y : Pos, (∫ v : Pos, f t (y, v)) • CoulombCutoff.coulombKernel 1 (x - y) := rfl
  have i1 := wc2_sint hc ((ChaosF.Proofs.cp_core_continuous hζ hε).measurable) (fun u => wcb_coreForce_le hζ hε u)
    (wc2b_rho_meas hf ht) hM hwb x
  have i2 := wc2_sint hc wc2_K_meas (fun u => le_of_eq (wc2_coul_norm u))
    (wc2b_rho_meas hf ht) hM hwb x
  rw [wc2_E_eq hζ hε hf ht x, hK0, ← integral_sub i1 i2]
  congr 1
  funext y
  unfold wc2_D
  rw [smul_sub]

theorem wc2_E_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ‖weaCutField ζ ε f t x - E f t x‖ ≤ 4 * Real.pi * (C * (∫ v : Pos, Real.exp (-(c * ‖v‖)))) * ε ^ 2 := by
  have hc : 0 < c := hf.c_pos
  have hM : 0 ≤ C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) := mul_nonneg hf.C_pos.le
    (integral_nonneg (fun v => (Real.exp_pos _).le))
  rw [wc2_E_diff hζ hε hf ht x]
  refine wc2a_scalar (L := C * (∫ v : Pos, Real.exp (-(c * ‖v‖)))) (M := C * (∫ v : Pos, Real.exp (-(c * ‖v‖))))
    hε (wc2_D_meas hζ hε) (fun u hu => wc2_D_zero_far hζ hε hu)
    (fun u => wc2_D_bound hζ hε u) (wc2_D_neg ζ ε) (wc2b_rho_meas hf ht) hM
    (fun x y => wc2b_rho_lip hf ht x y) (fun y => ?_) x
  rw [← Real.norm_eq_abs]
  exact (wc2b_slice_int hf ht y).2.trans
    (mul_le_of_le_one_right hM (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg y)))))

theorem wc2_J_bd {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ‖testCurrent f φ t y‖ ≤ K * C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) := by
  have hc : 0 < c := hf.c_pos
  have hM : 0 ≤ K * C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) :=
    mul_nonneg (mul_nonneg hφ.K_pos.le hf.C_pos.le) (integral_nonneg (fun v => (Real.exp_pos _).le))
  refine (wcb_J_bound hf hφ ht y).trans (mul_le_of_le_one_right hM ?_)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg y)))

theorem wc2_KJ_diff {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    kernelConvolution (testCurrent f φ t) x - weaCutConv ζ ε (testCurrent f φ t) x =
      -∫ y : Pos, inner ℝ (wc2_D ζ ε (x - y)) (testCurrent f φ t y) := by
  have hc : 0 < c := hf.c_pos
  have hM : 0 ≤ K * C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) :=
    mul_nonneg (mul_nonneg hφ.K_pos.le hf.C_pos.le) (integral_nonneg (fun v => (Real.exp_pos _).le))
  have hJb : ∀ y : Pos, ‖testCurrent f φ t y‖ ≤
      (K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖y‖)) := fun y => wcb_J_bound hf hφ ht y
  have k1 := (wc2_kint hc wc2_K_meas (fun u => le_of_eq (wc2_coul_norm u)) (wc3_J_meas hf hφ ht) hM hJb x).1
  have k2 := (wc2_kint hc (ChaosF.Proofs.cp_core_continuous hζ hε).measurable
    (fun u => wcb_coreForce_le hζ hε u) (wc3_J_meas hf hφ ht) hM hJb x).1
  unfold kernelConvolution weaCutConv
  rw [← integral_sub k1 k2, ← integral_neg]
  congr 1
  funext y
  unfold wc2_D
  rw [inner_sub_left]
  ring

theorem wc2_KJ_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    |kernelConvolution (testCurrent f φ t) x - weaCutConv ζ ε (testCurrent f φ t) x| ≤
      4 * Real.pi * (2 * C * K * (∫ v : Pos, Real.exp (-(c * ‖v‖)))) * ε ^ 2 := by
  have hc : 0 < c := hf.c_pos
  have hL : 0 ≤ 2 * C * K * (∫ v : Pos, Real.exp (-(c * ‖v‖))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hf.C_pos.le) hφ.K_pos.le)
      (integral_nonneg (fun v => (Real.exp_pos _).le))
  rw [wc2_KJ_diff hζ hε hf hφ ht x, abs_neg, ← Real.norm_eq_abs]
  exact wc2a_inner hε (wc2_D_meas hζ hε) (fun u hu => wc2_D_zero_far hζ hε hu)
    (fun u => wc2_D_bound hζ hε u) (wc2_D_neg ζ ε) (wc3_J_meas hf hφ ht) hL
    (wc2b_J_lip hf hφ ht) (wc2_J_bd hf hφ ht) x

/-- Fluctuation pairings of a bounded function: `|<nu_N, h>| <= 2 sup |h|`. -/
theorem wc2_fl_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) {h : Phase → ℝ} {s : ℝ}
    (hh : ∀ z : Phase, |h z| ≤ s) : |fluctuationPairing f t h Z| ≤ 2 * s := by
  unfold fluctuationPairing
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hqN : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hNpos.ne'
  have h1 : |(N : ℝ)⁻¹ * ∑ i, h (Z i)| ≤ s := by
    rw [abs_mul, abs_of_nonneg hq]
    calc (N : ℝ)⁻¹ * |∑ i, h (Z i)| ≤ (N : ℝ)⁻¹ * ∑ i, s :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hh (Z i))) hq
      _ = s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hqN, one_mul]
  have h2 : |∫ z : Phase, h z * f t z| ≤ s := by
    have hint : Integrable (fun z : Phase => s * f t z) := (hf.probability t ht).1.const_mul s
    have hb : ∀ z : Phase, ‖h z * f t z‖ ≤ s * f t z := fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)]
      exact mul_le_mul_of_nonneg_right (hh z) (hf.positive t ht z).le
    have := norm_integral_le_of_norm_le hint (ae_of_all _ hb)
    rw [integral_const_mul, (hf.probability t ht).2, mul_one, Real.norm_eq_abs] at this
    exact this
  calc |(N : ℝ)⁻¹ * ∑ i, h (Z i) - ∫ z : Phase, h z * f t z|
      ≤ |(N : ℝ)⁻¹ * ∑ i, h (Z i)| + |∫ z : Phase, h z * f t z| := abs_sub _ _
    _ ≤ s + s := add_le_add h1 h2
    _ = 2 * s := by ring

theorem wea_c2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (_hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (_hT : 0 < T) (hpad : 0 < pad) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ Z : Config N,
        abs ((N : ℝ)⁻¹ * (∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1 - E f t (Z i).1))) +
          abs (fluctuationPairing f t (fun z => kernelConvolution (testCurrent f φ t) z.1 -
            weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z) ≤ C * coreRadius β N ^ 2 := by
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(c₀ * ‖v‖)) := integral_nonneg (fun v => (Real.exp_pos _).le)
  refine ⟨20 * Real.pi * |C₀| * K * (∫ v : Pos, Real.exp (-(c₀ * ‖v‖))),
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hK.le) hI0, ?_⟩
  intro f hf φ hφ N hN t ht Z
  have hC : 0 < C₀ := hf.C_pos
  have hCabs : |C₀| = C₀ := abs_of_pos hC
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hNpos _
  have hq : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hqN : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hNpos.ne'
  have htw : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  set ε := coreRadius β N with hεdef
  set I := ∫ v : Pos, Real.exp (-(c₀ * ‖v‖)) with hIdef
  have hT1 : |(N : ℝ)⁻¹ * (∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ ε f t (Z i).1 - E f t (Z i).1))|
      ≤ K * (4 * Real.pi * (C₀ * I) * ε ^ 2) := by
    rw [abs_mul, abs_of_nonneg hq]
    have hpt : ∀ i : Fin N, |inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ ε f t (Z i).1 - E f t (Z i).1)|
        ≤ K * (4 * Real.pi * (C₀ * I) * ε ^ 2) := fun i =>
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (wcb_vel_bound hφ htw (Z i)) (wc2_E_bound hζ hε hf htw (Z i).1) (norm_nonneg _) hK.le)
    calc (N : ℝ)⁻¹ * |∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ ε f t (Z i).1 - E f t (Z i).1)|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, K * (4 * Real.pi * (C₀ * I) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hpt i)) hq
      _ = K * (4 * Real.pi * (C₀ * I) * ε ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hqN, one_mul]
  have hT2 := wc2_fl_bound hf htw hN1 Z (h := fun z : Phase => kernelConvolution (testCurrent f φ t) z.1 -
      weaCutConv ζ ε (testCurrent f φ t) z.1)
    (s := 4 * Real.pi * (2 * C₀ * K * I) * ε ^ 2) (fun z => wc2_KJ_bound hζ hε hf hφ htw z.1)
  have hfin : K * (4 * Real.pi * (C₀ * I) * ε ^ 2) + 2 * (4 * Real.pi * (2 * C₀ * K * I) * ε ^ 2) =
      (20 * Real.pi * C₀ * K * I) * ε ^ 2 := by ring
  calc _ ≤ K * (4 * Real.pi * (C₀ * I) * ε ^ 2) + 2 * (4 * Real.pi * (2 * C₀ * K * I) * ε ^ 2) :=
        add_le_add hT1 hT2
    _ = (20 * Real.pi * C₀ * K * I) * ε ^ 2 := hfin
    _ = 20 * Real.pi * |C₀| * K * I * ε ^ 2 := by rw [hCabs]

end ChaosF
