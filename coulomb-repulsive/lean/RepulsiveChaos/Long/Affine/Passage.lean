module
public import RepulsiveChaos.Long.Affine.Angle
public import RepulsiveChaos.Stress.Correction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

theorem cross_gen_w (n m w : Pos) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hw : ‖w‖ ≤ 1) :
    ‖inner ℝ m w • m - inner ℝ n w • n‖ ≤ crossNorm n m := by
  have hcross : crossNorm n m = Real.sqrt (1 - (inner ℝ n m) ^ 2) := by
    unfold crossNorm; rw [hn, hm]; norm_num
  rw [hcross]
  have ht : (inner ℝ n m) ^ 2 ≤ 1 := by
    have h := abs_real_inner_le_norm n m
    rw [hn, hm, mul_one] at h
    nlinarith [abs_nonneg (inner ℝ n m), sq_abs (inner ℝ n m)]
  obtain ⟨t, ht_def⟩ : ∃ t, t = inner ℝ n m := ⟨_, rfl⟩
  rw [← ht_def] at ht ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = inner ℝ m w := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = inner ℝ n w := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have hmn : inner ℝ m n = t := by rw [real_inner_comm, ht_def]
  have hnn : inner ℝ n n = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hwn : inner ℝ w n = b := by rw [real_inner_comm, hb]
  obtain ⟨c, hc⟩ : ∃ c : Pos, c = m - t • n := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Pos, u = w - b • n := ⟨_, rfl⟩
  have hγ : inner ℝ c u = a - t * b := by
    rw [hc, hu]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [← ha, hmn, ← hb, hnn]
    ring
  have hcc : ‖c‖ ^ 2 = 1 - t ^ 2 := by
    rw [hc, norm_sub_sq_real, norm_smul, real_inner_smul_right, hmn, hm, hn]
    simp only [Real.norm_eq_abs, sq_abs, mul_one]
    ring
  have huu : ‖u‖ ^ 2 = ‖w‖ ^ 2 - b ^ 2 := by
    rw [hu, norm_sub_sq_real, real_inner_smul_right, hwn, norm_smul, hn]
    simp only [Real.norm_eq_abs, sq_abs, mul_one]
    ring
  have hcs : (inner ℝ c u) ^ 2 ≤ ‖c‖ ^ 2 * ‖u‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le c u
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    rw [sq]; exact h
  have hA : ‖a • m - b • n‖ ^ 2 = b ^ 2 * (1 - t ^ 2) + (a - t * b) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hm, hn, hmn]
    simp only [Real.norm_eq_abs, sq_abs, mul_one]
    ring
  have hfin : ‖a • m - b • n‖ ^ 2 ≤ (1 - t ^ 2) * ‖w‖ ^ 2 := by
    rw [hA]
    have h1 : (a - t * b) ^ 2 ≤ (1 - t ^ 2) * (‖w‖ ^ 2 - b ^ 2) := by
      rw [← hγ, ← hcc, ← huu]; exact hcs
    nlinarith [h1]
  have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hfin2 : ‖a • m - b • n‖ ^ 2 ≤ 1 - t ^ 2 := by
    refine le_trans hfin ?_
    exact mul_le_of_le_one_right (by linarith) hw2
  calc ‖a • m - b • n‖ = Real.sqrt (‖a • m - b • n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_le_sqrt hfin2

theorem embed_spatial_w {d : ℕ} (P : CoordinateProj d) (ξ : Space (d + 1)) (hξ : ‖ξ‖ ≤ 1) :
    ∃ w : Pos, ‖w‖ ≤ 1 ∧ ∀ z : Pos,
      inner ℝ z w = inner ℝ (spaceTimeVector 0 (projection P z)) ξ := by
  obtain ⟨w, hw⟩ : ∃ w : Pos, w = WithLp.toLp 2 (fun i : Fin 3 => ∑ k : Fin d, if P k = i then ξ k.succ else 0) :=
    ⟨_, rfl⟩
  have hwi : ∀ i : Fin 3, w i = ∑ k : Fin d, if P k = i then ξ k.succ else 0 := by
    intro i; rw [hw]
  have hwP : ∀ k : Fin d, w (P k) = ξ k.succ := by
    intro k
    rw [hwi]
    simp [P.injective.eq_iff]
  have hinner : ∀ z : Pos, inner ℝ z w = ∑ k : Fin d, ξ k.succ * z (P k) := by
    intro z
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    simp only [hwi, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [Finset.sum_ite_eq, mul_comm]
  have hst : ∀ z : Pos, inner ℝ (spaceTimeVector 0 (projection P z)) ξ = ∑ k : Fin d, ξ k.succ * z (P k) := by
    intro z
    unfold spaceTimeVector
    rw [sum_inner, Fin.sum_univ_succ]
    simp [EuclideanSpace.inner_single_left, mul_comm, projection]

  refine ⟨w, ?_, fun z => by rw [hinner z, hst z]⟩
  have hsq : ‖w‖ ^ 2 ≤ 1 := by
    have h1 : ‖w‖ ^ 2 = ∑ k : Fin d, ξ k.succ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner w]
      apply Finset.sum_congr rfl
      intro k _
      rw [hwP k]; ring
    have h2 : ‖ξ‖ ^ 2 = ∑ i : Fin (d + 1), ξ i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ] at h2
    have h3 : 0 ≤ ξ 0 ^ 2 := sq_nonneg _
    have h4 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    linarith
  nlinarith [norm_nonneg w]

/-- (PB1) Vector decomposition (pure): for `n, n'` unit vectors, `u, u'` the spatial coefficient (`g, g'` real gradients components): with
`vec(g, n) := ⟨p, g⟩ • n` where `p = (0,Pn)`:
`‖vec(g',n') - vec(g,n)‖ ≤ |⟨p',g' - ξ'⟩| + |⟨p,g-ξ⟩| + ‖vec(ξ',n') - vec(ξ,n)‖`, and for a common slope `ξ = ξ'`: `‖vec(ξ,n') - vec(ξ,n)‖ ≤ crossNorm n n'`
(`rankOne_sine`: `‖n'⊗n' - n⊗n‖ = sineAngle`; `‖Pᵀξ‖ ≤ 1`).  Stated for the library `excursionVector`-like expression. -/
theorem vec_slope_change {d : ℕ} (P : CoordinateProj d) (ξ : Space (d + 1)) (hξ : ‖ξ‖ ≤ 1) (n n' : Pos)
    (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) :
    ‖(inner ℝ (spaceTimeVector 0 (projection P n')) ξ) • n' - (inner ℝ (spaceTimeVector 0 (projection P n)) ξ) • n‖ ≤
      crossNorm n n' := by
  obtain ⟨w, hw, hwin⟩ := embed_spatial_w P ξ hξ
  rw [← hwin n', ← hwin n]
  exact cross_gen_w n n' w hn hn' hw

theorem spaceTimeVector_sub_w {d : ℕ} (t : ℝ) (x y : Space d) :
    spaceTimeVector t x - spaceTimeVector t y = spaceTimeVector 0 (x - y) := by
  ext k
  unfold spaceTimeVector
  simp only [PiLp.sub_apply, Finset.sum_apply, PiLp.single_apply]
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => simp
  | succ m => simp [Fin.cases_succ]

theorem frameZ_sub_frameZ_w {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin n) (hR : scaledR a H τ i j ≠ 0) :
    frameZ a P H τ b i - frameZ a P H τ b j = scaledR a H τ i j • frameP a P H τ i j := by
  unfold frameZ frameP
  rw [spaceTimeVector_sub_w]
  ext k
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => simp [spaceTimeVector]
  | succ m =>
    simp [spaceTimeVector, Fin.cases_succ, projection, scaledN, relN, scaledR, relR, relX] at hR ⊢
    rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hR), one_mul]

/-- (PB3) Endpoint replacement (D7): for `ξ ∈ supportSlopes φ zG`, `z₀,z₁` the marks `Z_i(τ), Z_j(τ)` at `τ = e.1` or `e.2`, `r = ρ ≥ 1/2`:
`∫₀¹ ‖excursionVector τ b φ i j u - vec(ξ,n)‖ du ≤ (2/ρ)(gap_ξ(z₀) + gap_ξ(z₁))` where `gap` is the Bregman gap `φ z - φ zG - ξ·(z - zG)`
(`chord_slack`; `z₁ - z₀ = ±r (0,Pn)`, `‖n‖ = 1`; `supportGap = Bregman gap` when `zG` is in the ball, `ξ ∈ ∂φ(zG)`). -/
theorem endpoint_gradient_replacement {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ ρ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : scaledR a H τ i j = ρ) (hρ : 1 / 2 ≤ ρ)
    (hn : ‖scaledN a H τ i j‖ = 1) (zG ξ : Space (d + 1)) (hξ : ξ ∈ supportSlopes φ zG) :
    (∫ u in Icc (0 : ℝ) 1, ‖excursionVector a P H τ b φ i j u -
        (inner ℝ (frameP a P H τ i j) ξ) • scaledN a H τ i j‖) ≤
      (2 / ρ) * ((φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG)) +
        (φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG))) := by
  have hρpos : 0 < ρ := by linarith
  have hR : scaledR a H τ i j ≠ 0 := by rw [hij]; exact ne_of_gt hρpos
  have hD := frameZ_sub_frameZ_w a P H τ b i j hR
  rw [hij] at hD
  -- pointwise identity: the integrand is (1/ρ) |⟨z_i - z_j, ∇φ(chord) - ξ⟩|
  have hpt : ∀ u : ℝ, ‖excursionVector a P H τ b φ i j u -
      (inner ℝ (frameP a P H τ i j) ξ) • scaledN a H τ i j‖ =
      (1 / ρ) * |inner ℝ (frameZ a P H τ b i - frameZ a P H τ b j)
        (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) - ξ)| := by
    intro u
    unfold excursionVector
    rw [← sub_smul, ← inner_sub_right, norm_smul, hn, mul_one, Real.norm_eq_abs, hD,
      real_inner_smul_left, abs_mul, abs_of_pos hρpos]
    field_simp
  have hchord := chord_slack φ hφ (frameZ a P H τ b j) (frameZ a P H τ b i) ξ zG hξ
  have hsub : ∀ y, φ zG + inner ℝ ξ (y - zG) ≤ φ y := hξ
  have hS0 : 0 ≤ (φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG)) := by
    linarith [hsub (frameZ a P H τ b i)]
  have hS1 : 0 ≤ (φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG)) := by
    linarith [hsub (frameZ a P H τ b j)]
  rw [setIntegral_congr_fun measurableSet_Icc (fun u _ => hpt u), integral_const_mul]
  have hI := mul_le_mul_of_nonneg_left hchord (le_of_lt (one_div_pos.mpr hρpos))
  have h12 : (1 / ρ) ≤ 2 / ρ := div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hρpos.le
  calc (1 / ρ) * ∫ u in Icc (0:ℝ) 1, |inner ℝ (frameZ a P H τ b i - frameZ a P H τ b j)
        (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) - ξ)|
      ≤ (1 / ρ) * ((φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG)) +
          (φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG))) := hI
    _ ≤ (2 / ρ) * ((φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG)) +
          (φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG))) :=
        mul_le_mul h12 (le_refl _) (by linarith) (div_nonneg (by norm_num) hρpos.le)
    _ = (2 / ρ) * ((φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG)) +
        (φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG))) := by
        rw [add_comm]

/-- (PB5 helper) For unit vectors, `crossNorm` is the sine of the angle: `sqrt(1 - ⟨x,y⟩²)`. -/
theorem crossNorm_unit_sq_w (x y : Pos) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    crossNorm x y = Real.sqrt (1 - (inner ℝ x y) ^ 2) := by
  unfold crossNorm
  rw [hx, hy]
  norm_num

/-- (PB5 helper) Gram inequality for unit vectors: `(⟨u,w⟩ - ⟨u,v⟩⟨v,w⟩)² ≤ (1-⟨u,v⟩²)(1-⟨v,w⟩²)`
(Cauchy–Schwarz on the components orthogonal to `v`). -/
theorem gram_key_w (u v w : Pos) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (inner ℝ u w - inner ℝ u v * inner ℝ v w) ^ 2 ≤
      (1 - (inner ℝ u v) ^ 2) * (1 - (inner ℝ v w) ^ 2) := by
  set a := inner ℝ u v with ha
  set b := inner ℝ v w with hb
  have hvv : inner ℝ v v = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have huu : inner ℝ u u = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hww : inner ℝ w w = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hvu : inner ℝ v u = a := real_inner_comm u v
  have hwv : inner ℝ w v = b := real_inner_comm v w
  have h1 : inner ℝ (u - a • v) (w - b • v) = inner ℝ u w - a * b := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hvv, hvu, hwv]
    ring
  have h2 : inner ℝ (u - a • v) (u - a • v) = 1 - a ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hvv, huu, hvu]
    ring
  have h3 : inner ℝ (w - b • v) (w - b • v) = 1 - b ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hvv, hww, hwv]
    ring
  have := real_inner_mul_inner_self_le (u - a • v) (w - b • v)
  rw [h1, h2, h3] at this
  nlinarith [this]

/-- (PB5 core) Triangle inequality for the sine distance on unit vectors:
`crossNorm u w ≤ crossNorm u v + crossNorm v w`. -/
theorem crossNorm_triangle_unit_w (u v w : Pos) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    crossNorm u w ≤ crossNorm u v + crossNorm v w := by
  rw [crossNorm_unit_sq_w u w hu hw, crossNorm_unit_sq_w u v hu hv, crossNorm_unit_sq_w v w hv hw]
  set a := inner ℝ u v
  set b := inner ℝ v w
  set c := inner ℝ u w
  have ha1 : a ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm u v
    rw [hu, hv] at this
    nlinarith [abs_nonneg a, sq_abs a]
  have hb1 : b ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm v w
    rw [hv, hw] at this
    nlinarith [abs_nonneg b, sq_abs b]
  have hc1 : c ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm u w
    rw [hu, hw] at this
    nlinarith [abs_nonneg c, sq_abs c]
  have hk := gram_key_w u v w hu hv hw
  set p := Real.sqrt (1 - a ^ 2) with hp
  set q := Real.sqrt (1 - b ^ 2) with hq
  have hp2 : p ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hpq : (c - a * b) ^ 2 ≤ (p * q) ^ 2 := by
    rw [mul_pow, hp2, hq2]; exact hk
  have hpq' : |c - a * b| ≤ p * q := by
    nlinarith [sq_abs (c - a * b), abs_nonneg (c - a * b), mul_nonneg hp0 hq0]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [hpq', abs_nonneg (c - a * b), le_abs_self (c - a * b), neg_abs_le (c - a * b), hp2, hq2, hc1]

end RepulsiveChaos
