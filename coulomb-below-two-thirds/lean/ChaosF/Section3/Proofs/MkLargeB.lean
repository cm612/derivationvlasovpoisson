module

public import ChaosF.Section3.Proofs.VelC1

/-! # Part F, Section 3: the large-centre estimates, one spatial-velocity bump (FILE MkLargeB, prefix `mkl_`)

For a spatial scale `Λ`, a speed scale `U`, a centre `(y, w)` and a path `(x(u), v(u))` with `x' = v`, `v' = a`, the bump
`mkl_b Λ U y w u z = ψ(Λ⁻¹ (z.1 - u z.2 - y)) ψ(U⁻¹ (z.2 - w))` (one term of `Work.bumps` with `ℓ = Λ/2`) satisfies
the balance `mkl_ftc` along the flow, whose integrand `mkl_G` is bounded by `2L/U |a|` for `0 ≤ u ≤ Λ/U` (`mkl_G_le`).
The spatial part of the time derivative cancels: `d/du (x - u v) = -u a`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The spatial-velocity bump `ψ(Λ⁻¹ (z.1 - u z.2 - y)) ψ(U⁻¹ (z.2 - w))`. -/
noncomputable def mkl_b (Λ U : ℝ) (y w : Pos) (u : ℝ) (z : Phase) : ℝ :=
  vlc_psi (Λ⁻¹ • (z.1 - u • z.2 - y)) * vlc_psi (U⁻¹ • (z.2 - w))

/-- The bump takes values in `[0, 1]`. -/
lemma mkl_b_range (Λ U : ℝ) (y w : Pos) (u : ℝ) (z : Phase) : 0 ≤ mkl_b Λ U y w u z ∧ mkl_b Λ U y w u z ≤ 1 := by
  unfold mkl_b
  obtain ⟨h1, h2⟩ := vlc_psi_range (Λ⁻¹ • (z.1 - u • z.2 - y))
  obtain ⟨h3, h4⟩ := vlc_psi_range (U⁻¹ • (z.2 - w))
  exact ⟨mul_nonneg h1 h3, mul_le_one₀ h2 h3 h4⟩

/-- The bump is `1` when both arguments lie in the balls of radius `5`. -/
lemma mkl_b_one {Λ U : ℝ} (hΛ : 0 < Λ) (hU : 0 < U) {y w : Pos} {u : ℝ} {z : Phase}
    (h1 : ‖z.1 - u • z.2 - y‖ ≤ 5 * Λ) (h2 : ‖z.2 - w‖ ≤ 5 * U) : mkl_b Λ U y w u z = 1 := by
  unfold mkl_b
  have e1 : ‖Λ⁻¹ • (z.1 - u • z.2 - y)‖ ≤ 5 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le), inv_mul_le_iff₀ hΛ]
    linarith
  have e2 : ‖U⁻¹ • (z.2 - w)‖ ≤ 5 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hU.le), inv_mul_le_iff₀ hU]
    linarith
  rw [vlc_psi_one e1, vlc_psi_one e2, mul_one]

/-- The bump vanishes when the spatial argument is at least `10 Λ` away. -/
lemma mkl_b_zero_spatial {Λ U : ℝ} (hΛ : 0 < Λ) {y w : Pos} {u : ℝ} {z : Phase}
    (h1 : 10 * Λ ≤ ‖z.1 - u • z.2 - y‖) : mkl_b Λ U y w u z = 0 := by
  unfold mkl_b
  have e1 : 10 ≤ ‖Λ⁻¹ • (z.1 - u • z.2 - y)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le), le_inv_mul_iff₀ hΛ]
    linarith
  rw [vlc_psi_zero e1, zero_mul]

/-- The velocity part of the bump gradient, `G u`: the derivative of `u ↦ mkl_b Λ U y w u (x u, v u)` along the flow,
which is `mkl_G Λ U y w x v a u`. -/
noncomputable def mkl_G (Λ U : ℝ) (y w : Pos) (x v a : ℝ → Pos) (u : ℝ) : ℝ :=
  fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (-(u • a u))) * vlc_psi (U⁻¹ • (v u - w)) +
    vlc_psi (Λ⁻¹ • (x u - u • v u - y)) * fderiv ℝ vlc_psi (U⁻¹ • (v u - w)) (U⁻¹ • a u)

/-- The balance along the flow: `mkl_b` at the two ends differs by the integral of `mkl_G`. The path has
`x' = v` and `v' = a` on `[0, T]`, `ψ` is the bump of `vlc_psi`. -/
lemma mkl_ftc (Λ U : ℝ) (y w : Pos) (x v a : ℝ → Pos) (T p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ T)
    (hx : ∀ u ∈ Icc 0 T, HasDerivWithinAt x (v u) (Icc 0 T) u)
    (hv : ∀ u ∈ Icc 0 T, HasDerivWithinAt v (a u) (Icc 0 T) u) (hac : ContinuousOn a (Icc 0 T)) :
    mkl_b Λ U y w q (x q, v q) - mkl_b Λ U y w p (x p, v p) = ∫ u in p..q, mkl_G Λ U y w x v a u := by
  have hxc : ContinuousOn x (Icc 0 T) := fun u hu => (hx u hu).continuousWithinAt
  have hvc : ContinuousOn v (Icc 0 T) := fun u hu => (hv u hu).continuousWithinAt
  have hsub : ∀ s ∈ Icc p q, s ∈ Icc 0 T := fun s hs => ⟨hp.trans hs.1, hs.2.trans hq⟩
  have hsm : ContinuousOn (fun u => u • v u) (Icc 0 T) := continuousOn_id.smul hvc
  have hg1c : ContinuousOn (fun u => Λ⁻¹ • (x u - u • v u - y)) (Icc 0 T) :=
    ((hxc.sub hsm).sub continuousOn_const).const_smul Λ⁻¹
  have hg2c : ContinuousOn (fun u => U⁻¹ • (v u - w)) (Icc 0 T) :=
    (hvc.sub continuousOn_const).const_smul U⁻¹
  have hd1 : ContinuousOn (fun u => fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y))) (Icc 0 T) :=
    (vlc_psi_contDiff.continuous_fderiv (by simp)).comp_continuousOn hg1c
  have hd2 : ContinuousOn (fun u => fderiv ℝ vlc_psi (U⁻¹ • (v u - w))) (Icc 0 T) :=
    (vlc_psi_contDiff.continuous_fderiv (by simp)).comp_continuousOn hg2c
  have p1 : ContinuousOn (fun u => vlc_psi (Λ⁻¹ • (x u - u • v u - y))) (Icc 0 T) :=
    vlc_psi_contDiff.continuous.comp_continuousOn hg1c
  have p2 : ContinuousOn (fun u => vlc_psi (U⁻¹ • (v u - w))) (Icc 0 T) :=
    vlc_psi_contDiff.continuous.comp_continuousOn hg2c
  have hsa : ContinuousOn (fun u => u • a u) (Icc 0 T) := continuousOn_id.smul hac
  have hua : ContinuousOn (fun u => U⁻¹ • a u) (Icc 0 T) := hac.const_smul U⁻¹
  have hla : ContinuousOn (fun u => Λ⁻¹ • (-(u • a u))) (Icc 0 T) := hsa.neg.const_smul Λ⁻¹
  have hGc : ContinuousOn (mkl_G Λ U y w x v a) (Icc 0 T) := by
    have t1 : ContinuousOn (fun u => fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (-(u • a u)))) (Icc 0 T) :=
      hd1.clm_apply hla
    have t2 : ContinuousOn (fun u => fderiv ℝ vlc_psi (U⁻¹ • (v u - w)) (U⁻¹ • a u)) (Icc 0 T) :=
      hd2.clm_apply hua
    exact (t1.mul p2).add (p1.mul t2)
  -- the derivative of the product at an interior point
  have hderiv : ∀ u ∈ Ioo p q, HasDerivAt (fun s => mkl_b Λ U y w s (x s, v s)) (mkl_G Λ U y w x v a u) u := by
    intro u hu
    have hI : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds (lt_of_le_of_lt hp hu.1) (lt_of_lt_of_le hu.2 hq)
    have hxa : HasDerivAt x (v u) u := (hx u (hsub u (Ioo_subset_Icc_self hu))).hasDerivAt hI
    have hva : HasDerivAt v (a u) u := (hv u (hsub u (Ioo_subset_Icc_self hu))).hasDerivAt hI
    have hut : HasDerivAt (fun s => s • v s) (u • a u + (1 : ℝ) • v u) u := (hasDerivAt_id' u).smul hva
    have hg1 : HasDerivAt (fun s => Λ⁻¹ • (x s - s • v s - y)) (Λ⁻¹ • (v u - (u • a u + (1 : ℝ) • v u))) u :=
      (((hxa.sub hut).sub_const y)).const_smul Λ⁻¹
    have hg2 : HasDerivAt (fun s => U⁻¹ • (v s - w)) (U⁻¹ • a u) u := (hva.sub_const w).const_smul U⁻¹
    have hp1 : HasDerivAt (fun s => vlc_psi (Λ⁻¹ • (x s - s • v s - y)))
        (fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (v u - (u • a u + (1 : ℝ) • v u)))) u :=
      ((vlc_psi_contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u hg1
    have hp2 : HasDerivAt (fun s => vlc_psi (U⁻¹ • (v s - w)))
        (fderiv ℝ vlc_psi (U⁻¹ • (v u - w)) (U⁻¹ • a u)) u :=
      ((vlc_psi_contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u hg2
    have hm := hp1.mul hp2
    have hsimp : (fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (v u - (u • a u + (1 : ℝ) • v u)))) =
        fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (-(u • a u))) := by
      congr 1
      congr 1
      simp
    rw [hsimp] at hm
    exact hm
  have hfc : ContinuousOn (fun s => mkl_b Λ U y w s (x s, v s)) (Icc 0 T) := p1.mul p2
  have hint : IntervalIntegrable (mkl_G Λ U y w x v a) volume p q :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hpq]; exact hGc.mono fun s hs => hsub s hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hfc.mono fun s hs => hsub s hs)
    (fun u hu => hderiv u hu) hint]

/-- The operator norm bound of the derivative of the bump. -/
lemma mkl_fderiv_le {L : ℝ} (hL : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L) (x w : Pos) :
    ‖fderiv ℝ vlc_psi x w‖ ≤ L * ‖w‖ :=
  ((fderiv ℝ vlc_psi x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg w))

/-- An elementary estimate for a sum of two products, one factor of each pair in `[0, 1]`. -/
lemma mkl_abs_bound {A B C D M : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hC1 : C ≤ 1) (hC0 : 0 ≤ C)
    (hA : |A| ≤ M) (hD : |D| ≤ M) (hM : 0 ≤ M) : |A * B + C * D| ≤ 2 * M := by
  calc |A * B + C * D| ≤ |A * B| + |C * D| := abs_add_le _ _
    _ = |A| * B + C * |D| := by rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_nonneg hC0]
    _ ≤ M * 1 + 1 * M := add_le_add (mul_le_mul hA hB1 hB0 hM) (mul_le_mul hC1 hD (abs_nonneg _) zero_le_one)
    _ = 2 * M := by ring

/-- The integrand of the balance is at most `2 L / U` times the acceleration, for `0 ≤ u ≤ Λ / U`. -/
lemma mkl_G_le {L Λ U : ℝ} (hL : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L) (hΛ : 0 < Λ) (hU : 0 < U)
    (y w : Pos) (x v a : ℝ → Pos) {u : ℝ} (hu0 : 0 ≤ u) (huΛ : u ≤ Λ / U) :
    |mkl_G Λ U y w x v a u| ≤ 2 * L / U * ‖a u‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hk : Λ⁻¹ * u ≤ U⁻¹ := by
    have e : Λ⁻¹ * u ≤ Λ⁻¹ * (Λ / U) := mul_le_mul_of_nonneg_left huΛ (inv_nonneg.mpr hΛ.le)
    rwa [show Λ⁻¹ * (Λ / U) = U⁻¹ by field_simp] at e
  have hn1 : ‖Λ⁻¹ • (-(u • a u))‖ = Λ⁻¹ * (u * ‖a u‖) := by
    rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg hu0, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)]
  have hn2 : ‖U⁻¹ • a u‖ = U⁻¹ * ‖a u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hU.le)]
  have hM : 0 ≤ L * (U⁻¹ * ‖a u‖) := mul_nonneg hL0 (mul_nonneg (inv_nonneg.mpr hU.le) (norm_nonneg _))
  have hA : |fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (-(u • a u)))| ≤ L * (U⁻¹ * ‖a u‖) := by
    have h := mkl_fderiv_le hL (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (-(u • a u)))
    rw [hn1] at h
    rw [← Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rw [show Λ⁻¹ * (u * ‖a u‖) = (Λ⁻¹ * u) * ‖a u‖ by ring]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hD : |fderiv ℝ vlc_psi (U⁻¹ • (v u - w)) (U⁻¹ • a u)| ≤ L * (U⁻¹ * ‖a u‖) := by
    have h := mkl_fderiv_le hL (U⁻¹ • (v u - w)) (U⁻¹ • a u)
    rw [hn2] at h
    rw [← Real.norm_eq_abs]
    exact h
  obtain ⟨hB0, hB1⟩ := vlc_psi_range (U⁻¹ • (v u - w))
  obtain ⟨hC0, hC1⟩ := vlc_psi_range (Λ⁻¹ • (x u - u • v u - y))
  rw [show 2 * L / U * ‖a u‖ = 2 * (L * (U⁻¹ * ‖a u‖)) by ring]
  exact mkl_abs_bound hB0 hB1 hC1 hC0 hA hD hM

end ChaosF.Proofs
