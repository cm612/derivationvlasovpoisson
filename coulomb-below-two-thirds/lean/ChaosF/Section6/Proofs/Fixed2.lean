module

public import ChaosF.Section6.PredDefs

/-! # Truncations of the Coulomb kernel (`S6.exists_trunc`)

`K₁(y) = (1 - s(2 - 2|y|)) · y/|y|³` (with `s` the smooth transition) is smooth, equal to the Coulomb kernel for `|y| ≥ 1`, and
vanishes for `|y| ≤ 1/2`.  `K_R(x) = R^{-2} K₁(x/R)` is then a truncation at scale `R`; the derivative bounds of `K₁` are
uniform (compactness on a ball and a sphere, and homogeneity of the derivatives of the Coulomb kernel), and scaling transfers them
to `K_R` with constants independent of `R`.  Helper names carry the prefix `tr`.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open ChaosF ChaosF.S6

noncomputable def trT (y : CoulombCutoff.Pos) : CoulombCutoff.Pos := CoulombCutoff.coulombKernel 1 y

lemma trT_eq (y : CoulombCutoff.Pos) : trT y = (‖y‖ ^ 3)⁻¹ • y := by
  simp [trT, CoulombCutoff.coulombKernel]

noncomputable def trW (y : CoulombCutoff.Pos) : ℝ := 1 - Real.smoothTransition (2 - 2 * ‖y‖)

noncomputable def trK1 (y : CoulombCutoff.Pos) : CoulombCutoff.Pos := trW y • trT y

lemma trW_of_le {y : CoulombCutoff.Pos} (h : ‖y‖ ≤ 1 / 2) : trW y = 0 := by
  unfold trW
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma trW_of_ge {y : CoulombCutoff.Pos} (h : 1 ≤ ‖y‖) : trW y = 1 := by
  unfold trW
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma trT_at {y : CoulombCutoff.Pos} (hy : y ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) trT y := by
  have hf : trT = fun z => (‖z‖ ^ 3)⁻¹ • z := funext trT_eq
  rw [hf]
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : CoulombCutoff.Pos => ‖z‖) y := contDiffAt_norm ℝ hy
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.2 hy))).smul contDiffAt_id

lemma trT_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) trT {y | y ≠ 0} :=
  fun y hy => (trT_at hy).contDiffWithinAt

lemma trK1_contDiff : ContDiff ℝ (⊤ : ℕ∞) trK1 := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < 1 / 2
  · have hev : trK1 =ᶠ[𝓝 y] fun _ => (0 : CoulombCutoff.Pos) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      have hz' : ‖z‖ ≤ 1 / 2 := le_of_lt hz
      simp only [trK1, trW_of_le hz', zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push_neg at hy
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy
      norm_num at hy
    have hW : ContDiffAt ℝ (⊤ : ℕ∞) trW y :=
      contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp y
        (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm ℝ hy0))))
    exact hW.smul (trT_at hy0)

/-- Homogeneity of the Coulomb kernel: `K(t w) = t^{-2} K(w)`. -/
lemma trT_smul (t : ℝ) (ht : 0 < t) (w : CoulombCutoff.Pos) (hw : w ≠ 0) :
    trT (t • w) = (t ^ 2)⁻¹ • trT w := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [trT_eq, trT_eq, norm_smul, Real.norm_of_nonneg ht.le]
  simp only [smul_smul]
  congr 1
  field_simp

lemma tr_pow_nat (x : ℝ) (hx : 0 < x) (j : ℕ) : x ^ (-(2 + (j : ℝ))) = (x ^ (2 + j))⁻¹ := by
  rw [Real.rpow_neg hx.le, show (2 + (j : ℝ)) = ((2 + j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- Derivatives of the Coulomb kernel are homogeneous: `‖D^j K(t w)‖ = t^{-2-j} ‖D^j K(w)‖`. -/
lemma trT_iter_hom (j : ℕ) (t : ℝ) (ht : 0 < t) (z : CoulombCutoff.Pos) (hz : z ≠ 0) :
    ‖iteratedFDeriv ℝ j trT (t • z)‖ = (t ^ (2 + j))⁻¹ * ‖iteratedFDeriv ℝ j trT z‖ := by
  set U : Set CoulombCutoff.Pos := {y | y ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne
  set g : CoulombCutoff.Pos →L[ℝ] CoulombCutoff.Pos := t • ContinuousLinearMap.id ℝ CoulombCutoff.Pos with hg
  have hgx : ∀ x, g x = t • x := fun x => by simp [hg]
  have hpre : g ⁻¹' U = U := by
    ext x
    simp [hUdef, hgx, ht.ne']
  have hzU : z ∈ U := hz
  have hgzU : g z ∈ U := by
    show g z ≠ 0
    rw [hgx]
    exact smul_ne_zero ht.ne' hz
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) trT U := trT_contDiffOn
  have hcomp := g.iteratedFDerivWithin_comp_right hsm hU.uniqueDiffOn
    (by rw [hpre]; exact hU.uniqueDiffOn) hgzU (i := j) (hi := by simp)
  rw [hpre] at hcomp
  have hEq : EqOn (trT ∘ g) (fun w => (t ^ 2)⁻¹ • trT w) U := by
    intro w hw
    simp only [Function.comp_apply, hgx]
    exact trT_smul t ht w hw
  have h2 : iteratedFDerivWithin ℝ j (trT ∘ g) U z =
      iteratedFDerivWithin ℝ j (fun w => (t ^ 2)⁻¹ • trT w) U z :=
    iteratedFDerivWithin_congr hEq hzU j
  have h3 : iteratedFDerivWithin ℝ j (fun w => (t ^ 2)⁻¹ • trT w) U z =
      (t ^ 2)⁻¹ • iteratedFDerivWithin ℝ j trT U z := by
    rw [show (fun w => (t ^ 2)⁻¹ • trT w) = ((t ^ 2)⁻¹ • trT) from rfl]
    exact iteratedFDerivWithin_const_smul_apply ((hsm z hzU).of_le (by exact_mod_cast le_top)) hU.uniqueDiffOn hzU
  have key : (iteratedFDerivWithin ℝ j trT U (g z)).compContinuousLinearMap (fun _ => g) =
      (t ^ 2)⁻¹ • iteratedFDerivWithin ℝ j trT U z := by
    rw [← hcomp, h2, h3]
  have hA := key
  rw [iteratedFDerivWithin_of_isOpen j hU hgzU, iteratedFDerivWithin_of_isOpen j hU hzU, hgx z] at hA
  set N := iteratedFDeriv ℝ j trT (t • z) with hN
  set M := iteratedFDeriv ℝ j trT z with hM
  have hsc : ∀ v : Fin j → CoulombCutoff.Pos, N.compContinuousLinearMap (fun _ => g) v = t ^ j • N v := by
    intro v
    have hmap := ContinuousMultilinearMap.map_smul_univ N (fun _ : Fin j => t) v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hgx]
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hmap
  have hNeq : N = ((t ^ 2)⁻¹ * (t ^ j)⁻¹) • M := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    have h := congrArg (fun F => F v) hA
    simp only [hsc, smul_apply] at h
    calc N v = (t ^ j)⁻¹ • (t ^ j • N v) := by
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero j ht.ne'), one_smul]
      _ = (t ^ j)⁻¹ • ((t ^ 2)⁻¹ • M v) := by rw [h]
      _ = ((t ^ 2)⁻¹ * (t ^ j)⁻¹) • M v := by rw [smul_smul, mul_comm]
  rw [hNeq, norm_smul, Real.norm_of_nonneg (by positivity), pow_add, mul_inv]

lemma trK1_ev_trT (j : ℕ) {z : CoulombCutoff.Pos} (hz : 1 < ‖z‖) :
    iteratedFDeriv ℝ j trK1 z = iteratedFDeriv ℝ j trT z := by
  have hev : trK1 =ᶠ[𝓝 z] trT := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    have hw' : 1 ≤ ‖w‖ := le_of_lt (show 1 < ‖w‖ from hw)
    simp only [trK1, trW_of_ge hw', one_smul]
  exact (EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds

/-- Uniform derivative bounds of `K₁`. -/
lemma trK1_bound : ∃ B : ℕ → ℝ, ∀ (j : ℕ) (y : CoulombCutoff.Pos),
    ‖iteratedFDeriv ℝ j trK1 y‖ ≤ B j * ((1 + ‖y‖) ^ (2 + j))⁻¹ := by
  have hball : ∀ j : ℕ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : CoulombCutoff.Pos) 2,
      ‖iteratedFDeriv ℝ j trK1 y‖ ≤ M := fun j =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (ContDiff.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top) trK1_contDiff).continuousOn
  have hsph : ∀ j : ℕ, ∃ C : ℝ, ∀ u ∈ Metric.sphere (0 : CoulombCutoff.Pos) 2,
      ‖iteratedFDeriv ℝ j trK1 u‖ ≤ C := fun j =>
    (isCompact_sphere _ _).exists_bound_of_continuousOn
      (ContDiff.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top) trK1_contDiff).continuousOn
  choose M hM using hball
  choose C hC using hsph
  refine ⟨fun j => max (max (M j) (C j)) 0 * 3 ^ (2 + j), fun j y => ?_⟩
  set K : ℝ := max (max (M j) (C j)) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKM : M j ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKC : C j ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  set s := ‖y‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have h3 : (0 : ℝ) < (1 + s) ^ (2 + j) := by positivity
  rcases le_total s 2 with h2 | h2
  · have hy : y ∈ Metric.closedBall (0 : CoulombCutoff.Pos) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h2
    have hbound : ‖iteratedFDeriv ℝ j trK1 y‖ ≤ K := le_trans (hM j y hy) hKM
    have hpow : (1 + s) ^ (2 + j) ≤ (3 : ℝ) ^ (2 + j) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hfac : 1 ≤ (3 : ℝ) ^ (2 + j) * ((1 + s) ^ (2 + j))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h3]
      linarith
    calc ‖iteratedFDeriv ℝ j trK1 y‖ ≤ K := hbound
      _ ≤ K * ((3 : ℝ) ^ (2 + j) * ((1 + s) ^ (2 + j))⁻¹) := le_mul_of_one_le_right hK0 hfac
      _ = K * 3 ^ (2 + j) * ((1 + s) ^ (2 + j))⁻¹ := by ring
  · have hs1 : 1 < s := by linarith
    have hspos : 0 < s := by linarith
    set u : CoulombCutoff.Pos := (2 / s) • y with hu
    have hu_norm : ‖u‖ = 2 := by
      rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), ← hs]
      field_simp
    have hu_sph : u ∈ Metric.sphere (0 : CoulombCutoff.Pos) 2 := by
      rw [mem_sphere_zero_iff_norm]
      exact hu_norm
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu_norm
      norm_num at hu_norm
    have hy_eq : y = (s / 2) • u := by
      rw [hu, smul_smul]
      have : s / 2 * (2 / s) = 1 := by field_simp
      rw [this, one_smul]
    have hu_ev : iteratedFDeriv ℝ j trK1 u = iteratedFDeriv ℝ j trT u :=
      trK1_ev_trT j (by rw [hu_norm]; norm_num)
    have hom := trT_iter_hom j (s / 2) (by positivity) u hu0
    have hyD : ‖iteratedFDeriv ℝ j trK1 y‖ = ((s / 2) ^ (2 + j))⁻¹ * ‖iteratedFDeriv ℝ j trK1 u‖ := by
      rw [trK1_ev_trT j (show 1 < ‖y‖ by linarith), hu_ev, hy_eq, hom]
    have hsU : ‖iteratedFDeriv ℝ j trK1 u‖ ≤ K := le_trans (hC j u hu_sph) hKC
    have hn : (0 : ℝ) < (s / 2) ^ (2 + j) := by positivity
    have hA' : (1 + s) ^ (2 + j) ≤ 3 ^ (2 + j) * (s / 2) ^ (2 + j) := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hB : ((s / 2) ^ (2 + j))⁻¹ ≤ 3 ^ (2 + j) * ((1 + s) ^ (2 + j))⁻¹ := by
      rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hn h3]
      linarith
    rw [hyD]
    calc ((s / 2) ^ (2 + j))⁻¹ * ‖iteratedFDeriv ℝ j trK1 u‖
        ≤ ((s / 2) ^ (2 + j))⁻¹ * K := mul_le_mul_of_nonneg_left hsU (by positivity)
      _ ≤ (3 ^ (2 + j) * ((1 + s) ^ (2 + j))⁻¹) * K := mul_le_mul_of_nonneg_right hB hK0
      _ = K * 3 ^ (2 + j) * ((1 + s) ^ (2 + j))⁻¹ := by ring

/-- The scaled kernel `K_R(x) = R^{-2} K₁(x/R)`. -/
noncomputable def trKR (R : ℝ) (x : CoulombCutoff.Pos) : CoulombCutoff.Pos := (R ^ 2)⁻¹ • trK1 ((R⁻¹) • x)

lemma tr_norm_scale (R : ℝ) (hR : 0 < R) (x : CoulombCutoff.Pos) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]

lemma tr_scale_alg (R s B : ℝ) (j : ℕ) (hR : 0 < R) (hs : 0 ≤ s) :
    (R ^ 2)⁻¹ * ((R⁻¹) ^ j * (B * ((1 + s / R) ^ (2 + j))⁻¹)) = B * ((R + s) ^ (2 + j))⁻¹ := by
  have hR0 : R ≠ 0 := hR.ne'
  have h1 : R + s = R * (1 + s / R) := by field_simp
  rw [h1, mul_pow, mul_inv, pow_add R 2 j, mul_inv, show ((R : ℝ) ^ j)⁻¹ = (R⁻¹) ^ j from (inv_pow R j).symm]
  ring

lemma tr_scale_smooth (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : CoulombCutoff.Pos => (R⁻¹) • x) :=
  contDiff_id.const_smul _

lemma trKR_smooth (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trKR R) :=
  (trK1_contDiff.comp (tr_scale_smooth R)).const_smul ((R ^ 2)⁻¹)

lemma trKR_radial (R : ℝ) (hR : 0 < R) (x : CoulombCutoff.Pos) :
    trKR R x = ((fun r : ℝ => (1 - Real.smoothTransition (2 - 2 * (r / R))) * (r ^ 3)⁻¹) ‖x‖) • x := by
  by_cases hx : x = 0
  · subst hx
    simp [trKR, trK1, trT_eq]
  · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hR0 : R ≠ 0 := hR.ne'
    have hn := tr_norm_scale R hR x
    simp only [trKR, trK1, trW, trT_eq, hn, smul_smul]
    congr 1
    field_simp

lemma trKR_outside (R : ℝ) (hR : 0 < R) (x : CoulombCutoff.Pos) (hx : R ≤ ‖x‖) :
    trKR R x = CoulombCutoff.coulombKernel 1 x := by
  have hn := tr_norm_scale R hR x
  have hge : 1 ≤ ‖R⁻¹ • x‖ := by
    rw [hn, le_div_iff₀ hR]
    linarith
  have hx0 : ‖x‖ ≠ 0 := by
    intro h
    rw [h] at hx
    linarith
  have hR0 : R ≠ 0 := hR.ne'
  show (R ^ 2)⁻¹ • trK1 (R⁻¹ • x) = trT x
  simp only [trK1, trW_of_ge hge, one_smul, trT_eq, hn, smul_smul]
  congr 1
  field_simp

lemma trKR_bounds (B : ℕ → ℝ)
    (hB : ∀ (j : ℕ) (y : CoulombCutoff.Pos), ‖iteratedFDeriv ℝ j trK1 y‖ ≤ B j * ((1 + ‖y‖) ^ (2 + j))⁻¹)
    (R : ℝ) (hR : 0 < R) (j : ℕ) (x : CoulombCutoff.Pos) :
    ‖iteratedFDeriv ℝ j (trKR R) x‖ ≤ B j * (R + ‖x‖) ^ (-(2 + (j : ℝ))) := by
  have hn := tr_norm_scale R hR x
  have hdiff : iteratedFDeriv ℝ j (trKR R) x =
      (R ^ 2)⁻¹ • ((R⁻¹) ^ j • iteratedFDeriv ℝ j trK1 ((R⁻¹) • x)) := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : CoulombCutoff.Pos => trK1 ((R⁻¹) • x)) :=
      trK1_contDiff.comp (tr_scale_smooth R)
    have h1 : iteratedFDeriv ℝ j (fun x => (R ^ 2)⁻¹ • trK1 ((R⁻¹) • x)) x =
        (R ^ 2)⁻¹ • iteratedFDeriv ℝ j (fun x => trK1 ((R⁻¹) • x)) x :=
      iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by exact_mod_cast le_top))
    have h2 : iteratedFDeriv ℝ j (fun x => trK1 ((R⁻¹) • x)) =
        fun x => (R⁻¹) ^ j • iteratedFDeriv ℝ j trK1 ((R⁻¹) • x) :=
      iteratedFDeriv_comp_const_smul (R⁻¹) (trK1_contDiff.of_le (by exact_mod_cast le_top))
    show iteratedFDeriv ℝ j (fun x => (R ^ 2)⁻¹ • trK1 ((R⁻¹) • x)) x = _
    rw [h1, h2]
  rw [hdiff, norm_smul, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ R ^ 2),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ R⁻¹), tr_pow_nat (R + ‖x‖) (by positivity) j]
  have hD := hB j ((R⁻¹) • x)
  rw [hn] at hD
  calc (R ^ 2)⁻¹ * ((R⁻¹) ^ j * ‖iteratedFDeriv ℝ j trK1 ((R⁻¹) • x)‖)
      ≤ (R ^ 2)⁻¹ * ((R⁻¹) ^ j * (B j * ((1 + ‖x‖ / R) ^ (2 + j))⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)
    _ = B j * ((R + ‖x‖) ^ (2 + j))⁻¹ := tr_scale_alg R ‖x‖ (B j) j hR (norm_nonneg x)

lemma trKR_isTrunc (B : ℕ → ℝ)
    (hB : ∀ (j : ℕ) (y : CoulombCutoff.Pos), ‖iteratedFDeriv ℝ j trK1 y‖ ≤ B j * ((1 + ‖y‖) ^ (2 + j))⁻¹)
    (R : ℝ) (hR : 0 < R) : ChaosF.S6.IsTrunc B R (trKR R) where
  smooth := trKR_smooth R
  radial := ⟨fun r : ℝ => (1 - Real.smoothTransition (2 - 2 * (r / R))) * (r ^ 3)⁻¹, fun x => trKR_radial R hR x⟩
  outside := fun x hx => trKR_outside R hR x hx
  bounds := fun j x => trKR_bounds B hB R hR j x

theorem exists_trunc_proof : ∃ B : ℕ → ℝ, ∀ R : ℝ, 0 < R → ∃ KR : Pos → Pos, IsTrunc B R KR := by
  obtain ⟨B, hB⟩ := trK1_bound
  exact ⟨B, fun R hR => ⟨trKR R, trKR_isTrunc B hB R hR⟩⟩

end ChaosF.Proofs
