module

public import ChaosF.Final.Proofs.ThpTail

/-! # Job T3: composition `F = g ∘ ψ` with a characteristic `ψ` and tail bounds on `g`.

Replaces the logarithmic lemmas `log_vpSolution_holder`, `fderiv_log_vpSolution_holder` of Part A.
All constants are explicit; the weight is `w z = exp (-(c ‖z.2‖))`. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Metric

theorem thp_exp_shift {c d : ℝ} (hc : 0 ≤ c) {p q : Phase} (h : ‖p.2 - q.2‖ ≤ d) :
    Real.exp (-(c * ‖p.2‖)) ≤ Real.exp (c * d) * Real.exp (-(c * ‖q.2‖)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : ‖q.2‖ - ‖p.2‖ ≤ ‖p.2 - q.2‖ := by
    linarith [norm_sub_norm_le q.2 p.2, norm_sub_rev q.2 p.2]
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h) hc]

theorem thp_snd_le (ξ p : Phase) : ‖ξ.2 - p.2‖ ≤ ‖ξ - p‖ := by
  have := norm_snd_le (ξ - p)
  simpa using this

theorem thp_comp_fderiv {g : Phase → ℝ} {Ψ : Phase → Phase} (hg : ContDiff ℝ 2 g)
    (hψ : Differentiable ℝ Ψ) (z : Phase) :
    fderiv ℝ (fun z => g (Ψ z)) z = (fderiv ℝ g (Ψ z)).comp (fderiv ℝ Ψ z) :=
  fderiv_comp z (hg.differentiable (by norm_num) (Ψ z)) (hψ z)

/-- Pointwise gradient bound of `g ∘ Ψ`. -/
theorem thp_comp_grad_le {c A G P K1 : ℝ} {g : Phase → ℝ} {Ψ : Phase → Phase}
    (hg : TheTail c A G g) (hΨ : Differentiable ℝ Ψ) (hdisp : ∀ z, ‖(Ψ z).2 - z.2‖ ≤ P)
    (hK1 : ∀ z, ‖fderiv ℝ Ψ z‖ ≤ K1) (hG0 : 0 ≤ G) (z : Phase) :
    ‖fderiv ℝ (fun z => g (Ψ z)) z‖ ≤ (G * K1 * Real.exp (c * P)) * Real.exp (-(c * ‖z.2‖)) := by
  rw [thp_comp_fderiv hg.contDiff hΨ z]
  have hc : 0 ≤ c := hg.c_pos.le
  have h1 : ‖(fderiv ℝ g (Ψ z)).comp (fderiv ℝ Ψ z)‖ ≤
      (G * Real.exp (-(c * ‖(Ψ z).2‖))) * K1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg.grad_le (Ψ z)) (hK1 z) (norm_nonneg _)
        (mul_nonneg hG0 (Real.exp_pos _).le))
  have h2 := thp_exp_shift hc (hdisp z)
  calc _ ≤ (G * Real.exp (-(c * ‖(Ψ z).2‖))) * K1 := h1
    _ ≤ (G * (Real.exp (c * P) * Real.exp (-(c * ‖z.2‖)))) * K1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hG0) (le_trans (norm_nonneg _) (hK1 z))
    _ = _ := by ring

/-- Weighted Hölder bound for `g ∘ Ψ` (mean value on the ball of radius `Cφ` about `Ψ z`). -/
theorem thp_comp_holder {c A G P Cφ α : ℝ} {g : Phase → ℝ} {Ψ : Phase → Phase}
    (hg : TheTail c A G g) (hα : 0 < α) (hCφ : 0 ≤ Cφ) (hdisp : ∀ z, ‖(Ψ z).2 - z.2‖ ≤ P)
    (hH : ∀ z z', ‖z - z'‖ ≤ 1 → ‖Ψ z - Ψ z'‖ ≤ Cφ * ‖z - z'‖ ^ α) (hG0 : 0 ≤ G) (z z' : Phase)
    (hzz : ‖z - z'‖ ≤ 1) :
    |g (Ψ z) - g (Ψ z')| ≤
      (G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ) * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ ^ α := by
  have hc : 0 ≤ c := hg.c_pos.le
  set K0 := G * Real.exp (c * Cφ) * Real.exp (c * P) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hr1 : ‖z - z'‖ ^ α ≤ 1 := Real.rpow_le_one (norm_nonneg _) hzz hα.le
  have hr0 : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hd : ‖Ψ z' - Ψ z‖ ≤ Cφ := by
    rw [norm_sub_rev]; exact (hH z z' hzz).trans (by nlinarith)
  have hmv : ‖g (Ψ z') - g (Ψ z)‖ ≤ (K0 * Real.exp (-(c * ‖z.2‖))) * ‖Ψ z' - Ψ z‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := closedBall (Ψ z) Cφ)
      (fun ξ _ => (hg.contDiff.differentiable (by norm_num)) ξ)
      (fun ξ hξ => ?_) (convex_closedBall _ _) (mem_closedBall_self hCφ)
      (by rw [mem_closedBall, dist_eq_norm]; exact hd)
    have hξ' : ‖ξ - Ψ z‖ ≤ Cφ := by simpa [dist_eq_norm] using hξ
    have h1 := thp_exp_shift hc (d := Cφ) (p := ξ) (q := Ψ z) ((thp_snd_le ξ (Ψ z)).trans hξ')
    have h2 := thp_exp_shift hc (d := P) (p := Ψ z) (q := z) (hdisp z)
    calc ‖fderiv ℝ g ξ‖ ≤ G * Real.exp (-(c * ‖ξ.2‖)) := hg.grad_le ξ
      _ ≤ G * (Real.exp (c * Cφ) * Real.exp (-(c * ‖(Ψ z).2‖))) :=
          mul_le_mul_of_nonneg_left h1 hG0
      _ ≤ G * (Real.exp (c * Cφ) * (Real.exp (c * P) * Real.exp (-(c * ‖z.2‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hG0
      _ = K0 * Real.exp (-(c * ‖z.2‖)) := by rw [hK0]; ring
  have hfin : |g (Ψ z) - g (Ψ z')| = ‖g (Ψ z') - g (Ψ z)‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm]
  rw [hfin]
  calc ‖g (Ψ z') - g (Ψ z)‖ ≤ (K0 * Real.exp (-(c * ‖z.2‖))) * ‖Ψ z' - Ψ z‖ := hmv
    _ ≤ (K0 * Real.exp (-(c * ‖z.2‖))) * (Cφ * ‖z - z'‖ ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [norm_sub_rev]; exact hH z z' hzz
    _ = (G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ) * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ ^ α := by
        rw [hK0]; ring

/-- Mean value bound for the differences of `fderiv g` near `p`. -/
theorem thp_comp_hess_diff {c A G P Cφ : ℝ} {g : Phase → ℝ} (hg : TheTail c A G g)
    (hCφ : 0 ≤ Cφ) (hG0 : 0 ≤ G) (p z ζ : Phase) (hpz : ‖p.2 - z.2‖ ≤ P)
    (hζ : ‖ζ - p‖ ≤ Cφ) :
    ‖fderiv ℝ g p - fderiv ℝ g ζ‖ ≤
      (G * Real.exp (c * Cφ) * Real.exp (c * P)) * Real.exp (-(c * ‖z.2‖)) * ‖ζ - p‖ := by
  have hc : 0 ≤ c := hg.c_pos.le
  have hH2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := fun x => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hdiff : ∀ x, DifferentiableAt ℝ (fderiv ℝ g) x := fun x =>
    ((hg.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ g)
    (s := closedBall p Cφ)
    (fun x _ => hdiff x)
    (fun ξ hξ => by
      have hξ' : ‖ξ - p‖ ≤ Cφ := by simpa [dist_eq_norm] using hξ
      have h1 := thp_exp_shift hc (d := Cφ) (p := ξ) (q := p) ((thp_snd_le ξ p).trans hξ')
      have h2 := thp_exp_shift hc (d := P) (p := p) (q := z) hpz
      rw [hH2]
      calc ‖iteratedFDeriv ℝ 2 g ξ‖ ≤ G * Real.exp (-(c * ‖ξ.2‖)) := hg.hess_le ξ
        _ ≤ G * (Real.exp (c * Cφ) * Real.exp (-(c * ‖p.2‖))) :=
            mul_le_mul_of_nonneg_left h1 hG0
        _ ≤ G * (Real.exp (c * Cφ) * (Real.exp (c * P) * Real.exp (-(c * ‖z.2‖)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hG0
        _ = (G * Real.exp (c * Cφ) * Real.exp (c * P)) * Real.exp (-(c * ‖z.2‖)) := by ring)
    (convex_closedBall _ _) (mem_closedBall_self hCφ)
    (by rw [mem_closedBall, dist_eq_norm]; exact hζ)
  rw [norm_sub_rev]
  exact hmv

/-- Weighted Hölder bound for the gradient of `g ∘ Ψ`. -/
theorem thp_comp_grad_holder {c A G P Cφ α β K1 CD : ℝ} {g : Phase → ℝ} {Ψ : Phase → Phase}
    (hg : TheTail c A G g) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβα : β ≤ α)
    (hCφ : 0 ≤ Cφ) (hK1 : 0 ≤ K1) (hCD : 0 ≤ CD) (hG0 : 0 ≤ G)
    (hΨ : Differentiable ℝ Ψ) (hdisp : ∀ z, ‖(Ψ z).2 - z.2‖ ≤ P)
    (hH : ∀ z z', ‖z - z'‖ ≤ 1 → ‖Ψ z - Ψ z'‖ ≤ Cφ * ‖z - z'‖ ^ α)
    (hK1' : ∀ z, ‖fderiv ℝ Ψ z‖ ≤ K1)
    (hH1 : ∀ z z', ‖z - z'‖ ≤ 1 → ‖fderiv ℝ Ψ z - fderiv ℝ Ψ z'‖ ≤ CD * ‖z - z'‖ ^ β)
    (z z' : Phase) (hzz : ‖z - z'‖ ≤ 1) :
    ‖fderiv ℝ (fun z => g (Ψ z)) z - fderiv ℝ (fun z => g (Ψ z)) z'‖ ≤
      ((G * Real.exp (c * Cφ) * Real.exp (c * P)) * Cφ * K1 +
        G * Real.exp (c * P) * Real.exp c * CD) * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ ^ β := by
  have hc : 0 ≤ c := hg.c_pos.le
  set K0 := G * Real.exp (c * Cφ) * Real.exp (c * P) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hw : 0 ≤ Real.exp (-(c * ‖z.2‖)) := (Real.exp_pos _).le
  have hr0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hrαβ : ‖z - z'‖ ^ α ≤ ‖z - z'‖ ^ β :=
    Real.rpow_le_rpow_of_exponent_ge' hr0 hzz hβ hβα
  have hrβ : 0 ≤ ‖z - z'‖ ^ β := Real.rpow_nonneg hr0 _
  have hrα : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg hr0 _
  have hd : ‖Ψ z' - Ψ z‖ ≤ Cφ * ‖z - z'‖ ^ α := by
    rw [norm_sub_rev]; exact hH z z' hzz
  rw [thp_comp_fderiv hg.contDiff hΨ z, thp_comp_fderiv hg.contDiff hΨ z']
  have hdec : (fderiv ℝ g (Ψ z)).comp (fderiv ℝ Ψ z) - (fderiv ℝ g (Ψ z')).comp (fderiv ℝ Ψ z') =
      ((fderiv ℝ g (Ψ z) - fderiv ℝ g (Ψ z')).comp (fderiv ℝ Ψ z)) +
        (fderiv ℝ g (Ψ z')).comp (fderiv ℝ Ψ z - fderiv ℝ Ψ z') := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp
  rw [hdec]
  have hA1 : ‖(fderiv ℝ g (Ψ z) - fderiv ℝ g (Ψ z')).comp (fderiv ℝ Ψ z)‖ ≤
      (K0 * Real.exp (-(c * ‖z.2‖)) * (Cφ * ‖z - z'‖ ^ α)) * K1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul ?_ (hK1' z) (norm_nonneg _) (by positivity)
    refine (thp_comp_hess_diff hg hCφ hG0 (Ψ z) z (Ψ z') (hdisp z) ?_).trans ?_
    · exact hd.trans (mul_le_of_le_one_right hCφ (Real.rpow_le_one hr0 hzz hα.le))
    · exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hA2 : ‖(fderiv ℝ g (Ψ z')).comp (fderiv ℝ Ψ z - fderiv ℝ Ψ z')‖ ≤
      (G * Real.exp (c * P) * Real.exp c * Real.exp (-(c * ‖z.2‖))) * (CD * ‖z - z'‖ ^ β) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul ?_ (hH1 z z' hzz) (norm_nonneg _) (by positivity)
    have hz : ‖z'.2 - z.2‖ ≤ 1 := (thp_snd_le z' z).trans (by rw [norm_sub_rev]; exact hzz)
    have h1 := thp_exp_shift hc (d := P) (p := Ψ z') (q := z') (hdisp z')
    have h2 := thp_exp_shift hc (d := 1) (p := z') (q := z) hz
    calc ‖fderiv ℝ g (Ψ z')‖ ≤ G * Real.exp (-(c * ‖(Ψ z').2‖)) := hg.grad_le (Ψ z')
      _ ≤ G * (Real.exp (c * P) * Real.exp (-(c * ‖z'.2‖))) :=
          mul_le_mul_of_nonneg_left h1 hG0
      _ ≤ G * (Real.exp (c * P) * (Real.exp (c * 1) * Real.exp (-(c * ‖z.2‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hG0
      _ = G * Real.exp (c * P) * Real.exp c * Real.exp (-(c * ‖z.2‖)) := by
          rw [mul_one]; ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (K0 * Real.exp (-(c * ‖z.2‖)) * (Cφ * ‖z - z'‖ ^ α)) * K1 +
          (G * Real.exp (c * P) * Real.exp c * Real.exp (-(c * ‖z.2‖))) * (CD * ‖z - z'‖ ^ β) :=
        add_le_add hA1 hA2
    _ ≤ (K0 * Real.exp (-(c * ‖z.2‖)) * (Cφ * ‖z - z'‖ ^ β)) * K1 +
          (G * Real.exp (c * P) * Real.exp c * Real.exp (-(c * ‖z.2‖))) * (CD * ‖z - z'‖ ^ β) := by
        refine add_le_add ?_ le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrαβ hCφ) (mul_nonneg hK00 hw))
          hK1
    _ = ((G * Real.exp (c * Cφ) * Real.exp (c * P)) * Cφ * K1 +
          G * Real.exp (c * P) * Real.exp c * CD) * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ ^ β := by
        rw [hK0]; ring

/-- Integrability of `‖∇(g ∘ Ψ)‖` (measure preservation of `Ψ`). -/
theorem thp_comp_integrable {c A G K1 : ℝ} {g : Phase → ℝ} {Ψ : Phase → Phase}
    (hg : TheTail c A G g) (hΨ : Differentiable ℝ Ψ) (hL : Continuous (fderiv ℝ Ψ))
    (hK1 : ∀ z, ‖fderiv ℝ Ψ z‖ ≤ K1) (hmp : MeasurePreserving Ψ volume volume) :
    Integrable (fun z => ‖fderiv ℝ (fun z => g (Ψ z)) z‖) := by
  have hdg : Continuous (fderiv ℝ g) := hg.contDiff.continuous_fderiv two_ne_zero
  have hcont : Continuous (fun z => fderiv ℝ (fun z => g (Ψ z)) z) := by
    have : (fun z => fderiv ℝ (fun z => g (Ψ z)) z) =
        fun z => (fderiv ℝ g (Ψ z)).comp (fderiv ℝ Ψ z) :=
      funext fun z => thp_comp_fderiv hg.contDiff hΨ z
    rw [this]
    exact (hdg.comp hΨ.continuous).clm_comp hL
  have hb : Integrable (fun z => K1 * ‖fderiv ℝ g (Ψ z)‖) :=
    (hmp.integrable_comp_of_integrable hg.grad_integrable).const_mul K1
  refine hb.mono' hcont.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_norm, thp_comp_fderiv hg.contDiff hΨ z]
  refine (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (Ψ z)) (fderiv ℝ Ψ z)).trans ?_
  rw [mul_comm K1]
  exact mul_le_mul_of_nonneg_left (hK1 z) (norm_nonneg _)

end CoulombCutoff.Thp
