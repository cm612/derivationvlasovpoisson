module

public import RepulsiveChaos.Restart.Shell.Taylor.PairLip
public import RepulsiveChaos.Restart.Shell.Taylor.RowC2
public import RepulsiveChaos.Restart.Shell.Defs

/-! Ingredients of the first-mark Lipschitz bound of the shell primitive (ST8): position shift of
the reference flow, row-term Lipschitz bound from ST7, and the decomposition of the centring. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Position shift of the reference flow in the initial phase: the position difference grows
at most by the time-integral of the velocity difference. -/
theorem shell_flow_pos {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t b : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + b) ⊆ paddedWindow T pad) (hb : 0 ≤ b)
    (z1 z2 : Phase) :
    ∀ u ∈ Icc 0 b, ‖(φ (t + u) t z1 - φ (t + u) t z2).1‖ ≤
      ‖(z1 - z2).1‖ + Real.exp ((1 + C) * b) * ‖z1 - z2‖ * u := by
  have hW : ∀ x ∈ Icc 0 b, t + x ∈ paddedWindow T pad := fun x hx =>
    hcov ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let g : ℝ → Phase := fun x => φ (t + x) t z1 - φ (t + x) t z2
  have hderiv : ∀ x ∈ Icc 0 b, HasDerivAt g
      ((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
        E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1) x := by
    intro x hx
    have hs : t + x ∈ paddedWindow T pad := hW x hx
    have e1 := (hφ.deriv t ht (t + x) hs z1).comp_const_add t x
    have e2 := (hφ.deriv t ht (t + x) hs z2).comp_const_add t x
    exact e1.sub e2
  have hfst : ∀ x ∈ Icc 0 b, HasDerivAt (fun x => (g x).1)
      ((φ (t + x) t z1).2 - (φ (t + x) t z2).2) x := by
    intro x hx
    exact (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (hderiv x hx)
  have hgb : ∀ x ∈ Icc 0 b, ‖g x‖ ≤ Real.exp ((1 + C) * b) * ‖z1 - z2‖ := by
    intro x hx
    have h := shell_flow_lip hf hφ ht hcov hb z1 z2 x hx
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by linarith [hf.C_pos]))
  have hbd : ∀ x ∈ Ico 0 b, ‖(φ (t + x) t z1).2 - (φ (t + x) t z2).2‖ ≤
      Real.exp ((1 + C) * b) * ‖z1 - z2‖ := by
    intro x hx
    have h := hgb x (Ico_subset_Icc_self hx)
    have h2 : ‖(g x).2‖ ≤ ‖g x‖ := norm_snd_le _
    have e : (g x).2 = (φ (t + x) t z1).2 - (φ (t + x) t z2).2 := rfl
    rw [← e]
    exact h2.trans h
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x => (g x).1)
    (f' := fun x => (φ (t + x) t z1).2 - (φ (t + x) t z2).2)
    (C := Real.exp ((1 + C) * b) * ‖z1 - z2‖)
    (fun x hx => (hfst x hx).hasDerivWithinAt) hbd
  intro u hu
  have hg0 : g 0 = z1 - z2 := by
    simp only [g, add_zero, hφ.self t ht z1, hφ.self t ht z2]
  have key := hmv u hu
  have hu0 : (g 0).1 = (z1 - z2).1 := by rw [hg0]
  have hgu : (g u).1 = (φ (t + u) t z1 - φ (t + u) t z2).1 := rfl
  have htri := norm_sub_norm_le (g u).1 (g 0).1
  rw [← hgu, ← hu0]
  have hu' : u - 0 = u := sub_zero u
  rw [hu'] at key
  linarith

/-- Row-term Lipschitz bound from a uniform derivative bound. -/
theorem row_lip_of_fderiv {R : Phase → ℝ} (hR : ContDiff ℝ 1 R) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ R z‖ ≤ M) (a a' : Phase) : ‖R a - R a'‖ ≤ M * ‖a - a'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => (hR.differentiable (by norm_num)) x)
    (fun x _ => hM x) convex_univ (mem_univ a') (mem_univ a)

/-- The centred kernel difference in the first slot is the pair difference minus the row difference. -/
theorem centreKernel_diff_first (μ : Measure Phase) (U : Phase → Phase → ℝ) (a a' b : Phase) :
    centreKernel μ U a b - centreKernel μ U a' b =
      (U a b - U a' b) - ((∫ w, U a w ∂μ) - ∫ w, U a' w ∂μ) := by
  unfold centreKernel
  ring

/-- The shift `S e = (spacingD N • e.1, e.2)` is linear. -/
theorem stepUnscale_sub (N : ℕ) (e e' : Phase) :
    stepUnscale N e - stepUnscale N e' = stepUnscale N (e - e') := by
  unfold stepUnscale
  ext <;> simp [smul_sub]

/-- The step shift is a norm contraction when `N ≥ 1`. -/
theorem stepUnscale_norm_le (N : ℕ) (hN : 1 ≤ (N : ℝ)) (e : Phase) :
    ‖stepUnscale N e‖ ≤ ‖e‖ := by
  have hD : spacingD N ≤ 1 := by
    unfold spacingD
    exact Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hD0 : 0 ≤ spacingD N := by
    unfold spacingD; exact Real.rpow_nonneg (by linarith) _
  unfold stepUnscale
  have h1 : ‖spacingD N • e.1‖ ≤ ‖e.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg hD0]
    exact mul_le_of_le_one_left (norm_nonneg _) hD
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le_max h1 le_rfl

end RepulsiveChaos
