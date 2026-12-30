module

public import RieszChaos.Proofs.KernelP11

/-! # Terminal phase jet of the Dyson correction -/
@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ]
variable {K : ℝ → Phase → Phase → ℝ}

/-- The terminal derivative of the integral kernel of the propagator minus identity. -/
noncomputable def zsrTerminalC (hK : GlobalKernel μ K)
    (G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (s t : ℝ) (x : Phase × Phase) : ℝ :=
  -K t x.1 x.2 + kpG hK G s t x

theorem zsr_terminalC_contDiff (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hGc : Continuous G) {M : ℝ} (hM : ∀ r, ‖G r‖ ≤ M) (s t : ℝ) :
    ContDiff ℝ 1 (zsrTerminalC hK G s t) := by
  have hdiff (r : ℝ) (x : Phase × Phase) :
      DifferentiableAt ℝ (fun y : Phase × Phase => kpB hK G t r y.1 y.2) x :=
    (kpB_hasFDerivAt hK G t r x).differentiableAt
  have hcont : Continuous (fun p : (Phase × Phase) × ℝ => kpB hK G t p.2 p.1.1 p.1.2) :=
    (kpB_continuous hK hGc hM).comp
      (f := fun p : (Phase × Phase) × ℝ => (t, p.2, p.1.1, p.1.2)) (by fun_prop)
  have hjet : Continuous (fun p : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y : Phase × Phase => kpB hK G t p.2 y.1 y.2) p.1) := by
    have h := (kpBd_continuous hK hGc hM).comp
      (f := fun p : (Phase × Phase) × ℝ => (t, p.2, p.1)) (by fun_prop)
    exact h.congr (fun p => (kpB_hasFDerivAt hK G t p.2 p.1).fderiv.symm)
  exact (hK.diff t).neg.add (kp8_contDiff_intv hcont hdiff hjet s t)

theorem zsr_terminalC_hasDerivAt (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hGc : Continuous G) {M : ℝ} (hM : ∀ r, ‖G r‖ ≤ M) (s t : ℝ) (x : Phase × Phase) :
    HasDerivAt (fun r => kpC hK G r s x.1 x.2) (zsrTerminalC hK G s t x) t :=
  kpC_hasDerivAt_t hK hGc hM t s x.1 x.2

theorem zsr_terminalC_jet_le (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hGc : Continuous G) {M : ℝ} (hM : ∀ r, ‖G r‖ ≤ M)
    {w : Phase → ℝ} (hw : ∀ z, 0 ≤ w z) {A B L : ℝ} (hB : 0 ≤ B)
    (hv : ∀ r (x : Phase × Phase), |K r x.1 x.2| ≤ A * w x.1 * w x.2)
    (hd : ∀ r (x : Phase × Phase),
      ‖fderiv ℝ (fun y : Phase × Phase => K r y.1 y.2) x‖ ≤ A * w x.1 * w x.2)
    (hb : ∀ r r' (x : Phase × Phase), |r - r'| ≤ L →
      |kpB hK G r r' x.1 x.2| ≤ B * w x.1 * w x.2)
    (hbd : ∀ r r' (x : Phase × Phase), |r - r'| ≤ L →
      ‖kpBd hK G r r' x‖ ≤ B * w x.1 * w x.2)
    {s t : ℝ} (hst : |t-s| ≤ L) (x : Phase × Phase) :
    |zsrTerminalC hK G s t x| ≤ (A + B * L) * w x.1 * w x.2 ∧
      ‖fderiv ℝ (zsrTerminalC hK G s t) x‖ ≤ (A + B * L) * w x.1 * w x.2 := by
  have hinterval : ∀ r ∈ uIoc s t, |t - r| ≤ L :=
    fun r hr => (kp9_abs_sub_uIcc right_mem_uIcc (uIoc_subset_uIcc hr)).trans hst
  have hbw := mul_nonneg (mul_nonneg hB (hw x.1)) (hw x.2)
  have hlast : ∀ a b : ℝ, a ≤ A * w x.1 * w x.2 →
      b ≤ (B * w x.1 * w x.2) * L → a + b ≤ (A + B * L) * w x.1 * w x.2 :=
    fun a b ha hb => (add_le_add ha hb).trans_eq (by ring)
  constructor
  · unfold zsrTerminalC kpG
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    apply hlast _ _ (hv t x)
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r hr => by simpa only [Real.norm_eq_abs] using hb t r x (hinterval r hr))).trans
      (mul_le_mul_of_nonneg_left hst hbw)
  · have hk := ((hK.diff t).differentiable one_ne_zero x).hasFDerivAt
    have hg := kpG_fderiv hK hGc hM s t x
    have h : HasFDerivAt (zsrTerminalC hK G s t)
        (-(fderiv ℝ (fun y : Phase × Phase => K t y.1 y.2) x) +
          ∫ r in s..t, kpBd hK G t r x) x := hk.neg.add hg
    rw [h.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact hlast _ _ (hd t x)
      ((intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr => hbd t r x (hinterval r hr))).trans (mul_le_mul_of_nonneg_left hst hbw))

#print axioms zsr_terminalC_contDiff
#print axioms zsr_terminalC_hasDerivAt
#print axioms zsr_terminalC_jet_le

end RieszChaos.ProofsB
