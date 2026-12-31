module

public import RieszChaos.ProofsB.ZeroSub.ZscTraceNorm

/-! # Uniform gaps and time Lipschitz bounds for fixed-radius trace-log -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {μ : Measure Phase} [SFinite μ]
  {U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
  {Tgen : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {Kgen : ℝ → Phase → Phase → ℝ}
  {I : Set ℝ}

theorem zsc_trace_regular_gap (hU : IsLinearisedPropagator I Kgen Tgen U)
    (h0 : 0 ∈ I) {t : ℝ} (ht : t ∈ I) {M : ℝ} (hM : ‖U 0 t‖ ≤ M)
    (r : HasSpectralResolution (A_t_R U t)) (i : r.ι) :
    (1 / max M 1) ^ 2 ≤ 1 + r.lam i := by
  let w := r.b i
  have hw : ‖w‖ = 1 := r.b.orthonormal.norm_eq_one i
  have hcomp (x : Lp ℝ 2 μ) : U 0 t (U t 0 x) = x :=
    congrArg (fun V : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => V x) (hU.inverse h0 ht).2
  have hbound : 1 ≤ max M 1 * ‖U t 0 w‖ := calc
    _ = ‖U 0 t (U t 0 w)‖ := by rw [hcomp, hw]
    _ ≤ ‖U 0 t‖ * ‖U t 0 w‖ := (U 0 t).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM.trans (le_max_left _ _)) (norm_nonneg _)
  have heig : (1 + A_t_R U t) w = (1 + r.lam i) • w := by
    change w + A_t_R U t w = _
    rw [r.eigen, add_smul, one_smul]
  have hquad : 1 + r.lam i = ‖U t 0 w‖^2 := by
    have hgram : (1 + A_t_R U t) = (U t 0)† ∘L (U t 0) := by
      simp only [A_t_R, P_R, neg_sub]
      abel
    have he : ⟪(1 + A_t_R U t) w, w⟫_ℝ = 1 + r.lam i := by
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
      ring
    rw [hgram, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left (U t 0) w ((U t 0) w),
      real_inner_self_eq_norm_sq] at he
    exact he.symm
  rw [hquad]
  have hpos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hlin : 1 / max M 1 ≤ ‖U t 0 w‖ := (div_le_iff₀ hpos).mpr
    (by simpa only [mul_comm] using hbound)
  exact pow_le_pow_left₀ (by positivity) hlin 2

theorem zsc_trace_gap_pos_le_one (M : ℝ) :
    0 < (1 / max M 1) ^ 2 ∧ (1 / max M 1) ^ 2 ≤ 1 := by
  have hpos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨by positivity, ?_⟩
  have h₁ : 1 / max M 1 ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using le_max_right M 1)
  simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ 1 / max M 1) h₁ 2

theorem zsc_trace_regular_lipschitz {T : ℝ} {P : ℝ → Phase → Phase → ℝ}
    (hU : IsLinearisedPropagator I Kgen Tgen U) (h0 : 0 ∈ I) (hT : Icc (0 : ℝ) T ⊆ I)
    {M B L : ℝ} (hUinv : ∀ t ∈ Icc (0 : ℝ) T, ‖U 0 t‖ ≤ M)
    (res : ∀ t ∈ Icc (0 : ℝ) T, HasSpectralResolution (A_t_R U t))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, IsHilbertSchmidtKernel μ (P t) ∧
      RepresentsIntegralOperator (P t) (P_R U 0 t))
    (hB : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      hsNorm (A_t_R U t) (I1.isHilbertSchmidt_of_hasSpectralResolution (res t ht)) ≤ B)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      kernelHSNorm μ (P t - P s) ≤ L * |t-s|) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      |m (A_t_R U t) - m (A_t_R U s)| ≤ (B / (1 / max M 1)^2) * L * |t-s| := by
  intro t ht s hs
  let c := (1 / max M 1) ^ 2
  have hc : 0 < c := (zsc_trace_gap_pos_le_one M).1
  let A := A_t_R U t
  let B' := A_t_R U s
  let hA := I1.isHilbertSchmidt_of_hasSpectralResolution (res t ht)
  let hB' := I1.isHilbertSchmidt_of_hasSpectralResolution (res s hs)
  let hAB := Proofs.hl_isHilbertSchmidt_sub hA hB'
  obtain ⟨hPt, hPrt⟩ := hP t ht
  obtain ⟨hPs, hPrs⟩ := hP s hs
  have hdiff : RepresentsIntegralOperator (-(P t-P s)) (A-B') := by
    have hr := Proofs.pr_represent_sub hPrt hPrs (krn_section_integrable hPt)
      (krn_section_integrable hPs)
    change RepresentsIntegralOperator (fun x y => -(P t x y - P s x y)) (A-B')
    rw [show A-B' = -(P_R U 0 t - P_R U 0 s) by dsimp [A, B', A_t_R]; abel]
    exact krn_represents_neg hr
  have hcmp : hsNorm (A-B') hAB ≤ L * |t-s| := by
    have hsq := krn_hsNorm_sq_eq (hPt.sub hPs).neg hdiff hAB
    change hsNorm (A-B') hAB ^ 2 = ∫ p, (-(P t p.1 p.2-P s p.1 p.2))^2 ∂μ.prod μ at hsq
    simp only [neg_sq] at hsq
    have hn : hsNorm (A-B') hAB = kernelHSNorm μ (P t-P s) := by
      have hs' := Real.sq_sqrt (kernelHSNormSq_nonneg μ (P t-P s))
      change (kernelHSNorm μ (P t-P s))^2 = _ at hs'
      have hh : hsNorm (A-B') hAB ^ 2 = (kernelHSNorm μ (P t-P s))^2 := hsq.trans hs'.symm
      exact le_antisymm (le_of_sq_le_sq hh.le (kernelHSNorm_nonneg _ _))
        (le_of_sq_le_sq hh.ge (hsNorm_nonneg _ _))
    exact hn.trans_le (hL t ht s hs)
  have hh := I1.abs_m_sub_le_hsNorm (res s hs) (res t ht) hB' hA hAB hc
    (fun i => zsc_trace_regular_gap hU h0 (hT hs) (hUinv s hs) _ i)
    (fun i => zsc_trace_regular_gap hU h0 (hT ht) (hUinv t ht) _ i)
  rw [abs_sub_comm] at hh
  refine hh.trans ?_
  have hsum : hsNorm B' hB' + hsNorm A hA ≤ 2 * B := by
    exact (add_le_add (hB s hs) (hB t ht)).trans_eq (by ring)
  have hB₀ : 0 ≤ B := (hsNorm_nonneg _ _).trans (hB t ht)
  calc
    _ ≤ (1 / (2*c) * (2 * B)) * (L * |t-s|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
        hcmp (hsNorm_nonneg _ _) (by positivity)
    _ = _ := by
      change _ = (B / c) * L * |t-s|
      field_simp [hc.ne']

#print axioms zsc_trace_regular_gap
#print axioms zsc_trace_gap_pos_le_one
#print axioms zsc_trace_regular_lipschitz

end RieszChaos.ProofsB
