module

public import RieszChaos.ProofsB.ZeroSub.ZscCanonicalPairs
public import RieszChaos.ProofsB.ZeroSub.ZscTraceRegular

/-! # Scalar convergence at a fixed cutoff under the mixture -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {D : LinearisedData α T f} {χ : ℝ → ℝ}

/-- The kernel and operator HS norms agree for the negative backward
regularized kernel. -/
theorem zsc_trace_regular_hsNorm {g : ℝ → Phase → ℝ} {R : ℝ}
    (Q : ZsbBackwardData D g χ R) {t : ℝ}
    (h0 : 0 ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    [SFinite (vlasovMeasure g 0)]
    (hQ : IsHilbertSchmidtKernel (vlasovMeasure g 0) (Q.P 0 t)) :
    hsNorm (A_t_R Q.UR t) (I1.isHilbertSchmidt_of_hasSpectralResolution (Q.spectral t ht)) =
      kernelHSNorm (vlasovMeasure g 0) (Q.P 0 t) := by
  have hr : RepresentsIntegralOperator (fun x y => -Q.P 0 t x y) (A_t_R Q.UR t) :=
    krn_represents_neg (Q.represents 0 h0 t ht)
  let hh := I1.isHilbertSchmidt_of_hasSpectralResolution (Q.spectral t ht)
  have hs := krn_hsNorm_sq_eq hQ.neg hr hh
  simp only [neg_sq] at hs
  have hk := Real.sq_sqrt (kernelHSNormSq_nonneg (vlasovMeasure g 0) (Q.P 0 t))
  change (kernelHSNorm (vlasovMeasure g 0) (Q.P 0 t)) ^ 2 = _ at hk
  have he := hs.trans hk.symm
  exact le_antisymm (le_of_sq_le_sq he.le (kernelHSNorm_nonneg _ _))
    (le_of_sq_le_sq he.ge (hsNorm_nonneg _ _))

/-- Uniform fixed-radius scalar convergence from common-space kernel
convergence and uniform backward kernel and inverse-propagator bounds. -/
theorem zsc_trace_fixedR (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) {P : ZsbArray D F χ}
    (hP : ZsbRegular P) (hQ : ZscReferenceLimit P)
    {R : ℝ} (hR : 0 < R) {M B : ℝ}
    (hInv : ∀ t : processTimeInterval T, ‖(hQ.Q R hR).UR 0 t‖ ≤ M)
    (hInvRows : ∀ n hn (t : processTimeInterval T), ‖(P R hR n hn).UR 0 t‖ ≤ M)
    (hBound : ∀ t : processTimeInterval T,
      kernelHSNorm (vlasovMeasure f 0) ((hQ.Q R hR).P 0 t) ≤ B)
    (hBoundRows : ∀ n hn (t : processTimeInterval T),
      kernelHSNorm (vlasovMeasure (F n) 0) ((P R hR n hn).P 0 t) ≤ B)
    (hLift : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, ∀ t ∈ processTimeInterval T,
      eLpNorm (zsbLift (F n 0) ((P R hR n hn).P 0 t) -
        zsbLift (f 0) ((hQ.Q R hR).P 0 t)) 2 volume ≤ ENNReal.ofReal r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, ∀ t ∈ processTimeInterval T,
      |m (A_t_R (P R hR n hn).UR t) - m (A_t_R (hQ.Q R hR).UR t)| ≤ ε := by
  let Q := hQ.Q R hR
  let c := (1 / max M 1)^2
  have hc : 0 < c := (zsc_trace_gap_pos_le_one M).1
  have hc₁ : c ≤ 1 := (zsc_trace_gap_pos_le_one M).2
  let t₀ : processTimeInterval T := ⟨0,le_rfl,hf.hT.le⟩
  have hB₀ : 0 ≤ B := (kernelHSNorm_nonneg _ _).trans (hBound t₀)
  intro ε hε
  let r := ε / ((2*B) / (2*c) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  filter_upwards [hLift r hr] with n hn hN t ht
  let t' : processTimeInterval T := ⟨t, ht⟩
  let P' := P R hR n hN
  have h0 := zov_zero_mem hf.hT
  have ht' := mem_profileTimeInterval_of_mem_processTimeInterval ht
  let a := P'.spectral t ht'
  let b := Q.spectral t ht'
  let A := A_t_R P'.UR t
  let B' := A_t_R Q.UR t
  obtain ⟨hmP,hmemP⟩ := zsc_backward_hs H hP hR hN h0 ht'
  have hmemQ := hQ.squareIntegrable R hR t ht
  have hmQ := hQ.measurable R hR t ht
  have hPA : RepresentsIntegralOperator (fun x y => -P'.P 0 t x y) A :=
    krn_represents_neg (P'.represents 0 h0 t ht')
  have hQB : RepresentsIntegralOperator (fun x y => -Q.P 0 t x y) B' :=
    krn_represents_neg (Q.represents 0 h0 t ht')
  have hgapA (i : a.ι) : c ≤ 1 + a.lam i :=
    zsc_trace_regular_gap P'.prop h0 ht' (hInvRows n hN t') a i
  have hgapB (i : b.ι) : c ≤ 1 + b.lam i :=
    zsc_trace_regular_gap Q.prop h0 ht' (hInv t') b i
  let _ : IsProbabilityMeasure (vlasovMeasure (F n) 0) :=
    zer_oneParticle_isProb _ (H.prob n 0 h0)
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  have hab : hsNorm A (I1.isHilbertSchmidt_of_hasSpectralResolution a) +
      hsNorm B' (I1.isHilbertSchmidt_of_hasSpectralResolution b) ≤ 2*B := by
    have ha := zsc_trace_regular_hsNorm P' h0 ht' hmemP
    have hb := zsc_trace_regular_hsNorm Q h0 ht' hmemQ
    exact (add_le_add (ha.trans_le (hBoundRows n hN t'))
      (hb.trans_le (hBound t'))).trans_eq (by ring)
  have hnear : eLpNorm (zsbLift (F n 0) (fun x y => -P'.P 0 t x y) -
      zsbLift (f 0) (fun x y => -Q.P 0 t x y)) 2 volume ≤ ENNReal.ofReal r := by
    have he : zsbLift (F n 0) (fun x y => -P'.P 0 t x y) -
        zsbLift (f 0) (fun x y => -Q.P 0 t x y) =
        -(zsbLift (F n 0) (P'.P 0 t) - zsbLift (f 0) (Q.P 0 t)) := by
      funext p
      simp only [zsbLift, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [he, eLpNorm_neg]
    exact hn hN t ht
  have hcmp := zsc_trace_lift_compare (u := F n) (v := f) (t := 0) (s := 0)
    (K := fun x y => -P'.P 0 t x y) (L := fun x y => -Q.P 0 t x y)
    (H.meas n 0 h0) (H.prob n 0 h0).1
    (hf.schwartz.contDiff 0 h0).continuous.measurable (hf.nonnegative 0 h0)
    hmP.neg hmQ.neg hmemP.neg hmemQ.neg hPA hQB a b hc hc₁ hr.le hgapA hgapB hab hnear
  refine hcmp.trans ?_
  calc
    (2*B)/(2*c) * r ≤ ((2*B)/(2*c) + 1) * r := by
      exact mul_le_mul_of_nonneg_right (by linarith) hr.le
    _ = ε := by
      change ((2*B)/(2*c) + 1) * (ε / ((2*B)/(2*c) + 1)) = ε
      field_simp

/-- The fixed-radius HS kernel increment and trace-log increment satisfy
one Lipschitz bound under the same initial law. -/
theorem zsc_trace_fixedR_modulus (H : ZsbFamily α T f F (rieszField α f))
    {P : ZsbArray D F χ} (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) {M B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hInvRows : ∀ n hn (t : processTimeInterval T), ‖(P R hR n hn).UR 0 t‖ ≤ M)
    (hBoundRows : ∀ n hn (t : processTimeInterval T),
      kernelHSNorm (vlasovMeasure (F n) 0) ((P R hR n hn).P 0 t) ≤ B)
    (hLipRows : ∀ n hn (t u : processTimeInterval T),
      kernelHSNorm (vlasovMeasure (F n) 0) ((P R hR n hn).P 0 t - (P R hR n hn).P 0 u) ≤
        L * |(t : ℝ)-u|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n hn (t u : processTimeInterval T),
      let Q := P R hR n hn
      kernelHSNorm (vlasovMeasure (F n) 0) (Q.P 0 t - Q.P 0 u) +
        |m (A_t_R Q.UR t) - m (A_t_R Q.UR u)| ≤ C * |(t : ℝ)-u| := by
  let c := (1 / max M 1)^2
  have hc : 0 < c := (zsc_trace_gap_pos_le_one M).1
  refine ⟨L + (B / c) * L, by positivity, fun n hn t u => ?_⟩
  let Q := P R hR n hn
  let _ : IsProbabilityMeasure (vlasovMeasure (F n) 0) :=
    zer_oneParticle_isProb _ (H.prob n 0 (zov_zero_mem H.hT))
  have h0 := zov_zero_mem H.hT
  have hi (x : ℝ) (hx : x ∈ Icc 0 T) : x ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval hx
  have hp (x : ℝ) (hx : x ∈ Icc 0 T) :
      IsHilbertSchmidtKernel (vlasovMeasure (F n) 0) (Q.P 0 x) :=
    (zsc_backward_hs H hP hR hn h0 (hi x hx)).2
  have hm := zsc_trace_regular_lipschitz (μ := vlasovMeasure (F n) 0)
    (P := Q.P 0) Q.prop h0 (fun x hx => hi x hx)
    (fun x hx => hInvRows n hn ⟨x,hx⟩)
    (fun x hx => Q.spectral x (hi x hx))
    (fun x hx => ⟨hp x hx,Q.represents 0 h0 x (hi x hx)⟩)
    (fun x hx => (zsc_trace_regular_hsNorm Q h0 (hi x hx) (hp x hx)).trans_le
      (hBoundRows n hn ⟨x,hx⟩))
    (fun x hx y hy => hLipRows n hn ⟨x,hx⟩ ⟨y,hy⟩) t t.2 u u.2
  exact (add_le_add (hLipRows n hn t u) hm).trans_eq (by ring)

#print axioms zsc_trace_fixedR_modulus
#print axioms zsc_trace_regular_hsNorm
#print axioms zsc_trace_fixedR

end RieszChaos.ProofsB
