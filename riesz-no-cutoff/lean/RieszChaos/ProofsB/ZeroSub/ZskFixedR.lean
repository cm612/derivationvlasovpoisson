module

public import RieszChaos.ProofsB.ZeroSub.ZsbGenerator
public import RieszChaos.ProofsB.ZeroSub.ZskBackwardHS
public import RieszChaos.ProofsB.ZeroSub.ZskCompare
public import RieszChaos.ProofsB.ZeroSub.ZskGramGap

/-! # Fixed-cutoff convergence of the backward kernels -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {D : LinearisedData α T f} {χ : ℝ → ℝ} {R : ℝ}

theorem zsk_fixedR_backward_converges (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f (zsbF hα hf g) (rieszField α f))
    (hK : ZsbKernels D (zsbF hα hf g)) (hχ : SmoothCutoff χ) (hR : 0 < R)
    {P : ZsbArray D (zsbF hα hf g) χ} (hP : ZsbRegular P)
    (hTR : ∃ M : ℝ, 0 ≤ M ∧ ∀ n (hn : 1 ≤ n),
      ContinuousOn (P R hR n hn).TR (profileTimeInterval T) ∧
        ∀ t ∈ profileTimeInterval T, ‖(P R hR n hn).TR t‖ ≤ M)
    (Q : ZsbBackwardData D f χ R) (hQc : ContinuousOn Q.TR (profileTimeInterval T))
    (hQ : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      Measurable (Function.uncurry (Q.P s t)) ∧
      IsHilbertSchmidtKernel (vlasovMeasure f 0) (Q.P s t)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n,
      ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
        eLpNorm (zsbLift (zsbF hα hf g n 0) ((P R hR n hn).P s t) -
          zsbLift (f 0) (Q.P s t)) 2 volume ≤ ENNReal.ofReal ε := by
  let I := profileTimeInterval T
  let F := zsbF hα hf g
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hT : 0 ≤ T + 1 := by linarith [hf.hT]
  have hm₀ := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hn₀ := hf.nonnegative 0 h0
  have hm (n : ℕ) := H.meas n 0 h0
  have hp (n : ℕ) (hn : 1 ≤ n) (z : Phase) : 0 ≤ F n 0 z :=
    ((H.trans n hn).positive 0 h0 z).le
  obtain ⟨M₁, hM₁, hM⟩ := hTR
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hQc
  let M := max M₁ M₀
  have hMpos : 0 ≤ M := hM₁.trans (le_max_left _ _)
  let C := ∑' k : ℕ, ‖(1 : Lp ℝ 2 (volume : Measure Phase) →L[ℝ]
    Lp ℝ 2 (volume : Measure Phase))‖ * ((M * (T + 1)) ^ k / k.factorial)
  have hC : 0 ≤ C := tsum_nonneg fun _ => by positivity
  let B := (2 * C) * ((T + 1) * C ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  intro ε hε
  let δ := ε / (B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδB : B * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hKN, hK₀, hKconv⟩ := hK.2 χ hχ R hR
  filter_upwards [hKconv δ hδ] with n hclose hn s hs t ht
  let J := P R hR n hn
  let G := fun r => zskExtendOperator (hm n) (hp n hn) (J.TR r)
  let G₀ := fun r => zskExtendOperator hm₀ hn₀ (Q.TR r)
  have hG : ContinuousOn G I := (zsk_extendOperator_continuous (hm n) (hp n hn)).comp_continuousOn
    (hM n hn).1
  have hG₀ : ContinuousOn G₀ I :=
    (zsk_extendOperator_continuous hm₀ hn₀).comp_continuousOn hQc
  have hGbound (r : ℝ) (hr : r ∈ I) : ‖G r‖ ≤ M :=
    (zsk_extendOperator_norm_le _ _ _).trans (((hM n hn).2 r hr).trans (le_max_left _ _))
  have hG₀bound (r : ℝ) (hr : r ∈ I) : ‖G₀ r‖ ≤ M :=
    (zsk_extendOperator_norm_le _ _ _).trans ((hM₀ r hr).trans (le_max_right _ _))
  have hD (r : ℝ) (hr : r ∈ I) : ∃ h : IsHilbertSchmidt (G r - G₀ r), hsNorm _ h ≤ δ := by
    have hj := zsb_reg_measurable (α := α) hχ hR (H.smooth n r hr).continuous
      (H.score_meas n hn r hr) (D.frame.pushes_measure r hr).measurable
    have hq := zsb_reg_measurable (α := α) hχ hR (hf.schwartz.contDiff r hr).continuous
      (m2_flat_score_measurable hf hr) (D.frame.pushes_measure r hr).measurable
    obtain ⟨h, heq⟩ := zsk_operator_gap_of_kernel_gap (hm n) (hp n hn) hm₀ hn₀ hj hq
      (hKN n hn r hr) (hK₀ r hr) (J.prop.represents r hr) (Q.prop.represents r hr)
    exact ⟨h, (ENNReal.ofReal_le_ofReal_iff hδ.le).1 (heq ▸ hclose r hr)⟩
  let U := zsk_extend_isPropagator (hm n) (hp n hn) J.prop
  let V := zsk_extend_isPropagator hm₀ hn₀ Q.prop
  obtain ⟨hd, hdb⟩ := zsk_compare_propagators hT hMpos hδ.le U V hG hG₀
    hGbound hG₀bound hD s hs t ht
  have hU := (zsk_propagator_bounds_derivs hT hMpos U hG hGbound).1 s hs t ht
  have hV := (zsk_propagator_bounds_derivs hT hMpos V hG₀ hG₀bound).1 s hs t ht
  obtain ⟨hj, hjhs⟩ := zsk_regular_backward_hs H h0 hP R hR n hn s hs t ht
  obtain ⟨hq, hqhs⟩ := hQ s hs t ht
  refine (zsk_backward_kernel_gap (hm n) (hp n hn) hm₀ hn₀ hj hq hjhs hqhs
    (J.represents s hs t ht) (Q.represents s hs t ht) hd).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hlen : |t - s| ≤ T + 1 := abs_le.mpr
    ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hsum : ‖zskExtendPropagator (hm n) (hp n hn) (J.UR t s)‖ +
      ‖zskExtendPropagator hm₀ hn₀ (Q.UR t s)‖ ≤ 2 * C := by
    have hu : ‖zskExtendPropagator (hm n) (hp n hn) (J.UR t s)‖ ≤ C := by
      simpa only [C, sub_zero] using hU
    have hv : ‖zskExtendPropagator hm₀ hn₀ (Q.UR t s)‖ ≤ C := by
      simpa only [C, sub_zero] using hV
    linarith
  calc
    _ ≤ (2 * C) * (|t - s| * (C ^ 2 * δ)) :=
      mul_le_mul hsum (by simpa only [C, sub_zero] using hdb) (hsNorm_nonneg _ hd) (by positivity)
    _ ≤ (2 * C) * ((T + 1) * (C ^ 2 * δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (by positivity)) (by positivity)
    _ = B * δ := by dsimp [B]; ring
    _ ≤ ε := hδB

#print axioms zsk_fixedR_backward_converges

end RieszChaos.ProofsB
