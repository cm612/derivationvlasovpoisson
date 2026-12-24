module
public import RepulsiveChaos.Step.Rest.PriceAggregateMoments

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- At fixed reference launch, the kernels of all admissible dyadic bins
have the uniform conditional means and capture every actual visit. -/
theorem price_kernel_data {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (δ : ℝ) (N J : ℕ) (hN : 2≤N)
    (C A a b l : ℝ) (hC : 0<C) (hA : 0<A)
    (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hl : l∈Icc a b)
    (hlen : b-a≤spacingD N)
    (hsmall : 2*Cd*spacingD N≤coreRadius δ N/spacingD N) :
    let M := 4374*Cd*ballVol^2
    let P := rhoBound Cd cd*ballVol*(1+4*C)^3
    let prox := P*(spacingD N)^3*logScale N^3
    ∃ K : PriceKernelData δ N J A M prox (markLaw f l),
      (∀ b z z',K.U b z z'=K.U b z' z) ∧
      (∀ k : PriceBin J, BinValid δ N A k → ∀ z z', ‖z.2-z'.2‖≤binSpeed δ N k →
        (∃ t∈Icc a b,‖(φ t l z).1-(φ t l z').1‖≤binRadius δ N k) → K.U k z z'=1) ∧
      K.W=ballInd ((1+4*C)*spacingD N*logScale N) := by
  intro M P prox
  have hc := coreRadius_pos (show 1≤N by omega) δ
  have hD : 0<spacingD N := spacingD_pos (by omega)
  have hL := step_logScale_one_le hN
  have hL0 : 0≤logScale N := by linarith
  have hM : 0≤M := by unfold M;have := hf.C_pos;positivity
  have hl' : l∈Icc 0 T := ⟨ha.1.trans hl.1,hl.2.trans hb.2⟩
  have hbin (k : PriceBin J) : ∃ U : Phase → Phase → ℝ,
      Measurable (Function.uncurry U) ∧ (∀ z z',U z z'=U z' z) ∧
      (∀ z z',0≤U z z' ∧ U z z'≤1) ∧
      (∀ z,(∫ y,U z y ∂markLaw f l)≤M*spacingD N*(binRadius δ N k)^2*(binSpeed δ N k)^4) ∧
      (BinValid δ N A k → ∀ z z', ‖z.2-z'.2‖≤binSpeed δ N k →
        (∃ t∈Icc a b,‖(φ t l z).1-(φ t l z').1‖≤binRadius δ N k) → U z z'=1) := by
    by_cases h : BinValid δ N A k
    · have hrl : 0<binRadius δ N k := by unfold binRadius;positivity
      have hul : 0<binSpeed δ N k := by unfold binSpeed;positivity
      have hlow : coreRadius δ N/spacingD N≤binSpeed δ N k := by
        unfold binSpeed
        exact le_mul_of_one_le_right (div_nonneg hc.le hD.le) (one_le_pow₀ (by norm_num))
      obtain ⟨U,hm,hs,h0,hmean,hvisit⟩ := price_pair_probability hf hφ a b l (spacingD N)
        (binRadius δ N k) (binSpeed δ N k) ha hb hl hlen hD hrl hul h.2.2 (hsmall.trans hlow)
      exact ⟨U,hm,hs,h0,hmean,fun _ => hvisit⟩
    · refine ⟨fun _ _ => 0,measurable_const,by simp,by norm_num,?_,fun h' => (h h').elim⟩
      intro z
      simp only [integral_zero]
      positivity
  choose U hm hs h0 hmean hvisit using hbin
  let R := (1+4*C)*spacingD N*logScale N
  have hR : 0≤R := by unfold R;positivity
  let W := ballInd R
  have hW (z : Phase) : (∫ y,W z y ∂markLaw f l)≤prox := by
    have h := ballInd_mass hf (stop_padded hf hl') hR z
    refine h.trans_eq ?_
    unfold prox P R;ring
  exact ⟨⟨U,W,hm,ballInd_measurable R,h0,ballInd_mem R,hmean,hW⟩,hs,hvisit,rfl⟩

end RepulsiveChaos.StepRest
