module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureMixedBin

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Weighted visit-matrix conditional moments on one bin, with the
same bin-uniform bound for powers zero, one and two. -/
theorem future_mixed_bin_mean (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C : ℝ,0<C ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
    ∀ t₀∈Icc 0 T,∀ h τ r v d q b U : ℝ,0<h → h≤τ → 0<d → 0≤q → 0<r → 0<v → 0<b →
    b≤U → 2*r≤d/h → d/h≤b → (2*r)/(4*(4*b))≤τ →
    (∀ t∈Icc (-(2*τ)) (2*τ),t₀+t∈paddedWindow T (pad/2)) →
    max 1 Cf*(2*τ)≤1/64 → Cf*(h+τ)^2≤1/16 → Cf*τ^2≤1/16 →
    ∀ x : Phase,∀ n≤2,∀ J : Phase→ℝ,Measurable J →
    (∀ y,0≤J y ∧ J y≤futureOneKernel E t₀ τ r v false false x y) →
    let w := fun y=>max (d/h) ‖x.2-y.2‖
    (∫ y,if b≤w y ∧ w y≤2*b then J y*(futureMatrixKernel E t₀ h d q x y)^n else 0 ∂markLaw E.f t₀)≤
      C*τ*r^2*(q/(h*d^2))^n*(1+U)^4 := by
  obtain ⟨C,hC,hMean⟩ := future_one_mean T pad Cf cf hp hT hcf
  refine ⟨2097152*C,by positivity,?_⟩
  intro E hE hET t₀ ht₀ h τ r v d q b U hh hτ hd hq hr hv hb hU hrd hdb hroom hW hsmall₁ hsmall₂ hsmall₃ x n hn J hJm hJ
  have hτ0 : 0<τ := hh.trans_le hτ
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  have hW' (t : ℝ) (ht : t∈Icc (-(2*τ)) (2*τ)) : t₀+t∈paddedWindow E.T pad := by
    rw [hET]; exact ⟨by linarith [(hW t ht).1],by linarith [(hW t ht).2]⟩
  let μ := markLaw E.f t₀
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  let w := fun y : Phase=>max (d/h) ‖x.2-y.2‖
  let K := futureMatrixKernel E t₀ h d q
  let V := futureOneKernel E t₀ (2*τ) (2*r) (4*b) false true
  let P := fun y=>if b≤w y ∧ w y≤2*b then J y*(K x y)^n else 0
  let D := (16*q/(h*d^2*b))^n
  have hV := future_one_kernel_facts hE ht₀W (by positivity : 0≤2*τ) hW' (2*r) (4*b) false true
  have hVm : Measurable (V x) := by
    change Measurable (Function.uncurry V ∘ (fun y : Phase=>(x,y)))
    exact hV.1.comp (measurable_const.prodMk measurable_id)
  have hVi : Integrable (V x) μ := visit_integrable_bounded μ _ hVm 1 (hV.2.2 x)
  have hDom (y : Phase) : P y≤D*V x y := by
    unfold P
    split
    · next h =>
      exact future_mixed_bin_dom hE ht₀W hh hτ hd hq hr hv hb hrd (by linarith) hroom hW'
        hsmall₁ hsmall₂ hsmall₃ x y n (J y) (hJ y).1 (hJ y).2 h.1 h.2
    · exact mul_nonneg (by unfold D; positivity) (hV.2.2 x y).1
  have hP0 (y : Phase) : 0≤P y := by
    unfold P
    split
    · apply mul_nonneg (hJ y).1
      apply pow_nonneg
      unfold K futureMatrixKernel
      exact mul_nonneg (div_nonneg hq hh.le) (integral_nonneg fun t=>(future_matrix_integrand_bounds E t₀ h d hd x y t).1)
    · rfl
  have hIcmp := integral_mono_of_nonneg (Eventually.of_forall hP0) (hVi.const_mul D) (Eventually.of_forall hDom)
  rw [integral_const_mul] at hIcmp
  have hm := hMean E hE hET t₀ ht₀ (2*τ) (by positivity) hW (2*r) (4*b) (by positivity) (by positivity) false true x
  have h' := (hIcmp.trans (mul_le_mul_of_nonneg_left hm (by unfold D; positivity)))
  change (∫ y,P y ∂μ)≤_
  refine h'.trans ?_
  dsimp only [D]
  simp only [if_true]
  have hU0 : 0≤U := hb.le.trans hU
  have hB1 : b≤1+U := by linarith
  have hB4 : b^4≤(1+U)^4 := pow_le_pow_left₀ hb.le hB1 _
  have hB3 : b^3≤(1+U)^4 := by
    exact (pow_le_pow_left₀ hb.le hB1 _).trans (pow_le_pow_right₀ (by linarith : 1≤1+U) (by norm_num : 3≤4))
  have hB2 : b^2≤(1+U)^4 := by
    exact (pow_le_pow_left₀ hb.le hB1 _).trans (pow_le_pow_right₀ (by linarith : 1≤1+U) (by norm_num : 2≤4))
  interval_cases n
  · calc
      _ = 2048*C*τ*r^2*b^4 := by ring
      _ ≤ _ := by norm_num; gcongr; linarith
  · calc
      _ = 32768*C*τ*r^2*(q/(h*d^2))*b^3 := by field_simp; ring
      _ ≤ _ := by rw [pow_one]; gcongr; linarith
  · calc
      _ = 524288*C*τ*r^2*(q/(h*d^2))^2*b^2 := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

end ChaosF.Proofs
