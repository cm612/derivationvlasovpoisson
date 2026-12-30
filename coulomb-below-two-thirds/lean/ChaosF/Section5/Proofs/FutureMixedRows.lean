module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureMixedMean

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3

set_option maxHeartbeats 650000 in
/-- Mixed conditional moments J B^n without losing inverse powers
of d. The number of relative-speed bins is supplied explicitly. -/
theorem future_mixed_rows (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C : ℝ,0<C ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
    ∀ t₀∈Icc 0 T,∀ h τ r v d q U : ℝ,0<h → h≤τ → 0<d → 0≤q → 0<r → 0<v →
    d/h≤U → 2*r≤d/h → r≤d →
    (∀ t∈Icc (-(2*τ)) (2*τ),t₀+t∈paddedWindow T (pad/2)) →
    max 1 Cf*(2*τ)≤1/64 → Cf*(h+τ)^2≤1/16 → Cf*τ^2≤1/16 →
    ∀ x : Phase,∀ n≤2,∀ J : Phase→ℝ,Measurable J →
    (∀ y,0≤J y ∧ J y≤futureOneKernel E t₀ τ r v false false x y) →
    (∀ y,U<max (d/h) ‖x.2-y.2‖ → J y=0) →
    ∀ K : ℕ, U/(d/h)<(2:ℝ)^K →
      (∫ y,J y*(futureMatrixKernel E t₀ h d q x y)^n ∂markLaw E.f t₀)≤
        C*(K:ℝ)*τ*r^2*(q/(h*d^2))^n*(1+U)^4 := by
  obtain ⟨C,hC,hbin⟩ := future_mixed_bin_mean T pad Cf cf hp hT hcf
  refine ⟨C,hC,?_⟩
  intro E hE hET t₀ ht₀ h τ r v d q U hh hτ hd hq hr hv hU hrd hR hW hsmall₁ hsmall₂ hsmall₃ x n hn J hJm hJ hJ0 K hK
  let b := d/h
  have hb : 0<b := div_pos hd hh
  have hτ0 : 0<τ := hh.trans_le hτ
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  have hW' (t : ℝ) (ht : t∈Icc (-(2*τ)) (2*τ)) : t₀+t∈paddedWindow E.T pad := by
    rw [hET]; exact ⟨by linarith [(hW t ht).1],by linarith [(hW t ht).2]⟩
  have hW'' (t : ℝ) (ht : t∈Icc 0 h) : t₀-t∈paddedWindow E.T pad := by
    rw [sub_eq_add_neg]; exact hW' _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  let μ := markLaw E.f t₀
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  let w := fun y : Phase=>max b ‖x.2-y.2‖
  let B := futureMatrixKernel E t₀ h d q
  let F := fun y=>J y*(B x y)^n
  let D := C*τ*r^2*(q/(h*d^2))^n*(1+U)^4
  have hB := future_matrix_kernel_facts hE ht₀W hh hW'' hd hq
  have hBm : Measurable (B x) := by
    change Measurable (Function.uncurry B ∘ (fun y : Phase=>(x,y)))
    exact hB.1.comp (measurable_const.prodMk measurable_id)
  have hFm : Measurable F := hJm.mul (hBm.pow_const n)
  have hwm : Measurable w := measurable_const.max (measurable_const.sub measurable_snd).norm
  have hJ1 (y : Phase) : J y≤1 := (hJ y).2.trans (by unfold futureOneKernel; split <;> norm_num)
  have hFb (y : Phase) : 0≤F y ∧ F y≤(q/d^3)^n := by
    exact ⟨mul_nonneg (hJ y).1 (pow_nonneg (hB.2.2 x y).1 _), (mul_le_of_le_one_left (pow_nonneg (hB.2.2 x y).1 _) (hJ1 y)).trans
      (pow_le_pow_left₀ (hB.2.2 x y).1 (hB.2.2 x y).2 _)⟩
  have hD : 0≤D := by unfold D; positivity
  have hBins (k : ℕ) (hk : k∈Finset.range K) :
      (∫ y,if b*(2:ℝ)^k≤w y ∧ w y≤2*(b*(2:ℝ)^k) then F y else 0 ∂μ)≤D := by
    let b' := b*(2:ℝ)^k
    have hb' : 0<b' := by unfold b'; positivity
    have hbb' : b≤b' := by unfold b'; exact le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    by_cases hU' : b'≤U
    · have hroom : 2*r/(4*(4*b'))≤τ := by
        apply (div_le_iff₀ (by positivity : 0<4*(4*b'))).mpr
        have hh1 : r≤h*b := by unfold b; field_simp; exact hR
        nlinarith [mul_le_mul_of_nonneg_right hτ hb.le,mul_le_mul_of_nonneg_left hbb' hτ0.le]
      exact hbin E hE hET t₀ ht₀ h τ r v d q b' U hh hτ hd hq hr hv hb' hU'
        hrd hbb' hroom hW hsmall₁ hsmall₂ hsmall₃ x n hn J hJm hJ
    · have he : (fun y=>if b'≤w y ∧ w y≤2*b' then F y else 0)=0 := by
        funext y
        split
        · next hy => unfold F; rw [hJ0 y ((lt_of_not_ge hU').trans_le hy.1),zero_mul]; rfl
        · rfl
      change (∫ y,(fun y=>if b'≤w y ∧ w y≤2*b' then F y else 0) y ∂μ)≤D
      rw [he]
      change (∫ _ : Phase,(0:ℝ) ∂μ)≤D
      simp only [integral_zero]
      exact hD
  have h := future_velocity_bins μ b U ((q/d^3)^n) hb hU (by positivity) K hK w F
    (fun y=>le_max_left _ _) hFm hwm hFb (fun y hy=>by unfold F; rw [hJ0 y hy,zero_mul]) D hD hBins
  change (∫ y,F y ∂μ)≤_
  exact h.trans_eq (by unfold D; ring)
end ChaosF.Proofs
