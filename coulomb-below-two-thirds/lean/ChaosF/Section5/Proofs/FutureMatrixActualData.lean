module
public import ChaosF.Section5.Proofs.FutureScaleSetup
public import ChaosF.Section5.Proofs.FutureMatrixTupleData

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S3 Filter

set_option maxHeartbeats 600000 in
/-- Uniform tuple data for the full-horizon testing kernels. The mixed
moment theorem at n=0 also supplies the marginal visit mean. -/
theorem future_matrix_actual_data (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C D h₀ : ℝ,0<C ∧ 0<D ∧ 0<h₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ h τ r v d q U : ℝ,0<h → h≤τ → h≤h₀ → 0<d → d≤1 →
      0≤q → 0<r → 0<v → d/h≤U → 2*r≤d/h → r≤d →
      (∀ t∈Icc (-(2*τ)) (2*τ),t₀+t∈paddedWindow T (pad/2)) →
      max 1 Cf*(2*τ)≤1/64 → Cf*(h+τ)^2≤1/16 → Cf*τ^2≤1/16 →
      ∀ K : ℕ,U/(d/h)<(2:ℝ)^K →
        let B₀ := q/(h*d^2)
        let L := C*(K:ℝ)*τ*r^2*(1+U)^4
        FutureMatrixData (markLaw E.f t₀) (futureVisitMask E t₀ τ r v (d/h) U)
          (futureMatrixKernel E t₀ h d q) (q/d^3) L
          (D*q*(1+|Real.log d|)) (D*(1+|Real.log d|)^2*q*B₀) (L*B₀) (L*B₀^2) := by
  obtain ⟨C,hC,hMix⟩ := future_mixed_rows T pad Cf cf hp hT hcf
  obtain ⟨D,h₀,hD,hh₀,hMom⟩ := future_matrix_moments T pad Cf cf hp hT hcf
  refine ⟨C,D,h₀,hC,hD,hh₀,?_⟩
  intro E hE hET t₀ ht₀ h τ r v d q U hh hτ hh0 hd hd1 hq hr hv hU hrd hR hW hs₁ hs₂ hs₃ K hK
  let B₀ := q/(h*d^2)
  let L := C*(K:ℝ)*τ*r^2*(1+U)^4
  let J := futureVisitMask E t₀ τ r v (d/h) U
  let B := futureMatrixKernel E t₀ h d q
  have hτ0 : 0<τ := hh.trans_le hτ
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  have hW' (t : ℝ) (ht : t∈Icc (-τ) τ) : t₀+t∈paddedWindow E.T pad := by
    have h := hW t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [hET]; exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hpast (t : ℝ) (ht : t∈Icc 0 h) : t₀-t∈paddedWindow T (pad/2) := by
    rw [sub_eq_add_neg]
    exact hW _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hpast' (t : ℝ) (ht : t∈Icc 0 h) : t₀-t∈paddedWindow E.T pad := by
    rw [hET]; exact ⟨by linarith [(hpast t ht).1],by linarith [(hpast t ht).2]⟩
  have hJ := future_visit_mask_facts hE ht₀W hτ0.le hW' r v (d/h) U
  have hB := future_matrix_kernel_facts hE ht₀W hh hpast' hd hq
  have hM (x : Phase) (n : ℕ) (hn : n≤2) :
      ∫ y,J x y*(B x y)^n ∂markLaw E.f t₀≤L*B₀^n := by
    have hmap : Measurable (fun y : Phase=>(x,y)) := measurable_const.prodMk measurable_id
    have hm := hJ.1.comp hmap
    have hr := hMix E hE hET t₀ ht₀ h τ r v d q U hh hτ hd hq hr hv hU hrd hR hW hs₁ hs₂ hs₃ x n hn
      (J x) hm (hJ.2.2.1 x) (hJ.2.2.2 x) K hK
    exact hr.trans_eq (by unfold L B₀; ring)
  change FutureMatrixData _ J B (q/d^3) L _ _ (L*B₀) (L*B₀^2)
  refine ⟨by positivity,by unfold L; positivity,by positivity,by positivity,
    by unfold L B₀; positivity,by unfold L B₀; positivity,
    hJ.1,hB.1,hJ.2.1,hB.2.1,?_,hB.2.2,?_,?_,?_,?_,?_⟩
  · intro x y
    exact ⟨(hJ.2.2.1 x y).1,(hJ.2.2.1 x y).2.trans (by unfold futureOneKernel; split <;> norm_num)⟩
  · intro x; simpa only [pow_zero,mul_one] using hM x 0 (by norm_num)
  · intro x; exact (hMom E hE hET t₀ ht₀ h d q hh hh0 hd hd1 hq hpast x).1
  · intro x
    have he := (hMom E hE hET t₀ ht₀ h d q hh hh0 hd hd1 hq hpast x).2
    exact he.trans_eq (by ring)
  · intro x; simpa only [pow_one] using hM x 1 (by norm_num)
  · intro x; exact hM x 2 (by norm_num)
end ChaosF.Proofs
