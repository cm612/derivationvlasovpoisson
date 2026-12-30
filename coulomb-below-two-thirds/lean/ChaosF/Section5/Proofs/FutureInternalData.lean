module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureInternalScaleData

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3

set_option maxHeartbeats 650000 in
/-- Actual probability kernels for a fixed valid past bin. The future
kernel is the same one used by the exterior event. -/
theorem future_internal_data (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C d₀ : ℝ,0<C ∧ 0<d₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ h τ y r u V b : ℝ,0<h → h≤τ → 2*h+2*τ≤d₀ →
      (∀ w∈Icc (-(2*τ)) (2*τ),t₀+w∈paddedWindow T (pad/2)) →
      0<y → 0<r → 0<u → 1≤V → y≤h*u →
      let μ := markLaw E.f t₀
      let J := futureVisitMask E t₀ (2*τ) r V b V
      let P := futureOneKernel E t₀ (2*h) y u true true
      let D := futureJointSameKernel E t₀ h τ y r u
      let E₂ := futureJointKernel E t₀ (2*h) (2*τ) y r u V
      FuturePairTest μ J (C*V*τ*r^2) ∧
      FuturePairTest μ P (C*h*y^2*u^4) ∧
      FuturePairTest μ D (C*(min y r)^2*max y r*u^3) ∧
      FutureJointTestData μ E₂ (C*(min y r)^2*max y r*u^2*V) := by
  obtain ⟨C,hC,hOne⟩ := future_one_mean T pad Cf cf hp hT hcf
  obtain ⟨D,d₀,hD,hd₀,hSame⟩ := future_joint_same_kernel_mean T pad Cf cf hp hT hcf
  obtain ⟨F,d₁,hF,hd₁,hJoint⟩ := future_joint_kernel_mean T pad Cf cf hp hT
  let C' := 2*C+D+F
  have hC' : 0<C' := by positivity
  refine ⟨C',min d₀ d₁,hC',lt_min hd₀ hd₁,?_⟩
  intro E hE hET t₀ ht₀ h τ y r u V b hh hτ hsmall hW hy hr hu hV hyu
  let μ := markLaw E.f t₀
  let J := futureVisitMask E t₀ (2*τ) r V b V
  let P := futureOneKernel E t₀ (2*h) y u true true
  let D' := futureJointSameKernel E t₀ h τ y r u
  let E₂ := futureJointKernel E t₀ (2*h) (2*τ) y r u V
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  have hW' (w : ℝ) (hw : w∈Icc (-(2*τ)) (2*τ)) : t₀+w∈paddedWindow E.T pad := by
    have h := hW w hw; rw [hET]; exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hWp (w : ℝ) (hw : w∈Icc (-(2*h)) (2*h)) : t₀+w∈paddedWindow T (pad/2) :=
    hW w ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hWp' (w : ℝ) (hw : w∈Icc (-(2*h)) (2*h)) : t₀+w∈paddedWindow E.T pad :=
    hW' w ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hWj (w : ℝ) (hw : w∈Icc (-(2*h)) (2*τ)) : t₀+w∈paddedWindow T (pad/2) := hW w ⟨by linarith [hw.1],hw.2⟩
  have hWj' (w : ℝ) (hw : w∈Icc (-(2*h)) (2*τ)) : t₀+w∈paddedWindow E.T pad := hW' w ⟨by linarith [hw.1],hw.2⟩
  have hτ0 : 0<τ := hh.trans_le hτ
  have hV0 : 0<V := zero_lt_one.trans_le hV
  have hJf := future_visit_mask_facts hE ht₀W (by positivity : 0≤2*τ) hW' r V b V
  have hPf := future_one_kernel_facts hE ht₀W (by positivity : 0≤2*h) hWp' y u true true
  have hJb (x z : Phase) : 0≤J x z ∧ J x z≤1 := ⟨(hJf.2.2.1 x z).1,(hJf.2.2.1 x z).2.trans (by unfold futureOneKernel; split <;> norm_num)⟩
  have hJmean (x : Phase) : ∫ z,J x z ∂μ≤C'*V*τ*r^2 := by
    have hmap : Measurable (fun z : Phase=>(x,z)) := measurable_const.prodMk measurable_id
    have hm := hJf.1.comp hmap
    have hOneM := (future_one_kernel_facts hE ht₀W (by positivity : 0≤2*τ) hW' r V false false).1.comp hmap
    have hOneB := (future_one_kernel_facts hE ht₀W (by positivity : 0≤2*τ) hW' r V false false).2.2 x
    have hmono : (∫ z,J x z ∂μ)≤∫ z,futureOneKernel E t₀ (2*τ) r V false false x z ∂μ :=
      integral_mono (visit_integrable_bounded μ _ hm 1 (hJb x)) (visit_integrable_bounded μ _ hOneM 1 hOneB) (fun z=>(hJf.2.2.1 x z).2)
    have hj := hOne E hE hET t₀ ht₀ (2*τ) (by positivity) hW r V hr hV0 false false x
    simp only [Bool.false_eq_true,if_false,mul_one] at hj
    refine hmono.trans (hj.trans ?_)
    calc
      _ = (2*C)*V*τ*r^2 := by ring
      _ ≤ _ := by gcongr; unfold C'; linarith
  have hPmean (x : Phase) : ∫ z,P x z ∂μ≤C'*h*y^2*u^4 := by
    have hj := hOne E hE hET t₀ ht₀ (2*h) (by positivity) hWp y u hy hu true true x
    simp at hj
    exact hj.trans (by calc
      _ = (2*C)*h*y^2*u^4 := by ring
      _ ≤ _ := by gcongr; unfold C'; linarith)
  have hDm := future_joint_same_kernel_meas hE ht₀W hh.le hτ hWj' y r u
  have hDb := future_joint_same_kernel_bounds E t₀ h τ y r u
  have hDmean (x : Phase) : ∫ z,D' x z ∂μ≤C'*(min y r)^2*max y r*u^3 :=
    (hSame E hE hET t₀ ht₀ h τ hh hτ (hsmall.trans (min_le_left _ _)) hWj x y r u hy hr hu hyu).trans (by gcongr; unfold C'; linarith)
  have hEm := future_joint_kernel_meas hE ht₀W (by positivity : 0≤2*h) (by positivity : 0≤2*τ) hWj' y r u V
  have hEb := future_joint_kernel_bounds E t₀ (2*h) (2*τ) y r u V
  have hEmean (x z : Phase) : ∫ w,E₂ x z w ∂μ≤C'*(min y r)^2*max y r*u^2*V :=
    (hJoint E hE hET t₀ ht₀ (2*h) (2*τ) (by positivity) (by positivity) (hsmall.trans (min_le_right _ _)) hWj x z y r u V hy hr hu hV0).trans (by gcongr; unfold C'; linarith)
  exact ⟨⟨by positivity,hJf.1,hJb,hJmean⟩,⟨by positivity,hPf.1,hPf.2.2,hPmean⟩,
    ⟨by positivity,hDm,hDb,hDmean⟩,⟨by positivity,hEm,hEb,hEmean⟩⟩
end ChaosF.Proofs
