module
public import ChaosF.Section5.Proofs.CoefClipAlgebra
public import ChaosF.Section5.Proofs.CoefTransfer

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Combine the three separately tested row estimates. This is
uniform over the clipping level and over the clipping map. -/
theorem coef_class_assemble {N : ℕ} (J D : Finset (Fin N))
    (A B : Fin N→Fin N→Phase) (U W : Fin N→Fin N→ℝ)
    (t b e z h Λ R : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) (hbR : b ≤ R*e)
    (hU : ∀ i∉D,∀ j≠i,0 ≤ U i j) (hW : ∀ i∉D,∀ j≠i,0 ≤ W i j)
    (hA : ∀ i∉D,∀ j≠i,‖A i j‖ ≤ U i j)
    (hB : ∀ i∉D,∀ j≠i,‖B i j‖ ≤ U i j ∧ ‖B i j‖ ≤ b)
    (hCap : ∀ i∉D,∀ j≠i,U i j ≤ z)
    (hsmall : ∀ i∉D,∀ j≠i,U i j ≤ t → ‖A i j-B i j‖ ≤ W i j)
    (hdeg : ∀ i∉D,(((J.erase i).filter (fun j=>t < U i j)).card:ℝ) ≤ Λ)
    (hbig : ∑ i∈Dᶜ,∑ j∈(J.erase i).filter (fun j=>t < U i j),U i j^2 ≤ Λ*h)
    (hout : ∀ i∉D,‖∑ j∈J.erase i,B i j‖ ≤ Λ*e)
    (houtSq : ∑ i∈Dᶜ,‖∑ j∈J.erase i,B i j‖^2 ≤ Λ*h)
    (hnear : ∀ i∉D,∑ j∈J.erase i,W i j ≤ Λ*(t+b))
    (hnearSq : ∑ i∈Dᶜ,(∑ j∈J.erase i,W i j)^2 ≤ Λ*h) :
    ∀ ell : ℝ,0 ≤ ell → ∀ g : Phase→Phase×ℝ,IsClip ell t g →
      (∀ i∈Dᶜ,‖∑ j∈J.erase i,g (A i j)‖ ≤ (3+2*R)*Λ*min (ell+t+e) (z+t+e)) ∧
      ∑ i∈Dᶜ,‖∑ j∈J.erase i,g (A i j)‖^2 ≤ 18*Λ^2*h := by
  classical
  intro ell hell g hg
  have hΛ0 : 0 ≤ Λ := by linarith
  have hrow (i : Fin N) (hi : i∈Dᶜ) := coef_clip_row (J.erase i) (A i) (B i) (U i) (W i) t b ell z Λ ht hb hell hz hΛ0
    (fun j hj=>hU i (mem_compl.mp hi) j (mem_erase.mp hj).1)
    (fun j hj=>hW i (mem_compl.mp hi) j (mem_erase.mp hj).1)
    (fun j hj=>hA i (mem_compl.mp hi) j (mem_erase.mp hj).1)
    (fun j hj=>hB i (mem_compl.mp hi) j (mem_erase.mp hj).1)
    (fun j hj=>hCap i (mem_compl.mp hi) j (mem_erase.mp hj).1)
    (fun j hj=>hsmall i (mem_compl.mp hi) j (mem_erase.mp hj).1)
    (hdeg i (mem_compl.mp hi)) g hg
  refine ⟨?_,?_⟩
  · intro i hi
    have h := (hrow i hi).1
    have h1 := hout i (mem_compl.mp hi)
    have h2 := hnear i (mem_compl.mp hi)
    have h3 := mul_le_mul_of_nonneg_left hbR hΛ0
    have h4 := mul_le_mul_of_nonneg_left (min_le_left (2*(ell+t)+b) (z+b)) hΛ0
    have h5 := mul_le_mul_of_nonneg_left (min_le_right (2*(ell+t)+b) (z+b)) hΛ0
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (3+2*R)*Λ)]
    apply le_min <;> nlinarith only [h,h1,h2,h3,h4,h5,
      mul_nonneg hΛ0 (mul_nonneg hR (add_nonneg hell ht)),
      mul_nonneg hΛ0 (mul_nonneg hR (add_nonneg hz ht)),
      mul_nonneg hΛ0 he,mul_nonneg hΛ0 hz,mul_nonneg hΛ0 ht,mul_nonneg hΛ0 hell]
  · have hsum := sum_le_sum (fun i hi=>(hrow i hi).2)
    simp_rw [mul_add,←mul_assoc,sum_add_distrib,←mul_sum] at hsum
    have he := mul_le_mul_of_nonneg_left houtSq (show 0 ≤ (3:ℝ) by norm_num)
    have hb := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 12*Λ by positivity)
    have hn := mul_le_mul_of_nonneg_left hnearSq (show 0 ≤ (3:ℝ) by norm_num)
    have hΛh : Λ*h ≤ Λ^2*h := by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ hΛ0) hh]
    nlinarith only [hsum,he,hb,hn,hΛh]

end ChaosF.Proofs
