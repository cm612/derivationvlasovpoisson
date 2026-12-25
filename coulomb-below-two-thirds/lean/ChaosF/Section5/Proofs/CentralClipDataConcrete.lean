module
public import ChaosF.Section5.Proofs.CentralClipConcrete

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_clip_data_concrete {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ, CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C := by
  obtain ⟨L,hL,hLips⟩ := central_chic_sq_lip hχ
  let α := fun x : Phase => chiC χ x ^ 2
  have ha (x : Phase) : 0≤α x ∧ α x≤1 := by
    have h := central_chic_range hχ x
    exact ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩
  have hzero (x : Phase) (hx : 2≤‖x‖) : α x=0 := by
    simp [α,central_chic_outer hχ x hx]
  have hθ (x : Phase) : theta χ 1 x=1-α x := by simp [theta,α]
  have hφ (x : Phase) : (clipPhi χ 1 x).1=α x • x := by simp [clipPhi,α]
  have hbound (x : Phase) : ‖α x • x‖≤2*centralCapNorm x := by
    by_cases hx : 2≤‖x‖
    · rw [hzero x hx,zero_smul,norm_zero]; positivity [central_cap_nonneg x]
    rw [norm_smul,Real.norm_of_nonneg (ha x).1]
    have hb := mul_le_of_le_one_left (norm_nonneg x) (ha x).2
    unfold centralCapNorm
    by_cases hx1 : ‖x‖≤1
    · rw [min_eq_right hx1]; linarith [norm_nonneg x]
    · rw [min_eq_left (le_of_not_ge hx1)]; linarith
  refine ⟨4+2*L,⟨by linarith,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    rw [hθ]
    constructor <;> linarith [(ha x).1,(ha x).2]
  · intro x hx
    rw [hθ]; simp [α,central_chic_inner hχ x hx]
  · intro x hx
    rw [hφ]; simp [α,central_chic_inner hχ x hx]
  · intro x
    rw [hφ]; exact hbound x
  · intro x y
    rw [hθ,hθ,show 1-α x-(1-α y)=α y-α x by ring,abs_sub_comm]
    have hb := hLips x y
    have h1 : |α x-α y|≤1 := abs_le.mpr ⟨by linarith [(ha x).1,(ha y).2],by linarith [(ha x).2,(ha y).1]⟩
    unfold centralCapNorm
    by_cases hh : ‖x-y‖≤1
    · rw [min_eq_right hh]
      exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · rw [min_eq_left (le_of_not_ge hh),mul_one]; linarith
  · intro x y
    rw [hφ,hφ]
    have hlocal (x y : Phase) (hx : ‖x‖≤2) : ‖α x • x-α y • y‖≤(1+2*L)*‖x-y‖ := by
      rw [show α x • x-α y • y = (α x-α y) • x+α y • (x-y) by rw [sub_smul,smul_sub]; abel]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (ha y).1]
      have h1 := mul_le_mul (hLips x y) hx (norm_nonneg _) (by positivity : 0≤L*‖x-y‖)
      have h2 := mul_le_of_le_one_left (norm_nonneg (x-y)) (ha y).2
      change |α x-α y| *‖x‖≤L*‖x-y‖*2 at h1
      nlinarith only [h1,h2]
    have hlip : ‖α x • x-α y • y‖≤(1+2*L)*‖x-y‖ := by
      by_cases hx : ‖x‖≤2
      · exact hlocal x y hx
      by_cases hy : ‖y‖≤2
      · rw [norm_sub_rev (α x • x) (α y • y),norm_sub_rev x y]; exact hlocal y x hy
      rw [hzero x (le_of_not_ge hx),hzero y (le_of_not_ge hy),zero_smul,zero_smul,sub_self,norm_zero]
      positivity
    unfold centralCapNorm
    by_cases hh : ‖x-y‖≤1
    · rw [min_eq_right hh]; exact hlip.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · rw [min_eq_left (le_of_not_ge hh),mul_one]
      have hb (z : Phase) := (hbound z).trans (mul_le_mul_of_nonneg_left (central_cap_le_one z) (by norm_num))
      exact (norm_sub_le _ _).trans (by linarith [hb x,hb y])

end ChaosF.Proofs
