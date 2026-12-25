module
public import ChaosF.Section4.Proofs.ContactWeightedDeriv

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_weighted_DHg_sum {ι : Type*} [Fintype ι] (θ : ι→ℝ→ℝ) (hθ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (θ j))
    (γ : Pos→ℝ) (A r L Cθ : ℝ) (hA : 0≤A) (hL : 0≤L) (hCθ : 0≤Cθ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγ0 : ∀ v,0≤γ v) (hγ' : ∀ n≤3,∀ v,‖iteratedFDeriv ℝ n γ v‖≤A^n*γ v)
    (s t : ι→ℝ) (y : ι→Pos) (u : ℝ) (hu : ∀ j,s j≠u ∧ t j≠u)
    (hθ0 : ∀ j,0≤θ j u ∧ θ j u≤1) (hθ' : ∀ j,|deriv (θ j) u|≤Cθ)
    (ht : ∀ j∈contactRight s t u,|r⁻¹*(t j-u)|≤L)
    (x v : Pos) :
    ‖Work.DHg (contact_test s t (contactWeightedFactor θ γ r t y)) u x v‖≤
      (Cθ*(A+6*L)^2+72*|r⁻¹| *L+12*|r⁻¹| *A)*
      contact_test s t (fun j p=>contact_factor γ r (t j) (y j) p.1 p.2) u (x,v) := by
  let F := contactWeightedFactor θ γ r t y
  let F₀ : ι→ℝ×Phase→ℝ := fun j p=>contact_factor γ r (t j) (y j) p.1 p.2
  let I := contactRight s t u
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := contact_weighted_smooth θ hθ γ hγ r t y
  have hF₀ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F₀ j) := fun j=>contact_factor_smooth γ hγ r (t j) (y j)
  have hγ₁ (w : Pos) : ‖fderiv ℝ γ w‖≤A*γ w := by simpa using hγ' 1 (by omega) w
  change ‖Work.DHg (contact_test s t F) u x v‖≤_
  rw [contact_DHg_active_sum s t F hF u x v hu]
  refine (norm_sum_le I (fun j=>Work.DHg (fun w z=>F j (w,z)) u x v)).trans ?_
  change (∑ j∈I,‖Work.DHg (fun w z=>F j (w,z)) u x v‖)≤
    (Cθ*(A+6*L)^2+72*|r⁻¹| *L+12*|r⁻¹| *A)*∑ j∈I,F₀ j (u,(x,v))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hpos : 0≤F₀ j (u,(x,v)) := mul_nonneg (hγ0 v) (cbBetaVec_pos _).le
  have hD : ‖Work.DHg (contact_factor γ r (t j) (y j)) u x v‖ ≤
      (72*|r⁻¹| *L+12*|r⁻¹| *A)*F₀ j (u,(x,v)) := (contact_factor_DHg_bound γ A hA hγ hγ0 hγ₁ r (t j) u (y j) x v).trans
    (mul_le_mul_of_nonneg_right (by have hh := mul_le_mul_of_nonneg_left (ht j hj) (show 0≤72*|r⁻¹| by positivity); linarith) hpos)
  have hdiff : DifferentiableAt ℝ (fun h : ℝ=>Work.Hg (fun w z=>F₀ j (w,z)) (u+h) (x+h•v) v) 0 :=
    ((contact_Hg_smooth (F₀ j) (hF₀ j)).comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun h : ℝ=>(u+h,(x+h•v,v))) by fun_prop)).differentiable (by simp) 0
  have hH := contact_weighted_vel_one (fun (_:ι) (_:ℝ)=>(1:ℝ)) γ A r L hA hL hγ hγ0 hγ' t y j u
    (by norm_num) (ht j hj) x v 2 (by omega)
  simp only [contactWeightedFactor,one_mul] at hH
  have hH' : ‖Work.Hg (contact_factor γ r (t j) (y j)) u x v‖≤(A+6*L)^2*F₀ j (u,(x,v)) :=
    (contact_Hg_norm _ _ _ _).le.trans hH
  change ‖Work.DHg (fun w z=>θ j w*F₀ j (w,z)) u x v‖≤_
  rw [contact_DHg_time_mul (θ j) (fun w z=>F₀ j (w,z)) u x v
    ((hθ j).differentiable (by simp)).differentiableAt hdiff]
  calc
    _ ≤ ‖deriv (θ j) u • Work.Hg (fun w z=>F₀ j (w,z)) u x v‖+
      ‖θ j u • Work.DHg (fun w z=>F₀ j (w,z)) u x v‖ := ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ Cθ*((A+6*L)^2*F₀ j (u,(x,v)))+
      1*((72*|r⁻¹| *L+12*|r⁻¹| *A)*F₀ j (u,(x,v))) := by
      refine add_le_add ((contact_bilinear_smul_norm (deriv (θ j) u) (Work.Hg (fun w z=>F₀ j (w,z)) u x v)).trans ?_) ((contact_bilinear_smul_norm (θ j u) (Work.DHg (fun w z=>F₀ j (w,z)) u x v)).trans ?_)
      · exact mul_le_mul (hθ' j) hH' (ContinuousLinearMap.opNorm_nonneg _) hCθ
      · rw [abs_of_nonneg (hθ0 j).1]; exact mul_le_mul (hθ0 j).2 hD (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ = _ := by ring
end ChaosF.Proofs
