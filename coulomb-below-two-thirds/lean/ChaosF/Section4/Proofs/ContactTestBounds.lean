module
public import ChaosF.Section4.Proofs.ContactWindowSum
public import ChaosF.Section4.Proofs.ContactTransportBound
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Topology Classical Metric
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_Ag_fun_smooth (F : ℝ×Phase→ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (u : ℝ) (v : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => Work.Ag (fun u z => F (u,z)) u x v) :=
  (contact_Ag_smooth F hF).comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => (u,(x,v))) by fun_prop)

theorem contact_XAg_sum {ι : Type*} (A : Finset ι) (F : ι→ℝ×Phase→ℝ)
    (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j)) (u : ℝ) (x v : Pos) :
    fderiv ℝ (fun x=>Work.Ag (fun u z=>∑ j∈A,F j (u,z)) u x v) x =
      ∑ j∈A,fderiv ℝ (fun x=>Work.Ag (fun u z=>F j (u,z)) u x v) x := by
  simp_rw [contact_Ag_sum A F hF]
  exact fderiv_fun_sum (fun j hj=>((contact_Ag_fun_smooth (F j) (hF j) u v).differentiable (by simp)).differentiableAt)

/-- Mixed derivative of the active sum, with no multiplicity loss. -/
theorem contact_test_XAg_bound {ι : Type*} [Fintype ι] (s t : ι→ℝ) (y : ι→Pos)
    (γ : Pos→ℝ) (A r L : ℝ) (hA : 0≤A) (hL : 0≤L)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγ0 : ∀ v,0≤γ v)
    (hγ' : ∀ v,‖fderiv ℝ γ v‖≤A*γ v)
    (u : ℝ) (hwin : ∀ j,s j≤u → u<t j → |r⁻¹*(t j-u)|≤L)
    (x v : Pos) :
    ‖fderiv ℝ (fun x => Work.Ag (contact_test s t
      (fun j p=>contact_factor γ r (t j) (y j) p.1 p.2)) u x v) x‖ ≤
       (36*L+6*A)* |r⁻¹| *contact_test s t
        (fun j p=>contact_factor γ r (t j) (y j) p.1 p.2) u (x,v) := by
  let F : ι→ℝ×Phase→ℝ := fun j p=>contact_factor γ r (t j) (y j) p.1 p.2
  let I := contactRight s t u
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j=>contact_factor_smooth γ hγ r (t j) (y j)
  change ‖fderiv ℝ (fun x=>Work.Ag (contact_test s t F) u x v) x‖≤_
  have he : (fun x=>Work.Ag (contact_test s t F) u x v) =
      fun x=>Work.Ag (fun w z=>∑ j∈I,F j (w,z)) u x v := by
    funext w
    unfold Work.Ag
    rfl
  rw [he,contact_XAg_sum I F hF]
  refine (norm_sum_le I (fun j=>fderiv ℝ (fun x=>Work.Ag (fun u z=>F j (u,z)) u x v) x)).trans ?_
  change ∑ j∈I,‖fderiv ℝ (fun x=>Work.Ag (fun u z=>F j (u,z)) u x v) x‖ ≤
    (36*L+6*A)* |r⁻¹| * ∑ j∈I,F j (u,(x,v))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨_,hs,ht⟩ := Finset.mem_filter.mp hj
  have h := contact_factor_XAg_bound γ A hA hγ hγ0 hγ' r (t j) u (y j) x v
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [hwin j hs ht]) (abs_nonneg _))
    (mul_nonneg (hγ0 v) (cbBetaVec_pos _).le))

/-- A uniform mixed derivative bound on the box gives precisely the
spatial Lipschitz estimate needed by the work split. -/
theorem contact_Ag_spatial_lip (g : ℝ→Phase→ℝ) (u : ℝ) (v : Pos) (M R : ℝ)
    (hg : Differentiable ℝ (fun x=>Work.Ag g u x v))
    (hM : ∀ x,‖x‖≤R → ‖fderiv ℝ (fun x=>Work.Ag g u x v) x‖≤M)
    {x y : Pos} (hx : ‖x‖≤R) (hy : ‖y‖≤R) :
    ‖Work.Ag g u x v-Work.Ag g u y v‖≤M*‖x-y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s:=closedBall (0:Pos) R) (f:=fun x=>Work.Ag g u x v)
    (fun w hw=>hg w) (fun w hw=>hM w (by simpa [mem_closedBall,dist_zero_right] using hw))
    (convex_closedBall _ _) (x:=y) (y:=x)
    (by simpa [mem_closedBall,dist_zero_right] using hy) (by simpa [mem_closedBall,dist_zero_right] using hx)
  exact h

end ChaosF.Proofs
