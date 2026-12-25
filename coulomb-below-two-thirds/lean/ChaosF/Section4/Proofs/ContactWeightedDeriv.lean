module
public import ChaosF.Section4.Proofs.ContactGatedBounds
public import ChaosF.Section4.Proofs.ContactActivation
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_bilinear_smul_norm (c : ℝ) (L : Pos →L[ℝ] Pos →L[ℝ] ℝ) :
    ‖c • L‖ ≤ |c| *‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  change ‖c * L x y‖ ≤ |c| *‖L‖*‖x‖*‖y‖
  rw [norm_mul,Real.norm_eq_abs c]
  have h := ((L x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg y))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans_eq (by ring)

noncomputable def contactWeightedFactor {ι : Type*} (θ : ι→ℝ→ℝ) (γ : Pos→ℝ)
    (r : ℝ) (t : ι→ℝ) (y : ι→Pos) (j : ι) (p : ℝ×Phase) : ℝ :=
  θ j p.1*contact_factor γ r (t j) (y j) p.1 p.2

theorem contact_weighted_smooth {ι : Type*} (θ : ι→ℝ→ℝ) (hθ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (θ j))
    (γ : Pos→ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (r : ℝ) (t : ι→ℝ) (y : ι→Pos) (j : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (contactWeightedFactor θ γ r t y j) :=
  ((hθ j).comp contDiff_fst).mul (contact_factor_smooth γ hγ r (t j) (y j))

theorem contact_weighted_vel_one {ι : Type*} (θ : ι→ℝ→ℝ) (γ : Pos→ℝ)
    (A r L : ℝ) (hA : 0≤A) (hL : 0≤L) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγ0 : ∀ v,0≤γ v) (hγ' : ∀ n≤3,∀ v,‖iteratedFDeriv ℝ n γ v‖≤A^n*γ v)
    (t : ι→ℝ) (y : ι→Pos) (j : ι) (u : ℝ) (hθ : 0≤θ j u) (ht : |r⁻¹*(t j-u)|≤L)
    (x v : Pos) (q : ℕ) (hq : q≤3) :
    ‖iteratedFDeriv ℝ q (fun w=>contactWeightedFactor θ γ r t y j (u,(x,w))) v‖ ≤
      (A+6*L)^q*contactWeightedFactor θ γ r t y j (u,(x,v)) := by
  let b := fun w : Pos=>contact_spatial r (t j) (y j) u (x,w)
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := by unfold b contact_spatial; exact cbBetaVec_smooth.comp (by fun_prop)
  have hb0 : ∀ w,0≤b w := fun _=>(cbBetaVec_pos _).le
  have h := cb_relative_mul γ b A (6*L) hA (by positivity) hγ hb hγ0 hb0 hγ'
    (fun n hn z => (contact_spatial_vel r (t j) u (y j) x z n hn).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ht (by norm_num)) _) (hb0 z))) q hq v
  change ‖iteratedFDeriv ℝ q (fun w=>θ j u • (γ w*b w)) v‖≤(A+6*L)^q*(θ j u*(γ v*b v))
  rw [iteratedFDeriv_const_smul_apply' ((hγ.mul hb).contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ]
  exact (mul_le_mul_of_nonneg_left h hθ).trans_eq (by ring)

theorem contact_weighted_vel_sum {ι : Type*} [Fintype ι] (θ : ι→ℝ→ℝ) (hθ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (θ j))
    (γ : Pos→ℝ) (A r L : ℝ) (hA : 0≤A) (hL : 0≤L) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγ0 : ∀ v,0≤γ v) (hγ' : ∀ n≤3,∀ v,‖iteratedFDeriv ℝ n γ v‖≤A^n*γ v)
    (s t : ι→ℝ) (y : ι→Pos) (u : ℝ) (hθ0 : ∀ j,0≤θ j u)
    (ht : ∀ j∈contactRight s t u,|r⁻¹*(t j-u)|≤L)
    (x v : Pos) (q : ℕ) (hq : q≤3) :
    ‖iteratedFDeriv ℝ q (fun w=>contact_test s t (contactWeightedFactor θ γ r t y) u (x,w)) v‖ ≤
      (A+6*L)^q*contact_test s t (contactWeightedFactor θ γ r t y) u (x,v) := by
  unfold contact_test
  apply cb_relative_sum
  · intro j hj
    exact (contact_weighted_smooth θ hθ γ hγ r t y j).comp (by fun_prop)
  · intro j hj n hn w
    exact contact_weighted_vel_one θ γ A r L hA hL hγ hγ0 hγ' t y j u (hθ0 j) (ht j hj) x w n hn
  · exact hq

theorem contact_weighted_XAg_sum {ι : Type*} [Fintype ι] (θ : ι→ℝ→ℝ) (hθ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (θ j))
    (γ : Pos→ℝ) (A r L : ℝ) (hA : 0≤A) (hL : 0≤L) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγ0 : ∀ v,0≤γ v) (hγ' : ∀ v,‖fderiv ℝ γ v‖≤A*γ v)
    (s t : ι→ℝ) (y : ι→Pos) (u : ℝ) (hθ0 : ∀ j,0≤θ j u)
    (ht : ∀ j∈contactRight s t u,|r⁻¹*(t j-u)|≤L)
    (x v : Pos) :
    ‖fderiv ℝ (fun x=>Work.Ag (contact_test s t (contactWeightedFactor θ γ r t y)) u x v) x‖≤
      (36*L+6*A)*|r⁻¹| *contact_test s t (contactWeightedFactor θ γ r t y) u (x,v) := by
  let I := contactRight s t u
  let F := contactWeightedFactor θ γ r t y
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := contact_weighted_smooth θ hθ γ hγ r t y
  have he : (fun x=>Work.Ag (contact_test s t F) u x v)=
      fun x=>Work.Ag (fun w z=>∑ j∈I,F j (w,z)) u x v := by
    funext w; unfold Work.Ag; rfl
  change ‖fderiv ℝ (fun x=>Work.Ag (contact_test s t F) u x v) x‖≤_
  rw [he,contact_XAg_sum I F hF]
  refine (norm_sum_le I (fun j=>fderiv ℝ (fun x=>Work.Ag (fun w z=>F j (w,z)) u x v) x)).trans ?_
  change (∑ j∈I, ‖fderiv ℝ (fun x=>Work.Ag (fun w z=>F j (w,z)) u x v) x‖)≤
    (36*L+6*A)*|r⁻¹| *∑ j∈I,F j (u,(x,v))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h := contact_factor_XAg_bound γ A hA hγ hγ0 hγ' r (t j) u (y j) x v
  have hb : ‖fderiv ℝ (fun x=>Work.Ag (contact_factor γ r (t j) (y j)) u x v) x‖ ≤
      (36*L+6*A)*|r⁻¹| *contact_factor γ r (t j) (y j) u (x,v) := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 36*|r⁻¹*(t j-u)|+6*A≤36*L+6*A by linarith [ht j hj]) (abs_nonneg _))
      (mul_nonneg (hγ0 v) (cbBetaVec_pos _).le))
  simp only [F,contactWeightedFactor,contact_Ag_time_mul]
  change ‖fderiv ℝ ((θ j u) • (fun x=>Work.Ag (fun w z=>contact_factor γ r (t j) (y j) w z) u x v)) x‖≤_
  rw [fderiv_const_smul_field,Pi.smul_apply]
  refine (contact_bilinear_smul_norm (θ j u) (fderiv ℝ (fun x=>Work.Ag (fun w z=>contact_factor γ r (t j) (y j) w z) u x v) x)).trans ?_
  rw [abs_of_nonneg (hθ0 j)]
  exact (mul_le_mul_of_nonneg_left hb (hθ0 j)).trans_eq (by unfold contact_factor; ring)

end ChaosF.Proofs
