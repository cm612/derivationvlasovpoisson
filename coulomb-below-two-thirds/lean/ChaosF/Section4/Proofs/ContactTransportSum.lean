module
public import ChaosF.Section4.Proofs.ContactTestBounds
public import ChaosF.Section4.Proofs.ContactActivation

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Topology Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Away from all switch times the active set is locally constant on an
ordinary two-sided neighbourhood. -/
theorem contact_active_eventual {ι : Type*} [Fintype ι] (s t : ι→ℝ) (u : ℝ)
    (hu : ∀ j,s j≠u ∧ t j≠u) :
    ∀ᶠ w in 𝓝 u, contactRight s t w = contactRight s t u := by
  have h (j : ι) : ∀ᶠ w in 𝓝 u,(s j≤w ↔ s j≤u) ∧ (w<t j ↔ u<t j) := by
    by_cases h₁ : s j<u <;> by_cases h₂ : u<t j
    · filter_upwards [Ioi_mem_nhds h₁,Iio_mem_nhds h₂] with w hw hw'
      exact ⟨iff_of_true hw.le h₁.le,iff_of_true hw' h₂⟩
    · have ht : t j<u := lt_of_le_of_ne (le_of_not_gt h₂) (hu j).2
      filter_upwards [Ioi_mem_nhds h₁,Ioi_mem_nhds ht] with w hw hw'
      exact ⟨iff_of_true hw.le h₁.le,iff_of_false (not_lt.mpr hw'.le) h₂⟩
    · have hs : u<s j := lt_of_le_of_ne (le_of_not_gt h₁) (hu j).1.symm
      filter_upwards [Iio_mem_nhds hs,Iio_mem_nhds h₂] with w hw hw'
      exact ⟨iff_of_false (not_le.mpr hw) (not_le.mpr hs),iff_of_true hw' h₂⟩
    · have hs : u<s j := lt_of_le_of_ne (le_of_not_gt h₁) (hu j).1.symm
      have ht : t j<u := lt_of_le_of_ne (le_of_not_gt h₂) (hu j).2
      filter_upwards [Iio_mem_nhds hs,Ioi_mem_nhds ht] with w hw hw'
      exact ⟨iff_of_false (not_le.mpr hw) (not_le.mpr hs),iff_of_false (not_lt.mpr hw'.le) h₂⟩
  filter_upwards [eventually_all.2 h] with w hw
  ext j
  simp only [contactRight,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [(hw j).1,(hw j).2]

theorem contact_DHg_fixed_sum {ι : Type*} (S : Finset ι) (F : ι→ℝ×Phase→ℝ)
    (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j)) (u : ℝ) (x v : Pos) :
    Work.DHg (fun u z=>∑ j∈S,F j (u,z)) u x v =
      ∑ j∈S,Work.DHg (fun u z=>F j (u,z)) u x v := by
  unfold Work.DHg
  simp_rw [contact_Hg_sum S F hF]
  have hd (j : ι) : DifferentiableAt ℝ (fun h : ℝ=>Work.Hg (fun u z=>F j (u,z)) (u+h) (x+h•v) v) 0 :=
    ((contact_Hg_smooth (F j) (hF j)).comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun h : ℝ=>(u+h,(x+h•v,v))) by fun_prop)).differentiable (by simp) 0
  exact deriv_fun_sum (𝕜:=ℝ) (F:=Pos →L[ℝ] Pos →L[ℝ] ℝ) (u:=S) (x:=(0:ℝ))
    (A:=fun j h=>Work.Hg (fun u z=>F j (u,z)) (u+h) (x+h•v) v) (fun j hj=>hd j)

theorem contact_DHg_active_sum {ι : Type*} [Fintype ι] (s t : ι→ℝ) (F : ι→ℝ×Phase→ℝ)
    (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j)) (u : ℝ) (x v : Pos)
    (hu : ∀ j,s j≠u ∧ t j≠u) :
    Work.DHg (contact_test s t F) u x v =
      ∑ j∈contactRight s t u,Work.DHg (fun u z=>F j (u,z)) u x v := by
  let S := contactRight s t u
  have hpath : Tendsto (fun h : ℝ=>u+h) (𝓝 0) (𝓝 u) := by
    have hc : Continuous (fun h : ℝ=>u+h) := by fun_prop
    simpa only [add_zero] using hc.tendsto 0
  have hactive := hpath.eventually (contact_active_eventual s t u hu)
  have he : (fun h : ℝ=>Work.Hg (contact_test s t F) (u+h) (x+h•v) v) =ᶠ[𝓝 0]
      fun h=>Work.Hg (fun a z=>∑ j∈S,F j (a,z)) (u+h) (x+h•v) v := by
    filter_upwards [hactive] with h hh
    have hEq : contact_test s t F (u+h) = fun z=>∑ j∈S,F j (u+h,z) := by
      funext z
      change ∑ j∈contactRight s t (u+h),F j (u+h,z) = _
      rw [hh]
    simp only [Work.Hg,Work.Ag,hEq]
  unfold Work.DHg at ⊢
  rw [he.deriv_eq]
  exact contact_DHg_fixed_sum S F hF u x v

/-- Uniform transport derivative of the finite sum away from switches. -/
theorem contact_test_DHg_bound {ι : Type*} [Fintype ι] (s t : ι→ℝ) (y : ι→Pos)
    (γ : Pos→ℝ) (A r L : ℝ) (hA : 0≤A) (hL : 0≤L)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγ0 : ∀ v,0≤γ v)
    (hγ' : ∀ v,‖fderiv ℝ γ v‖≤A*γ v)
    (u : ℝ) (hu : ∀ j,s j≠u ∧ t j≠u)
    (hwin : ∀ j,s j≤u → u<t j → |r⁻¹*(t j-u)|≤L)
    (x v : Pos) :
    ‖Work.DHg (contact_test s t (fun j p=>contact_factor γ r (t j) (y j) p.1 p.2)) u x v‖ ≤
      (72* |r⁻¹| *L+12* |r⁻¹| *A)*contact_test s t
        (fun j p=>contact_factor γ r (t j) (y j) p.1 p.2) u (x,v) := by
  let F : ι→ℝ×Phase→ℝ := fun j p=>contact_factor γ r (t j) (y j) p.1 p.2
  let S := contactRight s t u
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j=>contact_factor_smooth γ hγ r (t j) (y j)
  change ‖Work.DHg (contact_test s t F) u x v‖ ≤ _
  rw [contact_DHg_active_sum s t F hF u x v hu]
  refine (norm_sum_le S (fun j=>Work.DHg (fun u z=>F j (u,z)) u x v)).trans ?_
  change (∑ j∈S,‖Work.DHg (fun u z=>F j (u,z)) u x v‖) ≤
    (72* |r⁻¹| *L+12* |r⁻¹| *A)* ∑ j∈S,F j (u,(x,v))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨_,hs,ht⟩ := Finset.mem_filter.mp hj
  have he := contact_factor_DHg_bound γ A hA hγ hγ0 hγ' r (t j) u (y j) x v
  exact he.trans (mul_le_mul_of_nonneg_right
    (by have hh := mul_le_mul_of_nonneg_left (hwin j hs ht) (show 0≤72*|r⁻¹| by positivity); linarith)
    (mul_nonneg (hγ0 v) (cbBetaVec_pos _).le))

end ChaosF.Proofs
