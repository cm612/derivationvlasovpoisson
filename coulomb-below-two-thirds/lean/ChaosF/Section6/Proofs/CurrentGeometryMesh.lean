module
public import ChaosF.Section7.Proofs.OutFarMesh

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

/-- A polynomial time-radius mesh, without any spatial grid. The
radius mesh is additive and can therefore be used down to r₀≥ q. -/
theorem current_geometry_mesh (N : ℕ) (hN : 2≤ N) (a b r₀ V : ℝ)
    (hab : a≤ b) (hlen : b-a≤1) (hr : 0< r₀) (hr₁ : r₀≤1)
    (hV : 0≤ V) (hsmall : (2*V+1)*(N:ℝ)^(-10:ℝ)≤ r₀) :
    let d := (N:ℝ)^(-10:ℝ)
    ∃ S Y : Finset ℝ,
      (∀ t∈S,t∈Icc a b) ∧ (∀ y∈Y,0< y) ∧
      (∀ t∈Icc a b,∃ u∈S,|t-u|≤ d) ∧
      (∀ y≥ r₀,y≤1→∃ z∈Y,2*y+2*V*d≤ z ∧ z≤4*y) ∧
      1+(N:ℝ)*(S.card:ℝ)*(Y.card:ℝ)≤(N:ℝ)^(26:ℕ) := by
  intro d
  have hn₁ : (1:ℝ)≤ N := by exact_mod_cast (show 1≤ N by omega)
  have hn₂ : (2:ℝ)≤ N := by exact_mod_cast hN
  have hd : 0≤ d := by unfold d; positivity
  obtain ⟨S,hS,hS',hcover⟩ := out_mesh_cover hN hab
  obtain ⟨Y,hY,hY',hcoverY⟩ := out_mesh_cover hN (show r₀≤(5:ℝ) by linarith)
  refine ⟨S,Y,hS',fun y hy=>hr.trans_le (hY' y hy).1,hcover,?_,?_⟩
  · intro y hy hy₁
    obtain ⟨z,hz,hDz⟩ := hcoverY (3*y) ⟨by linarith,by linarith⟩
    have hDz' := abs_le.mp hDz
    have h₁ : (2*V+1)*d≤ y := hsmall.trans hy
    have hd' : d≤ y := by nlinarith only [h₁,mul_nonneg hV hd]
    exact ⟨z,hz,by nlinarith only [hDz'.1,hDz'.2,h₁],by linarith [hDz'.1,hd']⟩
  · have hS₀ : (S.card:ℝ)≤3*(N:ℝ)^10 := hS.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hY₀ : (Y.card:ℝ)≤7*(N:ℝ)^10 := hY.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hS₀ (show 0≤(N:ℝ) by positivity))
      hY₀ (by positivity) (by positivity)
    have h' : (N:ℝ)*(S.card:ℝ)*(Y.card:ℝ)≤21*(N:ℝ)^21 := h.trans_eq (by ring)
    have hp : 1≤(N:ℝ)^21 := one_le_pow₀ hn₁
    have hp' : (32:ℝ)≤(N:ℝ)^5 := by have H := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) hn₂ 5; norm_num at H; exact H
    calc
      _ ≤22*(N:ℝ)^21 := by linarith
      _ ≤ (N:ℝ)^5*(N:ℝ)^21 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end ChaosF.Proofs
