module
public import ChaosF.Section4.Proofs.ContactGatedBounds
public import ChaosF.Section4.Proofs.ContactSelection

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

/-- Every chosen contact contributes a fixed amount to the total removal
value, independently of the core cutoff, class and number of contacts. -/
theorem contact_gate_endpoint_lower {n N : ℕ} (hL : 1≤logScale N)
    (B V₀ V₁ r : ℝ) (hr : 0<r) (t : Fin n→ℝ) (y : Fin n→Pos)
    (γ : ℝ→Config N) (U : Finset (Fin N)) (i : Fin n→Fin N)
    (hcontact : ∀ j, i j∈U ∧ ‖(γ (t j) (i j)).1-y j‖≤3*r ∧
      SpeedClass N B V₀ V₁ (γ (t j) (i j)).2) :
    Real.exp (-18)*(n:ℝ)≤contactEndpoint U γ (contactGateFactor B V₀ V₁ r t y) t := by
  let F := contactGateFactor B V₀ V₁ r t y
  have hn (j : Fin n) (i' : Fin N) : 0≤F j (t j,γ (t j) i') :=
    mul_nonneg (contact_speed_scaled_nonneg _ _ _ _) (cbBetaVec_pos _).le
  have hval (j : Fin n) : Real.exp (-18)≤F j (t j,γ (t j) (i j)) := by
    obtain ⟨hi,hx,hv⟩ := hcontact j
    have hγ := contactEnvelope_lower N hL B V₀ V₁ (γ (t j) (i j)).2 hv
    have hx' : ‖r⁻¹ • ((γ (t j) (i j)).1-y j)‖≤3 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc
        _ ≤ r⁻¹*(3*r) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
        _ = _ := by field_simp
    have hβ : Real.exp (-12)≤cbBetaVec (r⁻¹ • ((γ (t j) (i j)).1-y j)) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (cbBetaVec_lower _)
    dsimp [F,contactGateFactor,contact_factor,contact_spatial]
    rw [sub_self,zero_smul,add_zero]
    rw [show (-18:ℝ)= -6 + -12 by norm_num,Real.exp_add]
    exact mul_le_mul hγ hβ (Real.exp_pos _).le ((Real.exp_pos _).le.trans hγ)
  calc
    _ = ∑ _j : Fin n,Real.exp (-18) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _=>(hval j).trans
      (Finset.single_le_sum (f:=fun i'=>F j (t j,γ (t j) i')) (fun i' _=>hn j i') (hcontact j).1)

/-- The exact FTC balance on a physical run block for the step's gated
test. -/
theorem contact_gate_work_balance {n N : ℕ} (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0<ε)
    (tf : ℝ) (htf : 0≤tf) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0))
    (U : Finset (Fin N)) (s t : Fin n→ℝ) (y : Fin n→Pos)
    (B V₀ V₁ r : ℝ) (hwin : ∀ j,0≤s j ∧ s j≤t j ∧ t j≤tf) :
    let F := contactGateFactor B V₀ V₁ r t y
    contactEndpoint U γ F t-contactEndpoint U γ F s =
      ∫ u in (0:ℝ)..tf,contactFullPart ζ ε U γ (contact_test s t F) u := by
  intro F
  let X := fun i u=>(γ u i).1
  let V := fun i u=>(γ u i).2
  let A := fun i u=>charge N • ∑ j∈Finset.univ.erase i,coreForce ζ ε ((γ u i).1-(γ u j).1)
  have hX (i : Fin N) (hi : i∈U) (u : ℝ) (hu : u∈Icc 0 tf) :
      HasDerivWithinAt (X i) (V i u) (Icc 0 tf) u :=
    hS.position i (Finset.mem_univ _) u hu
  have hV (i : Fin N) (hi : i∈U) (u : ℝ) (hu : u∈Icc 0 tf) :
      HasDerivWithinAt (V i) (A i u) (Icc 0 tf) u := by
    simpa [A,V] using hS.velocity i (Finset.mem_univ _) u hu
  have hA (i : Fin N) (hi : i∈U) : ContinuousOn (A i) (Icc 0 tf) := by
    have he : A i = fun u=>∑ j∈Finset.univ.erase i,contactPairForce ζ ε (γ u) i j := by
      funext u
      unfold A contactPairForce
      rw [Finset.smul_sum]
    rw [he]
    exact continuousOn_finsetSum _ fun j _=>contact_pair_cont ζ hζ ε hε tf γ hS i j
  exact contact_window_balance U s t y (contactEnvelope B V₀ V₁)
    (contact_speed_scaled_smooth _ _ _) r tf X V A htf hwin hX hV hA

end ChaosF.Proofs
