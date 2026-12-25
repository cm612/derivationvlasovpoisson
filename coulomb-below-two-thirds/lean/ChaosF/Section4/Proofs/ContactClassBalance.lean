module
public import ChaosF.Section4.Proofs.ContactWeightedBalance
public import ChaosF.Section4.Proofs.ContactGateEndpoint

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_gated_sum_integrable {ι κ : Type*} [Fintype ι] (U : Finset κ)
    (s t : ι→ℝ) (f : ι→κ→ℝ→ℝ) (tf : ℝ) (htf : 0≤tf)
    (hc : ∀ j,∀ i∈U,ContinuousOn (f j i) (Icc 0 tf)) :
    IntervalIntegrable (fun u=>∑ i∈U,∑ j : ι,(Ico (s j) (t j)).indicator (f j i) u) volume 0 tf := by
  have hi (i : κ) (hi : i∈U) : IntervalIntegrable (fun u=>∑ j : ι,(Ico (s j) (t j)).indicator (f j i) u) volume 0 tf := by
    convert IntervalIntegrable.sum (Finset.univ : Finset ι)
      (f:=fun j=>(Ico (s j) (t j)).indicator (f j i))
      (fun j _=>contact_window_integrable (f j i) htf (hc j i hi)) using 1
    funext u; simp
  convert IntervalIntegrable.sum U (fun i hiU=>hi i hiU) using 1
  funext u; simp

/-- Balance of the weighted contact test, including the explicit free
derivative of the smooth time activation. -/
theorem contact_class_balance {n N : ℕ} (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0<ε)
    (tf : ℝ) (htf : 0≤tf) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0))
    (U : Finset (Fin N)) (s t : Fin n→ℝ) (y : Fin n→Pos)
    (θ : Fin n→ℝ→ℝ) (hθ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (θ j))
    (vW : Pos→ℝ) (hvW : ContDiff ℝ (⊤ : ℕ∞) vW) (r : ℝ)
    (hwin : ∀ j,0≤s j ∧ s j≤t j ∧ t j≤tf) :
    let F : Fin n→ℝ×Phase→ℝ := fun j p=>θ j p.1*contact_factor vW r (t j) (y j) p.1 p.2
    contactEndpoint U γ F t-contactEndpoint U γ F s =
      (∫ u in (0:ℝ)..tf,contactFullPart ζ ε U γ (contact_test s t F) u)+
      ∫ u in (0:ℝ)..tf,∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator
        (fun u=>deriv (θ j) u*contact_factor vW r (t j) (y j) u (γ u i)) u := by
  intro F
  let g := contact_test s t F
  let X := fun i u=>(γ u i).1
  let V := fun i u=>(γ u i).2
  let A := fun i u=>charge N • ∑ j∈Finset.univ.erase i,coreForce ζ ε ((γ u i).1-(γ u j).1)
  let W : Fin n→Fin N→ℝ→ℝ := fun j i u=>Work.Ag (fun u z=>F j (u,z)) u (X i u) (V i u) (A i u)
  let D : Fin n→Fin N→ℝ→ℝ := fun j i u=>deriv (θ j) u*contact_factor vW r (t j) (y j) u (γ u i)
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j=>
    ((hθ j).comp contDiff_fst).mul (contact_factor_smooth vW hvW r (t j) (y j))
  have hAc (i : Fin N) : ContinuousOn (A i) (Icc 0 tf) := by
    have he : A i = fun u=>∑ j∈Finset.univ.erase i,contactPairForce ζ ε (γ u) i j := by
      funext u; unfold A contactPairForce; rw [Finset.smul_sum]
    rw [he]
    exact continuousOn_finsetSum _ fun j _=>contact_pair_cont ζ hζ ε hε tf γ hS i j
  have hVc (i : Fin N) : ContinuousOn (V i) (Icc 0 tf) := contact_velocity_cont ζ ε tf γ hS i
  have hXc (i : Fin N) : ContinuousOn (X i) (Icc 0 tf) := contact_position_cont ζ ε tf γ hS i
  have hW (j : Fin n) (i : Fin N) : ContinuousOn (W j i) (Icc 0 tf) :=
    contact_Ag_along_continuous (F j) (hF j) (X i) (V i) (A i) _ (hXc i) (hVc i) (hAc i)
  have hD (j : Fin n) (i : Fin N) : ContinuousOn (D j i) (Icc 0 tf) :=
    ((hθ j).continuous_deriv (by simp)).continuousOn.mul
      ((contact_factor_smooth vW hvW r (t j) (y j)).continuous.comp_continuousOn
        (continuousOn_id.prodMk ((hXc i).prodMk (hVc i))))
  have hlocal (j : Fin n) (i : Fin N) :
      F j (t j,γ (t j) i)-F j (s j,γ (s j) i)=∫ u in s j..t j,W j i u+D j i u :=
    contact_weighted_ftc (θ j) (hθ j) vW hvW (X i) (V i) (A i) r (t j) (s j) (t j) tf (y j)
      (hwin j).1 (hwin j).2.1 (hwin j).2.2
      (fun u hu=>hS.position i (Finset.mem_univ _) u hu)
      (fun u hu=>by simpa [A,V] using hS.velocity i (Finset.mem_univ _) u hu)
      (hAc i)
  unfold contactEndpoint
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib,hlocal]
  rw [contact_windows_integral U s t (fun j i u=>W j i u+D j i u) tf htf hwin
    (fun j i _=>(hW j i).add (hD j i))]
  have hIntW := contact_gated_sum_integrable U s t W tf htf (fun j i _=>hW j i)
  have hIntD := contact_gated_sum_integrable U s t D tf htf (fun j i _=>hD j i)
  have he : (fun u=>∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator (fun u=>W j i u+D j i u) u) =
    fun u=>(∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator (W j i) u)+
      ∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator (D j i) u := by
    funext u
    have h (j : Fin n) (i : Fin N) : (Ico (s j) (t j)).indicator (fun u=>W j i u+D j i u) u =
        (Ico (s j) (t j)).indicator (W j i) u+(Ico (s j) (t j)).indicator (D j i) u := by
      by_cases hu : u∈Ico (s j) (t j) <;> simp [Set.indicator,hu]
    simp_rw [h,Finset.sum_add_distrib]
  rw [he,intervalIntegral.integral_add hIntW hIntD]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  change ∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator (W j i) u=_
  unfold contactFullPart
  apply Finset.sum_congr rfl
  intro i hi
  have he := contact_Ag_gated s t F hF u (X i u) (V i u) (A i u)
  have hEq : (∑ j : Fin n,(Ico (s j) (t j)).indicator (W j i) u) =
      ∑ j : Fin n,(Ico (s j) (t j)).indicator (fun a=>Work.Ag (fun a z=>F j (a,z)) a (X i u) (V i u) (A i u)) u := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Set.indicator,W]
  rw [hEq,←he]

end ChaosF.Proofs
