module
public import ChaosF.Section4.Proofs.ContactIntegratedWork
public import ChaosF.Section3.Proofs.MkDataB

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_Ag_gated_integrable {ι : Type*} [Fintype ι] (s t : ι→ℝ) (F : ι→ℝ×Phase→ℝ)
    (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j))
    (X V A : ℝ→Pos) (tf : ℝ) (htf : 0≤tf)
    (hX : ContinuousOn X (Icc 0 tf)) (hV : ContinuousOn V (Icc 0 tf)) (hA : ContinuousOn A (Icc 0 tf)) :
    IntervalIntegrable (fun u=>Work.Ag (contact_test s t F) u (X u) (V u) (A u)) volume 0 tf := by
  let W := fun j u=>Work.Ag (fun u z=>F j (u,z)) u (X u) (V u) (A u)
  have hI (j : ι) : IntervalIntegrable ((Ico (s j) (t j)).indicator (W j)) volume 0 tf :=
    contact_window_integrable _ htf (contact_Ag_along_continuous (F j) (hF j) X V A _ hX hV hA)
  have he : (fun u=>Work.Ag (contact_test s t F) u (X u) (V u) (A u)) =
      ∑ j : ι,(Ico (s j) (t j)).indicator (W j) := by
    funext u
    rw [contact_Ag_gated s t F hF]
    simp [Finset.sum_apply,W,Set.indicator]
  rw [he]
  exact IntervalIntegrable.sum _ (fun j _=>hI j)

theorem contact_position_cont {N : ℕ} (ζ : ℝ→ℝ) (ε tf : ℝ) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0)) (i : Fin N) :
    ContinuousOn (fun u=>(γ u i).1) (Icc 0 tf) :=
  fun u hu=>(hS.position i (Finset.mem_univ _) u hu).continuousWithinAt

theorem contact_velocity_cont {N : ℕ} (ζ : ℝ→ℝ) (ε tf : ℝ) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0)) (i : Fin N) :
    ContinuousOn (fun u=>(γ u i).2) (Icc 0 tf) :=
  fun u hu=>(hS.velocity i (Finset.mem_univ _) u hu).continuousWithinAt

theorem contact_pair_cont {N : ℕ} (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0<ε)
    (tf : ℝ) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0)) (i j : Fin N) :
    ContinuousOn (fun u=>contactPairForce ζ ε (γ u) i j) (Icc 0 tf) := by
  by_cases hij : i=j
  · subst j
    simpa [contactPairForce,coreForce] using (continuousOn_const (c:=(0:Pos)) :
      ContinuousOn (fun _ : ℝ => (0:Pos)) (Icc 0 tf))
  · have hc : ContinuousOn (fun u=>coreForce ζ ε ((γ u i).1-(γ u j).1)) (Icc 0 tf) := by
      intro u hu
      have hne : (γ u i).1-(γ u j).1≠0 := sub_ne_zero.mpr (hS.distinct u hu i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
      exact (coreForce_contAt hζ.smooth.continuousOn hε hne).comp_continuousWithinAt (f:=fun w : ℝ => (γ w i).1-(γ w j).1) (x:=u)
        (((contact_position_cont ζ ε tf γ hS i).sub (contact_position_cont ζ ε tf γ hS j)) u hu)
    exact hc.const_smul (charge N)

theorem contact_acc_cont {N : ℕ} (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0<ε)
    (tf : ℝ) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0)) (U : Finset (Fin N)) (i : Fin N) :
    ContinuousOn (fun u=>Work.acc ζ ε U (γ u) i) (Icc 0 tf) := by
  have he : (fun u=>Work.acc ζ ε U (γ u) i) =
      fun u=>∑ j∈Finset.univ.filter (fun j=>j∉U ∧ j≠i),contactPairForce ζ ε (γ u) i j := by
    funext u
    unfold Work.acc contactPairForce
    rw [Finset.smul_sum]
  rw [he]
  exact continuousOn_finsetSum _ (fun j _=>contact_pair_cont ζ hζ ε hε tf γ hS i j)

theorem contact_price_cont {N : ℕ} (ζ : ℝ→ℝ) (ε : ℝ) (hε : 0<ε)
    (tf : ℝ) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0)) (i j : Fin N) :
    ContinuousOn (fun u=>contactPrice ε (γ u) i j) (Icc 0 tf) := by
  have hX := (contact_position_cont ζ ε tf γ hS i).sub (contact_position_cont ζ ε tf γ hS j)
  have hR := (continuousOn_const.add (hX.norm.div_const ε) :
    ContinuousOn (fun u=>1+‖(γ u i).1-(γ u j).1‖/ε) (Icc 0 tf))
  have hpos (u : ℝ) : 0<1+‖(γ u i).1-(γ u j).1‖/ε := by positivity
  unfold contactPrice Sparse.mu
  exact continuousOn_const.mul (hR.inv₀ (fun u hu=>(hpos u).ne'))

/-- All integrability hypotheses of contact_integrated_work for finitely
switched smooth tests on the collision-free physical block. -/
theorem contact_gated_work_integrable {N : ℕ} {ι : Type*} [Fintype ι]
    (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0<ε) (tf : ℝ) (htf : 0≤tf)
    (γ : ℝ→Config N) (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0))
    (U : Finset (Fin N)) (s t : ι→ℝ) (F : ι→ℝ×Phase→ℝ) (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j)) :
    let g := contact_test s t F
    IntervalIntegrable (contactVPart ζ ε U γ g) volume 0 tf ∧
    IntervalIntegrable (contactXPart ζ ε U γ g) volume 0 tf ∧
    IntervalIntegrable (contactEPart ζ ε U γ g) volume 0 tf ∧
    IntervalIntegrable (contactPriceSum ε U γ) volume 0 tf ∧
    IntervalIntegrable (contactExtSum ζ ε U γ) volume 0 tf := by
  intro g
  have hpos := contact_position_cont ζ ε tf γ hS
  have hvel := contact_velocity_cont ζ ε tf γ hS
  have hp := contact_pair_cont ζ hζ ε hε tf γ hS
  have hAcc := contact_acc_cont ζ hζ ε hε tf γ hS U
  have hpair (i j k l : Fin N) :
      IntervalIntegrable (fun u=>Work.Ag g u (γ u i).1 (γ u j).2 (contactPairForce ζ ε (γ u) k l)) volume 0 tf :=
    contact_Ag_gated_integrable s t F hF _ _ _ tf htf (hpos i) (hvel j) (hp k l)
  have hext (i : Fin N) :
      IntervalIntegrable (fun u=>Work.Ag g u (γ u i).1 (γ u i).2 (Work.acc ζ ε U (γ u) i)) volume 0 tf :=
    contact_Ag_gated_integrable s t F hF _ _ _ tf htf (hpos i) (hvel i) (hAcc i)
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold contactVPart
    convert IntervalIntegrable.sum U (fun i hi=>IntervalIntegrable.sum (U.filter fun j=>i<j) (fun j hj=>
      (hpair j i i j).sub (hpair j j i j))) using 1
    funext u; simp [sub_apply]
  · unfold contactXPart
    convert IntervalIntegrable.sum U (fun i hi=>IntervalIntegrable.sum (U.filter fun j=>i<j) (fun j hj=>
      (hpair i i i j).sub (hpair j i i j))) using 1
    funext u; simp
  · unfold contactEPart
    convert IntervalIntegrable.sum U (fun i hi=>hext i) using 1
    funext u; simp
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htf]
    exact continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>contact_price_cont ζ ε hε tf γ hS i j
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htf]
    exact continuousOn_finsetSum _ fun i _=>(hAcc i).norm

end ChaosF.Proofs
