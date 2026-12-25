module
public import ChaosF.Section4.Proofs.ContactSignedBudget
public import ChaosF.Section4.Proofs.ContactJumpSum

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

noncomputable def contactEndpoint {N : ℕ} {ι : Type*} [Fintype ι] (U : Finset (Fin N))
    (γ : ℝ→Config N) (F : ι→ℝ×Phase→ℝ) (t : ι→ℝ) : ℝ :=
  ∑ j : ι,∑ i∈U,F j (t j,γ (t j) i)

/-- Deterministic contact selection: once the signed scalar inequality
has been supplied, the budget is closed by FTC, spatial-price control
and simultaneous-jump absorption. The free term is zero for the step
test and accounts for smooth activation in the block test. -/
theorem contact_selection_bound {N : ℕ} {ι : Type*} [Fintype ι]
    (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (P : Work.Pars) (hε : 0<P.ε)
    (U : Finset (Fin N)) (γ : ℝ→Config N) (tf : ℝ) (htf : 0≤tf)
    (hS : Sparse.IsSystem ζ P.ε Finset.univ 0 tf γ (fun _ _=>0))
    (s t : ι→ℝ) (F : ι→ℝ×Phase→ℝ) (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hn : ∀ j u z,0≤F j (u,z)) (J : Finset ℝ)
    (hJ : ∀ u∈J,u∈Icc 0 tf) (hcard : (U.card:ℝ)≤P.k)
    (A X D C B Cj Ef : ℝ) (hX : 0≤X) (hC : 0≤C) (hCj : 0≤Cj)
    (hsmall : C*Work.s P N^2*P.k*Cj≤1/2)
    (hA : ∀ u∈Icc 0 tf,∀ i∈U,
      ‖Work.Ag (contact_test s t F) u (γ u i).1 (γ u i).2‖≤A)
    (hLip : ∀ u∈Icc 0 tf,∀ i∈U,∀ j∈U,
      ‖Work.Ag (contact_test s t F) u (γ u i).1 (γ u i).2-
        Work.Ag (contact_test s t F) u (γ u j).1 (γ u i).2‖≤X*‖(γ u i).1-(γ u j).1‖)
    (hD : ∀ u∈Icc 0 tf,u∉J → ∀ l∈U,
      ‖Work.DHg (contact_test s t F) u (γ u l).1 (γ u l).2‖≤D)
    (hDjump : ∀ u∈J,∀ i∈U,∀ j∈(contactRight s t u \ contactLeft s t u)∪(contactLeft s t u \ contactRight s t u),
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,((γ u i).1,v))) (γ u i).2‖≤Cj*F j (u,γ u i))
    (hBalance : contactEndpoint U γ F t-contactEndpoint U γ F s ≤
      (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ (contact_test s t F) u)+Ef)
    (hSigned : |Work.Zv ζ P U (fun _=>0) γ tf (contact_test s t F)| ≤ B+C*(
      Work.pairs (Sparse.members U (fun _=>0)) tf (fun u i l=>
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*
          ‖Work.DHg (contact_test s t F) u (γ u l).1 (γ u l).2‖) +
      ∑ u∈J,∑ i∈Sparse.members U (fun _=>0) u,∑ l∈(Sparse.members U (fun _=>0) u).filter (fun l=>i<l),
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*
          ‖Work.jump (contact_test s t F) u (γ u l).1 (γ u l).2‖)) :
    contactEndpoint U γ F t ≤ 3*contactEndpoint U γ F s +
      2*(B+Ef+(C*D+8*X)*(∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u) +
        A*(∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u)) := by
  let g := contact_test s t F
  let Qplus := contactEndpoint U γ F s
  let Qminus := contactEndpoint U γ F t
  let Price := ∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u
  let Ext := ∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u
  have hqplus : 0≤Qplus := Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun i _=>hn j _ _
  have hqminus : 0≤Qminus := Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun i _=>hn j _ _
  obtain ⟨hVint,hXint,hEint,hPint,hFint⟩ := contact_gated_work_integrable ζ hζ P.ε hε tf htf γ hS U s t F hF
  have hW := contact_integrated_work ζ hζ P hε U γ g tf A X htf hX
      hVint hXint hEint hPint hFint hA hLip
  have hZ := contact_signed_budget ζ P hε U γ g tf D C B htf hC J hJ hcard hPint hD hSigned
  have hJump := contact_total_jump s t F hF U γ J Cj hCj hn hDjump
  change (∑ u∈J,∑ i∈U,‖Work.jump g u (γ u i).1 (γ u i).2‖)≤Cj*(Qplus+Qminus) at hJump
  have hk : 0≤P.k := (Nat.cast_nonneg _).trans hcard
  have hJw := mul_le_mul_of_nonneg_left hJump (mul_nonneg (sq_nonneg (Work.s P N)) hk)
  have hZ' := hZ.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hJw (D*Price)) hC) B)
  change Qminus-Qplus ≤ (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u)+Ef at hBalance
  change (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u) ≤
    |Work.Zv ζ P U (fun _=>0) γ tf g|+8*X*Price+A*Ext at hW
  change |Work.Zv ζ P U (fun _=>0) γ tf g|≤B+C*(D*Price+Work.s P N^2*P.k*(Cj*(Qplus+Qminus))) at hZ' 
  have hBal : Qminus ≤ Qplus+(B+Ef+(C*D+8*X)*Price+A*Ext)+
      (C*Work.s P N^2*P.k*Cj)*(Qplus+Qminus) := by
    calc
      _ ≤ Qplus+(∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u)+Ef := by linarith [hBalance]
      _ ≤ Qplus+(|Work.Zv ζ P U (fun _=>0) γ tf g|+8*X*Price+A*Ext)+Ef := by linarith [hW]
      _ ≤ Qplus+(B+C*(D*Price+Work.s P N^2*P.k*(Cj*(Qplus+Qminus)))+8*X*Price+A*Ext)+Ef := by linarith [hZ']
      _ = _ := by ring
  exact contact_absorb Qplus Qminus _ _ hqplus hqminus hsmall hBal

end ChaosF.Proofs
