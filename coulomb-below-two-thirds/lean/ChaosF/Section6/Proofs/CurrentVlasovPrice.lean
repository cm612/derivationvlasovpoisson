module
public import ChaosF.Section6.Proofs.CurrentWeightSplit
public import ChaosF.Section6.Proofs.CurrentRowCaps
public import ChaosF.Section7.OuterDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6 ChaosF.S7

theorem current_vlasov_weight_symm {N : ℕ} (F : Pred) (L : Restart N)
    (Z : Config N) {Bs : ℕ→ℝ} (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (i j : Fin N) :
    currentVlasovWeight F L Z i j=currentVlasovWeight F L Z j i := by
  unfold currentVlasovWeight
  apply current_workAt_swap F L.I.a Z hsm _ i j
  intro t
  simp only [Pred.rel,Prod.fst_sub,neg_sub]

/-- The unshifted specialization of the frozen current cap, with
a strictly positive constant and a support implication independent
of which labels were retained. -/
theorem current_vlasov_cap_from_node (hcap : CurrentCapInput)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ,0<K ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→L.InnerL→∀ (Z : Config N) (i j : Fin N),
      |currentVlasovWeight F L Z i j|≤K*sStar2 F.E N ∧
        (currentVlasovWeight F L Z i j≠0→∃ t∈Icc L.I.a L.I.b,‖(F.rel L.I.a Z i j t).1‖≤20*scRf N) := by
  obtain ⟨K,hK,N₀,h⟩ := hcap P Bs T pad Cf cf hP χ hχ 1 0
  refine ⟨K,hK,N₀,?_⟩
  intro F N L Λ hn hs hl hi Z i j
  have hz : ContDiff ℝ 1 (fun _ : ℝ=>(0:Pos)) := contDiff_const
  have hb : ∀ t∈Icc L.I.a L.I.b,‖(0:Pos)‖+L.I.h*‖deriv (fun _ : ℝ=>(0:Pos)) t‖≤
      1*logScale N^0*dCur L := by
    intro t _
    simp only [norm_zero,deriv_const,mul_zero,zero_add,pow_zero,mul_one]
    unfold dCur charge
    positivity
  obtain ⟨hbound,hsupp⟩ := h F N L Λ hn hs hl hi Z i j (fun _=>0) hz hb
  refine ⟨by simpa only [currentVlasovWeight,add_zero] using hbound,?_⟩
  intro hw
  by_contra! hv
  apply hw
  simpa only [currentVlasovWeight,add_zero] using hsupp hv

/-- Restore the unshifted weighted reference work on an arbitrary
further admissible sublist of the physical contact list. The degree
bound is its physical component cap m', not the full graph. -/
theorem current_vlasov_deletion {N : ℕ} (F : Pred) (L : Restart N)
    (I : Step N) (Z : ℝ→Config N) (S₀ S : Finset (Fin N))
    (δ Λ Λ' : ℝ) (m m' : ℕ) (K : ℝ) (hK : 0≤K)
    {Bs : ℕ→ℝ} (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (ha : I.a=L.I.a) (hb : I.b=L.I.b) (hR : 20*scRf N≤I.d/2)
    (hContact : I.IsContactList F.E Z δ Λ m S₀) (hS : S⊆S₀)
    (hList : I.IsList Z Λ' m' S)
    (hcap : ∀ i j,|currentVlasovWeight F L (Z I.a) i j|≤K ∧
      (currentVlasovWeight F L (Z I.a) i j≠0→∃ t∈Icc L.I.a L.I.b,‖(F.rel L.I.a (Z I.a) i j t).1‖≤20*scRf N)) :
    ∀ Q : Finset (Fin N),
      |frameFinePairs S (currentVlasovWeight F L (Z I.a))-
        frameFinePairs (S\Q) (currentVlasovWeight F L (Z I.a))|≤((m':ℝ)*K)*(Q.card:ℝ) := by
  have hv (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S.erase i)
      (hw : currentVlasovWeight F L (Z I.a) i j≠0) :
      ∃ t∈Icc I.a I.b,‖(I.ref F.E Z false t i).1-(I.ref F.E Z false t j).1‖≤I.d/2 := by
    obtain ⟨t,ht,hvisit⟩ := (hcap i j).2 hw
    refine ⟨t,by simpa only [ha,hb] using ht,?_⟩
    simpa only [Step.ref,Step.from',if_false,Env.bar,ha,Pred.rel,Pred.path,Prod.fst_sub] using hvisit.trans hR
  exact current_deletion_price S _ m' K hK (current_vlasov_weight_symm F L (Z I.a) hsm)
    (current_contact_degree I F.E Z S₀ S δ Λ Λ' m m' _ hContact hS hList hv)
    (fun i _ j _=>(hcap i j).1)

end ChaosF.Proofs
