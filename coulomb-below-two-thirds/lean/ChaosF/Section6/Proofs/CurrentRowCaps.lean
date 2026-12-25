module
public import ChaosF.Section6.Proofs.PairCapAssembly
public import ChaosF.Section6.PredDefs
public import ChaosF.Section4.Proofs.FrameFineCanonicalCompare
@[expose] public section
namespace ChaosF.Proofs
open Finset Classical Set ChaosF.S6

/-- A capped weight supported on at most m nonzero partners per row
has the corresponding row cap. The deletion price counts the deleted
labels, not all partners. -/
theorem current_row_from_degree {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι→ι→ℝ) (m : ℕ) (K : ℝ) (hK : 0≤K)
    (hdegree : ∀ i∈S,((S.erase i).filter (fun j=>w i j≠0)).card≤m)
    (hcap : ∀ i∈S,∀ j∈S.erase i,|w i j|≤K) :
    ∀ i∈S,∑ j∈S.erase i,|w i j|≤(m:ℝ)*K := by
  intro i hi
  have h := pi_deleted_rows S {i} w m K hK hdegree hcap
  have he : S∩{i}={i} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)
  simpa only [he,sum_singleton,Finset.card_singleton,Nat.cast_one,mul_one] using h

theorem current_canon_degree {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (A : ℝ) (m : ℕ) (S : Finset (Fin N)) (w : Fin N→Fin N→ℝ)
    (hS : S⊆F.canon s Z A m)
    (hvisit : ∀ i∈S,∀ j∈S.erase i,w i j≠0→∃ t∈Icc F.α F.θ,‖(F.rel s Z i j t).1‖≤A*scRf N) :
    ∀ i∈S,((S.erase i).filter (fun j=>w i j≠0)).card≤m := by
  intro i hi
  have hsub : (S.erase i).filter (fun j=>w i j≠0)⊆F.ccomp s Z A i := by
    intro j hj
    obtain ⟨hj,hwn⟩ := Finset.mem_filter.mp hj
    have hij : i≠j := (Finset.ne_of_mem_erase hj).symm
    have h := hvisit i hi j hj hwn
    have hadj : (F.cgraph s Z A).Adj i j := by
      unfold Pred.cgraph
      exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij,Or.inl h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj.reachable⟩
  exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp (hS hi)).2.1

/-- A fine visit on the Vlasov array lies in the physical component
of the retained receiver, via the contact-list visit condition. -/
theorem current_contact_degree {N : ℕ} (I : Step N) (E : Env) (Z : ℝ→Config N)
    (S₀ S : Finset (Fin N)) (δ Λ Λ' : ℝ) (m m' : ℕ) (w : Fin N→Fin N→ℝ)
    (hContact : I.IsContactList E Z δ Λ m S₀) (hS : S⊆S₀)
    (hList : I.IsList Z Λ' m' S)
    (hvisit : ∀ i∈S,∀ j∈S.erase i,w i j≠0→∃ t∈Icc I.a I.b,
      ‖(I.ref E Z false t i).1-(I.ref E Z false t j).1‖≤I.d/2) :
    ∀ i∈S,((S.erase i).filter (fun j=>w i j≠0)).card≤m' := by
  intro i hi
  have hsub : (S.erase i).filter (fun j=>w i j≠0)⊆I.comp Z i := by
    intro j hj
    obtain ⟨hj,hwn⟩ := Finset.mem_filter.mp hj
    exact hContact.visit false i (hS hi) j (Finset.ne_of_mem_erase hj) (hvisit i hi j hj hwn)
  exact (Finset.card_le_card hsub).trans (hList.bounded i hi)

/-- A symmetric weight with degree and pair cap has the required
canonical or physical list restoration estimate. -/
theorem current_deletion_price {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset ι) (w : ι→ι→ℝ) (m : ℕ) (K : ℝ) (hK : 0≤K)
    (hsym : ∀ i j,w i j=w j i)
    (hdegree : ∀ i∈S,((S.erase i).filter (fun j=>w i j≠0)).card≤m)
    (hcap : ∀ i∈S,∀ j∈S.erase i,|w i j|≤K) :
    ∀ Q : Finset ι,|frameFinePairs S w-frameFinePairs (S\Q) w|≤((m:ℝ)*K)*(Q.card:ℝ) := by
  intro Q
  exact (pi_remove_pair_bound S Q w hsym).trans ((pi_deleted_rows S Q w m K hK hdegree hcap).trans_eq (by ring))

end ChaosF.Proofs
