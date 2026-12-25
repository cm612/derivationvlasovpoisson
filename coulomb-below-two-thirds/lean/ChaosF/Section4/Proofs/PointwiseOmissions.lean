module
public import ChaosF.Section5.Proofs.FutureComponentOmit
public import ChaosF.Section4.Proofs.PointwisePairCosts

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Markov deletion with an exact cardinal bound and fixed source
sum. -/
theorem pointwise_bad_card {N : ℕ} (S : Finset (Fin N)) (F : Fin N→ℝ) (b B : ℝ)
    (hb : 0<b) (hF : ∀ i∈S,0≤F i) (hSum : ∑ i∈S,F i≤B*b) :
    ((S.filter (fun i=>b<F i)).card:ℝ)≤B := by
  apply (mul_le_mul_iff_right₀ hb).1
  calc
    _ = ∑ i∈S.filter (fun i=>b<F i),b := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i∈S.filter (fun i=>b<F i),F i := sum_le_sum fun i hi=>(mem_filter.mp hi).2.le
    _ ≤ ∑ i∈S,F i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _=>hF i hi)
    _ ≤ _ := by simpa only [mul_comm] using hSum

theorem pointwise_near_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (x y : Phase) : I.near E back x y↔I.near E back y x := by
  unfold Step.near Step.pr
  simp_rw [norm_sub_rev]

/-- Expand a bad set by its near neighbours on the frozen source
list, and then delete physical components meeting that expansion.
Every surviving target and every near source adjacent to it is good. -/
theorem pointwise_omit_neighbors {N : ℕ} (I : Step N) (E : Env) (Z : ℝ→Config N)
    (S₀ S O : Finset (Fin N)) (Λ D : ℝ) (m₁ : ℕ) (hΛ : 0≤Λ) (hD : 0≤D)
    (hP : 0≤I.P) (hsub : S⊆S₀) (hS : I.IsList Z Λ m₁ S)
    (hPrices : ∀ back,I.Prices E back Λ S₀ (Z (I.from' back)))
    (hO : (O.card:ℝ)≤D*I.P) :
    ∃ S'⊆S, I.IsList Z (Λ+(m₁:ℝ)*(1+2*Λ)*D) m₁ S' ∧ Disjoint S' O ∧
      ∀ back,∀ i∈S',∀ j∈S₀, i≠j →
        I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → j∉O := by
  let A := fun back (j : Fin N)=>(S₀.erase j).filter (fun i=>I.near E back (Z (I.from' back) j) (Z (I.from' back) i))
  let B := fun back=>(O∩S₀).biUnion (A back)
  let Om := O∪B false∪B true
  have hB (back : Bool) : ((B back).card:ℝ)≤Λ*O.card := by
    have hc : ((B back).card:ℝ)≤∑ j∈O∩S₀,((A back j).card:ℝ) := by exact_mod_cast card_biUnion_le
    calc
      _ ≤ _ := hc
      _ ≤ ∑ j∈O∩S₀,Λ := sum_le_sum fun j hj=>(hPrices back).degree j (mem_inter.mp hj).2
      _ = Λ*((O∩S₀).card:ℝ) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (inter_subset_left : O∩S₀⊆O)) hΛ
  have hc : (Om.card:ℝ)≤(O.card:ℝ)+(B false).card+(B true).card := by
    exact_mod_cast (card_union_le (O∪B false) (B true)).trans (Nat.add_le_add_right (card_union_le O (B false)) _)
  have hOm : (Om.card:ℝ)≤(1+2*Λ)*D*I.P := by
    calc
      _ ≤ (O.card:ℝ)+Λ*O.card+Λ*O.card := hc.trans (add_le_add (add_le_add le_rfl (hB false)) (hB true))
      _ = (1+2*Λ)*O.card := by ring
      _ ≤ (1+2*Λ)*(D*I.P) := mul_le_mul_of_nonneg_left hO (by positivity)
      _ = _ := by ring
  obtain ⟨S',hsub',hOm',hmiss,hclose,havoid,hbounded,hspeed⟩ := future_component_omit I Z Λ m₁ S Om hS
  refine ⟨S',hsub',⟨hclose,havoid,hbounded,hspeed,?_⟩,hOm'.mono_right (fun i hi=>mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hi)))),?_⟩
  · exact hmiss.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hOm (by positivity : 0≤(m₁:ℝ))) _).trans_eq (by ring))
  · intro back i hi j hj hij hn hjO
    have hmem : i∈B back := mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨hjO,hj⟩,mem_filter.mpr
      ⟨mem_erase.mpr ⟨hij,hsub (hsub' hi)⟩,(pointwise_near_symm I E back _ _).mp hn⟩⟩
    have hh : i∈Om := by
      cases back
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hmem)))
      · exact mem_union.mpr (Or.inr hmem)
    exact disjoint_left.mp hOm' hi hh

end ChaosF.Proofs
