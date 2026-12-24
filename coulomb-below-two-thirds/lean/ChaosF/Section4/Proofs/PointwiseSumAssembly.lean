module
public import ChaosF.Section4.Proofs.PointwiseFDiff
public import ChaosF.Section4.Proofs.PointwiseNearCost

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- The internal edge price with the two additional edges on the
original source list. -/
noncomputable def pointwiseNearTerm {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (z : Config N) (S₀ : Finset (Fin N)) (i j : Fin N) : ℝ :=
  S4.aStep N * I.pb E back (z i) (z j)^2/I.pu E back (z i) (z j)+
    (∑ l∈((S₀.erase i).erase j).filter (fun l=>I.pr E back (z i) (z l)≤I.d),
      I.h*I.pb E back (z i) (z j)*I.pb E back (z i) (z l)/I.pr E back (z i) (z j))+
    (∑ l∈((S₀.erase i).erase j).filter (fun l=>I.pr E back (z j) (z l)≤I.d),
      I.h*I.pb E back (z i) (z j)*I.pb E back (z j) (z l)/I.pr E back (z i) (z j))

theorem pointwise_price_positive {N : ℕ} (I : Step N) (E : Env) (ht : I.InTime E.T) (hh : 0<I.h)
    (hε : 0<E.ε N) (hN : 2≤N) (back : Bool) (x y : Phase) :
    0<I.pr E back x y ∧ 0<I.pu E back x y ∧ 0≤I.pb E back x y := by
  have hr : E.ε N≤I.pr E back x y := by
    unfold Step.pr
    exact le_csInf ⟨_,⟨I.a,⟨le_rfl,ht.order⟩,rfl⟩⟩ (fun _ hu=>by obtain ⟨t,ht,rfl⟩ := hu; exact le_max_left _ _)
  have hu : 0<I.pu E back x y := (div_pos (hε.trans_le hr) hh).trans_le (le_max_right _ _)
  exact ⟨hε.trans_le hr,hu,by unfold Step.pb; exact div_nonneg (by unfold charge; positivity) (mul_nonneg (hε.le.trans hr) hu.le)⟩

theorem pointwise_near_term_nonneg {N : ℕ} (I : Step N) (E : Env) (ht : I.InTime E.T) (hh : 0<I.h)
    (hε : 0<E.ε N) (hN : 2≤N) (back : Bool) (z : Config N) (S₀ : Finset (Fin N)) (i j : Fin N) :
    0≤pointwiseNearTerm I E back z S₀ i j := by
  have hP (i j : Fin N) := pointwise_price_positive I E ht hh hε hN back (z i) (z j)
  have hA : 0≤S4.aStep N := by unfold S4.aStep S4.aOne a0 scH scd scds scD powScale charge likelihoodScale; positivity
  unfold pointwiseNearTerm
  refine add_nonneg (add_nonneg (by positivity [(hP i j).1,(hP i j).2.1,(hP i j).2.2]) ?_) ?_
  · exact sum_nonneg fun l _=>by positivity [(hP i j).1,(hP i j).2.2,(hP i l).2.2]
  · exact sum_nonneg fun l _=>by positivity [(hP i j).1,(hP i j).2.2,(hP j l).2.2]

/-- The endpoint sum of the ratio estimate multiplies into exactly
the two wedge terms of the pointwise statement. -/
theorem pointwise_wedge_eq {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (z : Config N) (S₀ : Finset (Fin N)) (i j : Fin N) (hij : i≠j) :
    S4.aStep N*I.pb E back (z i) (z j)^2/I.pu E back (z i) (z j)+I.pb E back (z i) (z j)*
        (∑ l∈({i,j}:Finset (Fin N)),∑ k∈((S₀.erase i).erase j).filter (fun k=>I.pr E back (z l) (z k)≤I.d),
          I.h*I.pb E back (z l) (z k)/I.pr E back (z i) (z j)) =
      pointwiseNearTerm I E back z S₀ i j := by
  unfold pointwiseNearTerm
  rw [sum_insert (by simpa using hij),sum_singleton,mul_add,mul_sum,mul_sum]
  simp only [add_assoc]
  congr 2 <;> apply sum_congr rfl <;> intro k hk <;> ring

/-- Pure finite-sum assembly of the fixed-source pointwise cost.
Only the near edge cost is used on the near graph. -/
theorem pointwise_sum_bound {N : ℕ} (S₀ : Finset (Fin N)) (i : Fin N)
    (Near : Fin N→Prop) (F B P : Fin N→ℝ) (M C : ℝ) (hC : 0≤C)
    (hB : ∀ j∈S₀.erase i,0≤B j)
    (hMiss : ∑ j∈S₀ᶜ.erase i,F j≤C*M)
    (hFar : ∀ j∈S₀.erase i,¬Near j→F j≤C*B j)
    (hNear : ∀ j∈(S₀.erase i).filter Near,F j≤C*P j) :
    (∑ j∈univ.erase i,F j)≤C*(M+∑ j∈S₀.erase i,B j+∑ j∈(S₀.erase i).filter Near,P j) := by
  classical
  let A := (S₀.erase i).filter Near
  let Bset := (S₀.erase i).filter (fun j=>¬Near j)
  have hSplit : univ.erase i=(S₀ᶜ.erase i)∪A∪Bset := by
    ext j
    by_cases h₁ : j∈S₀ <;> by_cases h₂ : Near j <;> simp [A,Bset,h₁,h₂]
  have hDis₁ : Disjoint (S₀ᶜ.erase i) A := Finset.disjoint_left.mpr fun j hj hk=>
    mem_compl.mp (mem_erase.mp hj).2 (mem_erase.mp (mem_filter.mp hk).1).2
  have hDis₂ : Disjoint ((S₀ᶜ.erase i)∪A) Bset := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    rcases mem_union.mp hj with hj|hj
    · exact mem_compl.mp (mem_erase.mp hj).2 (mem_erase.mp (mem_filter.mp hk).1).2
    · exact (mem_filter.mp hk).2 (mem_filter.mp hj).2
  rw [hSplit,sum_union hDis₂,sum_union hDis₁]
  have ha := sum_le_sum hNear
  have hb := sum_le_sum (fun j hj=>hFar j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  rw [←mul_sum] at ha hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _=>hB j hj)) hC)
  exact (add_le_add (add_le_add hMiss ha) hb').trans_eq (by ring)

end ChaosF.Proofs
