module
public import ChaosF.Section5.Proofs.CoefSelect
public import ChaosF.Section5.Proofs.CoefLocation

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Sum over directed pairs equals the iterated row sum with the
original source list, including sources subsequently omitted as
receiving anchors. -/
theorem coef_directed_sum {N : ℕ} (D : Finset (Fin N)) (R : Fin N→Fin N→Prop)
    (v : Fin N→Fin N→ℝ) :
    (∑ i∈Dᶜ,∑ j∈univ.filter (R i),v i j)=
      ∑ p∈univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ R p.1 p.2),v p.1 p.2 := by
  classical
  rw [sum_filter]
  rw [← Finset.univ_product_univ,Finset.sum_product]
  simp only [sum_filter]
  rw [show Dᶜ = univ.filter (fun i=>i∉D) by ext i; simp]
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈D
  · simp [hi]
  · simp [hi]

/-- Transfer the symmetric envelope's degree, cap and square
budgets to an arbitrary matrix dominated off the diagonal. -/
theorem coef_transfer {N : ℕ} (U : Phase→Phase→ℝ) (w : Config N)
    (hU : ∀ x y,0 ≤ U x y) (hSym : ∀ x y,U x y=U y x)
    (A : Fin N→Fin N→Phase) (hdiag : ∀ i,A i i=0)
    (hA : ∀ i j, i≠j→‖A i j‖ ≤ U (w i) (w j)) (D : Finset (Fin N))
    (t s K J : ℝ) (ht : 0 < t) (hs : 0 ≤ s)
    (hrow : ∀ i∉D,((univ.filter fun j=>i≠j ∧ t < U (w i) (w j)).card:ℝ) ≤ K)
    (hcap : ∀ i∉D,∀ j,i≠j→U (w i) (w j)^2 ≤ s)
    (hsum : ∀ A' : Finset (Fin N×Fin N),
        (∀ p∈A',p.1∉D ∧ p.1≠p.2 ∧ t < U (w p.1) (w p.2)) →
        ∑ p∈A',U (w p.1) (w p.2)^2 ≤ J) :
    (∀ i∈Dᶜ,((univ.filter fun j=>t < ‖A i j‖ ∨ t < ‖A j i‖).card:ℝ) ≤ K) ∧
    (∀ i∈Dᶜ,∀ j,‖A i j‖ ≤ Real.sqrt s) ∧
    ∑ i∈Dᶜ,∑ j∈(univ.erase i).filter (fun j=>t < ‖A i j‖),‖A i j‖^2 ≤ J := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hi' := mem_compl.mp hi
    have hsub : (univ.filter fun j=>t < ‖A i j‖ ∨ t < ‖A j i‖)⊆univ.filter (fun j=>i≠j ∧ t < U (w i) (w j)) := by
      intro j hj
      have h := (mem_filter.mp hj).2
      have hij : i≠j := by
        intro he; subst j; rw [hdiag,norm_zero] at h; exact (not_lt_of_ge ht.le) (h.elim id id)
      refine mem_filter.mpr ⟨mem_univ _,hij,?_⟩
      rcases h with h|h
      · exact h.trans_le (hA i j hij)
      · rw [hSym]; exact h.trans_le (hA j i hij.symm)
    exact (show ((univ.filter fun j=>t < ‖A i j‖ ∨ t < ‖A j i‖).card:ℝ) ≤ (univ.filter fun j=>i≠j ∧ t < U (w i) (w j)).card by exact_mod_cast Finset.card_le_card hsub).trans (hrow i hi')
  · intro i hi j
    by_cases he : i=j
    · subst j; rw [hdiag,norm_zero]; exact Real.sqrt_nonneg _
    · exact (hA i j he).trans ((Real.le_sqrt (hU _ _) hs).2 (hcap i (mem_compl.mp hi) j he))
  · let R := fun i j=>i≠j ∧ t < ‖A i j‖
    let B := univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ R p.1 p.2)
    have he (i : Fin N) : (univ.erase i).filter (fun j=>t < ‖A i j‖)=univ.filter (R i) := by
      ext j; simp [R,ne_comm]
    simp_rw [he]
    have hh : (∑ i∈Dᶜ,∑ j∈univ.filter (R i),‖A i j‖^2)=∑ p∈B,‖A p.1 p.2‖^2 := by
      convert coef_directed_sum D R (fun i j=>‖A i j‖^2) using 1
      · apply sum_congr rfl
        intro i _
        apply sum_congr
        · ext j; simp
        · intro j _; rfl
      · apply sum_congr
        · ext p; simp [B]
        · intro p _; rfl
    rw [hh]
    change (∑ p∈B,‖A p.1 p.2‖^2) ≤ J
    refine (sum_le_sum (fun p hp=>pow_le_pow_left₀ (norm_nonneg _) (hA p.1 p.2 (mem_filter.mp hp).2.2.1) 2)).trans ?_
    apply hsum
    intro p hp
    have h := (mem_filter.mp hp).2
    exact ⟨h.1,h.2.1,h.2.2.trans_le (hA _ _ h.2.1)⟩

end ChaosF.Proofs
