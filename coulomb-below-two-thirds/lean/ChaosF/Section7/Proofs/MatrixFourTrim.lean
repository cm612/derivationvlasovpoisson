module
public import ChaosF.Section7.Proofs.MatrixFractionalTrim

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- The fourth label belongs to a near edge of the partner. Expand
only through that near graph to preserve the frozen source list. -/
theorem matrix_four_trim {V : Type*} [Fintype V] [DecidableEq V]
    (S₀ : Finset V) (P : V→V→Prop)
    (hsP : ∀ i j,P i j→P j i) (DP : ℕ)
    (hDP : ∀ i∈S₀,(S₀.filter (P i)).card≤DP)
    (T : (Fin 4→V)→ℝ) (hT : ∀ a,0≤T a)
    (A k : ℝ) (hA : 0<A) (hk : 0<k)
    (hG : ∀ w : (Fin 4→V)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*T a≤J)→
      ∑ a,w a*T a≤2*Real.exp 1*A+2*k*4*J) :
    ∃ O : Finset V,(O.card:ℝ)≤(1+DP)*(4*(2*Real.exp 1+8)*k) ∧
      ∀ S⊆S₀\O,
      ∑ a∈Finset.univ.filter (fun a : Fin 4→V=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
          P (a 0) (a 3)),T a≤(2*Real.exp 1+8)*A := by
  let Good := fun a : Fin 4→V=>(∀ q,a q∈S₀) ∧ P (a 0) (a 3)
  let T' := fun a=>if Good a then T a else 0
  have hT' (a : Fin 4→V) : 0≤T' a := by unfold T'; split_ifs <;> first | exact hT a | exact le_rfl
  have hG' (w : (Fin 4→V)→ℝ) (hw : ∀ a,0≤w a ∧ w a≤1) (J : ℝ) (hJ : 0≤J)
      (hj : ∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*T' a≤J) :
      ∑ a,w a*T' a≤2*Real.exp 1*A+2*k*4*J := by
    let w' := fun a=>if Good a then w a else 0
    have hw' (a : Fin 4→V) : 0≤w' a ∧ w' a≤1 := by unfold w'; split_ifs <;> first | exact hw a | norm_num
    have he (a : Fin 4→V) : w' a*T a=w a*T' a := by unfold w' T'; split_ifs <;> simp
    exact (by simpa only [he] using hG w' hw' J hJ (fun i=>by simpa only [he] using hj i))
  let support := fun a : Fin 4→V=>Finset.univ.image a
  have hcard (a : Fin 4→V) : (support a).card≤4 := card_image_le.trans_eq (by simp)
  obtain ⟨O,hO,hMass⟩ := matrix_fractional_confidence_trim support 4 hcard T' hT' A k hA hk hG'
  obtain ⟨O₁,hO₁,hO₁card,hO₁exp⟩ := matrix_expand_neighbors S₀ O P hsP DP hDP
  have hc₁ : (O₁.card:ℝ)≤(1+DP)*(O.card:ℝ) := by exact_mod_cast hO₁card
  norm_num at hO
  refine ⟨O₁,hc₁.trans (mul_le_mul_of_nonneg_left hO (by positivity)),?_⟩
  intro S hS
  let GoodS := fun a : Fin 4→V=>Good a ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S
  have havoid (a : Fin 4→V) (ha : GoodS a) : Disjoint O (support a) := by
    obtain ⟨⟨hS₀,hP⟩,ha₀,ha₁,ha₂⟩ := ha
    have h0 : a 0∉O₁ := (mem_sdiff.mp (hS ha₀)).2
    have h1 : a 1∉O₁ := (mem_sdiff.mp (hS ha₁)).2
    have h2 : a 2∉O₁ := (mem_sdiff.mp (hS ha₂)).2
    have h3 : a 3∉O := fun h3=>h0 (hO₁exp _ (hS₀ _) _ (hS₀ _) hP h3)
    apply disjoint_left.mpr
    intro i hi ho
    obtain ⟨j,_,rfl⟩ := mem_image.mp ho
    fin_cases j
    · exact h0 (hO₁ hi)
    · exact h1 (hO₁ hi)
    · exact h2 (hO₁ hi)
    · exact h3 hi
  have hEq : (Finset.univ.filter (fun a : Fin 4→V=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ P (a 0) (a 3)))=
      Finset.univ.filter GoodS := by ext a; simp only [GoodS,Good,mem_filter,mem_univ,true_and]; tauto
  rw [hEq]
  have he : (∑ a∈Finset.univ.filter GoodS,T a)=∑ a∈Finset.univ.filter GoodS,T' a :=
    sum_congr rfl fun a ha=>by unfold T'; rw [ite_eq_left (mem_filter.mp ha).2.1]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (t:=Finset.univ.filter (fun a=>Disjoint O (support a))) ?_ (fun a _ _=>hT' a)).trans ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,havoid a (mem_filter.mp ha).2⟩
  · norm_num at hMass ⊢
    exact hMass

end ChaosF.Proofs
