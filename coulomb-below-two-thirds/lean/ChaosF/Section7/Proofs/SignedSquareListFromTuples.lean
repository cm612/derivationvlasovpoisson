module
public import ChaosF.Section7.Proofs.SignedLinearListFromTuples
public import ChaosF.Section7.Proofs.SignedDiagonalWeights

@[expose] public section
namespace ChaosF.S7
open Set S6

set_option maxHeartbeats 1500000 in
/-- The exact square list is dominated by the coincident-source triple
and the distinct-source star, with no independent copy of the diagonal. -/
theorem signed_square_list_from_tuples {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Z : Config N) (S : Finset (Fin N)) :
    let E := signedSuffixEdges (F:=F) L A Z S
    let J := fun i => ‖Jhat F L χ Z i‖^2
    let I₃ := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
    let I₄ := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
    let W := fun (t : Fin 4 → Fin N) => signedVisitRow (F:=F) L A Z S (t 0) (t 1)*
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3)
    (∑ e∈E, (edgeDprime (F:=F) L χ Z e)^2) ≤
      4*scTau N^2*((∑ t∈I₃, signedDiagonalWeight (F:=F) L A Z S false t*(2*J (t 0)+2*J (t 2)))+
        ∑ t∈I₄, W t*(2*J (t 0)+J (t 2)+J (t 3))) := by
  classical
  let E := signedSuffixEdges (F:=F) L A Z S
  let J := fun i => ‖Jhat F L χ Z i‖^2
  let I₃ := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let I₄ := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
  let V := signedVisitRow (F:=F) L A Z S
  let H := signedRetainedEdge (F:=F) L A Z S .suffix
  let W := fun (t : Fin 4 → Fin N) => V (t 0) (t 1)*H (t 0) (t 2)*H (t 0) (t 3)
  let D := fun t : Fin 3 → Fin N => signedDiagonalWeight (F:=F) L A Z S false t*(2*J (t 0)+2*J (t 2))
  let K := fun t : Fin 4 → Fin N => W t*(2*J (t 0)+J (t 2)+J (t 3))
  have hV (i j) : 0 ≤ V i j := by unfold V signedVisitRow; split_ifs <;> norm_num
  have hH (i j) : 0 ≤ H i j := by
    unfold H signedRetainedEdge signedReceiverMask
    split_ifs
    · exact signed_suffixH_nonneg F L (Z i) (Z j)
    · exact le_rfl
  have hD (t) : 0 ≤ D t := mul_nonneg (signed_diagonal_weight_le_first L A Z S false t).1
    (by unfold J; positivity)
  have hK (t) : 0 ≤ K t := mul_nonneg (mul_nonneg (mul_nonneg (hV _ _) (hH _ _)) (hH _ _))
    (by unfold J; positivity)
  have hsum (swap : Bool) :
      (∑ e∈E, if swap then signedSquareTupleWeight (F:=F) L χ Z e.2 e.1
        else signedSquareTupleWeight (F:=F) L χ Z e.1 e.2) ≤
        (∑ t∈I₃,D t)+(∑ t∈I₄,K t) := by
    let d := fun e : Fin N × Fin N => if swap then e.swap else e
    let B := fun e : Fin N × Fin N => (Finset.univ.erase (d e).1).erase (d e).2
    let U := E.sigma B
    let U' := U.sigma (fun p => (B p.1).erase p.2)
    let f := fun p : Sigma (fun _ : Fin N × Fin N => Fin N) => ![(d p.1).1,(d p.1).2,p.2]
    let g := fun p : Sigma (fun _ : Sigma (fun _ : Fin N × Fin N => Fin N) => Fin N) =>
      ![(d p.1.1).1,(d p.1.1).2,p.1.2,p.2]
    have hdf : Function.Injective d := by cases swap; exacts [fun _ _ h => h, Prod.swap_injective]
    have hf : Function.Injective f := by
      rintro ⟨e,j⟩ ⟨e',j'⟩ he
      have h0 : (d e).1=(d e').1 := congrFun he 0
      have h1 : (d e).2=(d e').2 := congrFun he 1
      have h2 : j=j' := congrFun he 2
      have he' := hdf (Prod.ext h0 h1)
      subst e'; subst j'; rfl
    have hg : Function.Injective g := by
      rintro ⟨⟨e,j⟩,k⟩ ⟨⟨e',j'⟩,k'⟩ he
      have h0 : (d e).1=(d e').1 := congrFun he 0
      have h1 : (d e).2=(d e').2 := congrFun he 1
      have h2 : j=j' := congrFun he 2
      have h3 : k=k' := congrFun he 3
      have he' := hdf (Prod.ext h0 h1)
      subst e'; subst j'; subst k'; rfl
    have hmem (e) (he : e∈E) :
        (d e).1∈S ∧ (d e).2∈S ∧ (d e).1 ≠ (d e).2 ∧ SufVisit F L A Z (d e).1 (d e).2 := by
      have hh := Finset.mem_filter.mp he
      have hS := Finset.mem_product.mp hh.1
      cases swap
      · exact ⟨hS.1,hS.2,hh.2.1.ne,hh.2.2⟩
      · exact ⟨hS.2,hS.1,hh.2.1.ne.symm,(signed_suf_visit_symm L A Z _ _).mp hh.2.2⟩
    have hB (e j) (hj : j∈B e) : j≠(d e).1 ∧ j≠(d e).2 :=
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,(Finset.mem_erase.mp hj).1⟩
    have hSub : U.image f ⊆ I₃ := by
      intro t ht
      obtain ⟨⟨e,j⟩,hp,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨he,hj⟩ := Finset.mem_sigma.mp hp
      obtain ⟨_,_,h01,_⟩ := hmem e he
      obtain ⟨h20,h21⟩ := hB e j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i k hik
      fin_cases i <;> fin_cases k <;> simp [f] at hik ⊢ <;> tauto
    have hSub' : U'.image g ⊆ I₄ := by
      intro t ht
      obtain ⟨⟨⟨e,j⟩,k⟩,hp,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hej,hk⟩ := Finset.mem_sigma.mp hp
      obtain ⟨he,hj⟩ := Finset.mem_sigma.mp hej
      obtain ⟨_,_,h01,_⟩ := hmem e he
      obtain ⟨h20,h21⟩ := hB e j hj
      obtain ⟨h32,hk'⟩ := Finset.mem_erase.mp hk
      obtain ⟨h30,h31⟩ := hB e k hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i l hil
      fin_cases i <;> fin_cases l <;> simp [g] at hil ⊢ <;> tauto
    let Lf := fun e k l => Hw F L Z (d e).1 k*Hw F L Z (d e).1 l*
      (2*J (d e).1+J k+J l)
    have hF (e j) (he : e∈E) (hj : j∈B e) : D (f ⟨e,j⟩)=Lf e j j := by
      obtain ⟨hi,hj',_,hv⟩ := hmem e he
      have hk := (hB e j hj).1
      simp [D,f,Lf,signed_diagonal_weight_false,signedVisitRow,signedRetainedEdge,signedReceiverMask,
        hi,hj',hv,hk.symm]
      ring
    have hG (e j k) (he : e∈E) (hj : j∈B e) (hk : k∈(B e).erase j) : K (g ⟨⟨e,j⟩,k⟩)=Lf e j k := by
      obtain ⟨hi,hj',_,hv⟩ := hmem e he
      have hki := (hB e k (Finset.mem_erase.mp hk).2).1
      have hji := (hB e j hj).1
      simp [K,W,V,H,g,Lf,signedVisitRow,signedRetainedEdge,signedReceiverMask,hi,hj',hv,hki.symm,hji.symm]
    have hsplit (e) :
        (if swap then signedSquareTupleWeight (F:=F) L χ Z e.2 e.1
                else signedSquareTupleWeight (F:=F) L χ Z e.1 e.2) =
          (∑ j∈B e, Lf e j j)+∑ j∈B e, ∑ k∈(B e).erase j,Lf e j k := by
      have heq : (if swap then signedSquareTupleWeight (F:=F) L χ Z e.2 e.1
                else signedSquareTupleWeight (F:=F) L χ Z e.1 e.2) = ∑ j∈B e, ∑ k∈B e,Lf e j k := by
        cases swap <;> rfl
      rw [heq,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [add_comm,Finset.sum_erase_add _ _ hj]
    have hD' : (∑ e∈E, ∑ j∈B e, Lf e j j) ≤ ∑ t∈I₃,D t := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun t _ _ => hD t))
      rw [Finset.sum_image hf.injOn]
      unfold U
      rw [←Finset.sum_sigma' E B (fun e j => D (f ⟨e,j⟩))]
      exact Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun j hj => (hF e j he hj).symm))
    have hK' : (∑ e∈E, ∑ j∈B e, ∑ k∈(B e).erase j, Lf e j k) ≤ ∑ t∈I₄,K t := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hSub' (fun t _ _ => hK t))
      rw [Finset.sum_image hg.injOn]
      unfold U'
      rw [←Finset.sum_sigma' U (fun p => (B p.1).erase p.2) (fun p k => K (g ⟨p,k⟩))]
      unfold U
      rw [←Finset.sum_sigma' E B (fun e j => ∑ k∈(B e).erase j,K (g ⟨⟨e,j⟩,k⟩))]
      exact Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun j hj =>
        Finset.sum_congr rfl (fun k hk => (hG e j k he hj hk).symm)))
    simp_rw [hsplit,Finset.sum_add_distrib]
    exact add_le_add hD' hK'
  change (∑ e∈E, (edgeDprime (F:=F) L χ Z e)^2) ≤ 4*scTau N^2*((∑ t∈I₃,D t)+(∑ t∈I₄,K t))
  refine (signed_square_tuple_budget L χ Z E).trans ?_
  have hh := add_le_add (hsum false) (hsum true)
  simp only [Bool.false_eq_true,ite_false,ite_true] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ)≤2*scTau N^2)).trans_eq (by ring)

end ChaosF.S7
