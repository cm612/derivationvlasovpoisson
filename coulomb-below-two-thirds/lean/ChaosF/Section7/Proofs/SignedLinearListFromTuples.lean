module

public import ChaosF.Section7.Proofs.SignedFirstTwoWeights
public import ChaosF.Section7.Proofs.SignedActualTupleKernels
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- The first whole-list budget is bounded by the two actual rooted
three-label weights. The inner leaf remains unrestricted outside the
two endpoints, whether or not it belongs to the retained list. -/
theorem signed_linear_list_from_tuples {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Zh : Config N) (S : Finset (Fin N)) :
    let E := signedSuffixEdges (F:=F) L A Zh S
    let J := fun i => ‖Jhat F L χ Zh i‖
    let T := fun t : Fin 3 → Fin N => signedVisitRow (F:=F) L A Zh S (t 0) (t 1) *
      signedRetainedEdge (F:=F) L A Zh S .suffix (t 0) (t 2)
    (∑ e∈E, edgeDprime (F:=F) L χ Zh e) ≤ 2*scTau N*
      (∑ t ∈ Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t),
        T t*(J (t 0)+J (t 2))) := by
  classical
  let E := signedSuffixEdges (F:=F) L A Zh S
  let J := fun i => ‖Jhat F L χ Zh i‖
  let T := fun t : Fin 3 → Fin N => signedVisitRow (F:=F) L A Zh S (t 0) (t 1) *
      signedRetainedEdge (F:=F) L A Zh S .suffix (t 0) (t 2)
  let V := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let K := fun t : Fin 3 → Fin N => T t*(J (t 0)+J (t 2))
  have hJ (i j) : 0 ≤ signedVisitRow (F:=F) L A Zh S i j := by
    unfold signedVisitRow
    split_ifs <;> norm_num
  have hH (i j) : 0 ≤ signedRetainedEdge (F:=F) L A Zh S .suffix i j := by
    unfold signedRetainedEdge signedReceiverMask
    split_ifs
    · exact signed_suffixH_nonneg F L (Zh i) (Zh j)
    · exact le_rfl
  have hK (t) : 0 ≤ K t := mul_nonneg (mul_nonneg (hJ _ _) (hH _ _))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum (swap : Bool) :
      (∑ e∈E, if swap then signedLinearTupleWeight (F:=F) L χ Zh e.2 e.1
      else signedLinearTupleWeight (F:=F) L χ Zh e.1 e.2) ≤ ∑ t∈V, K t := by
    let d := fun e : Fin N × Fin N => if swap then e.swap else e
    let B := fun e : Fin N × Fin N => (Finset.univ.erase (d e).1).erase (d e).2
    let U := E.sigma B
    let f := fun p : Sigma (fun _ : Fin N × Fin N => Fin N) => ![(d p.1).1,(d p.1).2,p.2]
    have hinj : Function.Injective f := by
      rintro ⟨e,j⟩ ⟨e',j'⟩ h
      have h0 : (d e).1=(d e').1 := congrFun h 0
      have h1 : (d e).2=(d e').2 := congrFun h 1
      have h2 : j=j' := congrFun h 2
      cases swap <;> simp [d] at h0 h1 <;> cases e <;> cases e' <;> simp_all
    have hmem (p) (hp : p∈U) :
        (d p.1).1∈S ∧ (d p.1).2∈S ∧ (d p.1).1 ≠ (d p.1).2 ∧
        SufVisit F L A Zh (d p.1).1 (d p.1).2 ∧ p.2 ≠ (d p.1).1 ∧ p.2 ≠ (d p.1).2 := by
      have h := (Finset.mem_sigma.mp hp)
      have hh := Finset.mem_filter.mp h.1
      have hS := Finset.mem_product.mp hh.1
      have hD := Finset.mem_erase.mp h.2
      have hd := Finset.mem_erase.mp hD.2
      cases swap
      · exact ⟨hS.1,hS.2,hh.2.1.ne,hh.2.2,hd.1,hD.1⟩
      · exact ⟨hS.2,hS.1,hh.2.1.ne.symm,(signed_suf_visit_symm L A Zh _ _).mp hh.2.2,hd.1,hD.1⟩
    have hSub : U.image f ⊆ V := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_,_,h01,_,h20,h21⟩ := hmem p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
    have hTerm (p) (hp : p∈U) :
        K (f p) = Hw F L Zh (d p.1).1 p.2*(J ((d p.1).1)+J p.2) := by
      obtain ⟨hi,hj,_,hv,hki,_⟩ := hmem p hp
      simp [K,T,f,signedVisitRow,signedRetainedEdge,signedReceiverMask,hi,hj,hv,hki.symm]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun t _ _ => hK t))
    rw [Finset.sum_image (hinj.injOn)]
    unfold U
    rw [← Finset.sum_sigma' E B (fun e j => K (f ⟨e,j⟩))]
    apply Finset.sum_congr rfl
    intro e he
    have hEq (e') : (if swap then signedLinearTupleWeight (F:=F) L χ Zh e'.2 e'.1
        else signedLinearTupleWeight (F:=F) L χ Zh e'.1 e'.2) =
      ∑ j∈B e', Hw F L Zh (d e').1 j*(J ((d e').1)+J j) := by
      cases swap <;> rfl
    rw [hEq]
    exact Finset.sum_congr rfl (fun j hj => (hTerm ⟨e,j⟩ (Finset.mem_sigma.mpr ⟨he,hj⟩)).symm)
  change (∑ e∈E, edgeDprime (F:=F) L χ Zh e) ≤ 2*scTau N*(∑ t∈V,K t)
  rw [signed_linear_tuple_budget]
  have hh := add_le_add (hsum false) (hsum true)
  exact (mul_le_mul_of_nonneg_left hh (by unfold scTau powScale; positivity)).trans_eq (by ring)

end ChaosF.S7
