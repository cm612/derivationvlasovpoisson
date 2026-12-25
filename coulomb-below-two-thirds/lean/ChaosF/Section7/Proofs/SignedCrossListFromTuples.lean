module
public import ChaosF.Section7.Proofs.SignedDisjointPrices
public import ChaosF.Section7.Proofs.SignedActualTupleKernels
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- The first restoration price is controlled by the literal cross tree.
Reorienting each original pair puts the cross suffix between coordinates
0 and 2, without identifying any of the four distinct endpoints. -/
theorem signed_cross_list_from_tuples {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Z : Config N) (S : Finset (Fin N)) :
    let E := signedSuffixEdges (F:=F) L A Z S
    let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
    let J := fun i => ‖Jhat F L χ Z i‖
    let w := fun t : Fin 4 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1)*
      signedVisitRow (F:=F) L A Z S (t 2) (t 3)*
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
    (∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Z e d) e d) ≤
      4*scTau N*(∑ t∈I, w t*(J (t 0)+J (t 2))) := by
  classical
  let E := signedSuffixEdges (F:=F) L A Z S
  let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
  let J := fun i => ‖Jhat F L χ Z i‖
  let H := signedRetainedEdge (F:=F) L A Z S .suffix
  let V := signedVisitRow (F:=F) L A Z S
  let K := fun t : Fin 4 → Fin N => V (t 0) (t 1)*V (t 2) (t 3)*H (t 0) (t 2)*
    (J (t 0)+J (t 2))
  let A₀ := E.sigma (fun e => (E.erase e).filter (fun d => SignedEdgeDisjoint e d))
  let Lf := fun i k => Hw F L Z i k*(J i+J k)
  have hV (i j) : 0 ≤ V i j := by unfold V signedVisitRow; split_ifs <;> norm_num
  have hH (i j) : 0 ≤ H i j := by
    unfold H signedRetainedEdge signedReceiverMask
    split_ifs
    · exact signed_suffixH_nonneg F L (Z i) (Z j)
    · exact le_rfl
  have hK (t) : 0 ≤ K t := mul_nonneg (mul_nonneg (mul_nonneg (hV _ _) (hV _ _)) (hH _ _))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  let sw := fun (b : Bool) (e : Fin N×Fin N) => if b then e.swap else e
  have hsw (b : Bool) : Function.Injective (sw b) := by
    cases b
    · exact fun _ _ h => h
    · exact Prod.swap_injective
  have hmem (b) (e) (he : e∈E) :
      (sw b e).1∈S ∧ (sw b e).2∈S ∧ (sw b e).1≠(sw b e).2 ∧
        SufVisit F L A Z (sw b e).1 (sw b e).2 := by
    have hh := Finset.mem_filter.mp he
    have hS := Finset.mem_product.mp hh.1
    cases b
    · exact ⟨hS.1,hS.2,hh.2.1.ne,hh.2.2⟩
    · exact ⟨hS.2,hS.1,hh.2.1.ne.symm,(signed_suf_visit_symm L A Z _ _).mp hh.2.2⟩
  have hDisj (a b : Bool) (e d : Fin N×Fin N) (hd : SignedEdgeDisjoint e d) :
      SignedEdgeDisjoint (sw a e) (sw b d) := by
    cases a <;> cases b <;> simp [sw,SignedEdgeDisjoint] at hd ⊢ <;> tauto
  have hsum (a b : Bool) : (∑ p∈A₀, Lf (sw a p.1).1 (sw b p.2).1) ≤ ∑ t∈I, K t := by
    let f := fun p : Sigma (fun _ : Fin N×Fin N => Fin N×Fin N) =>
      ![(sw a p.1).1,(sw a p.1).2,(sw b p.2).1,(sw b p.2).2]
    have hf : Function.Injective f := by
      rintro ⟨e,d⟩ ⟨e',d'⟩ he
      have h0 : (sw a e).1=(sw a e').1 := congrFun he 0
      have h1 : (sw a e).2=(sw a e').2 := congrFun he 1
      have h2 : (sw b d).1=(sw b d').1 := congrFun he 2
      have h3 : (sw b d).2=(sw b d').2 := congrFun he 3
      have he' := hsw a (Prod.ext h0 h1)
      have hd' := hsw b (Prod.ext h2 h3)
      subst e'; subst d'; rfl
    have hSub : A₀.image f ⊆ I := by
      intro t ht
      obtain ⟨⟨e,d⟩,hp,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨he,hd⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hd,hdis⟩ := Finset.mem_filter.mp hd
      obtain ⟨_,_,h01,_⟩ := hmem a e he
      obtain ⟨_,_,h23,_⟩ := hmem b d (Finset.mem_erase.mp hd).2
      obtain ⟨h02,h03,h12,h13⟩ := hDisj a b e d hdis
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i k hh
      fin_cases i <;> fin_cases k <;> simp [f] at hh ⊢ <;> tauto
    have hTerm (e d) (h : (⟨e,d⟩ : Sigma (fun _ : Fin N×Fin N => Fin N×Fin N))∈A₀) :
        K (f ⟨e,d⟩)=Lf (sw a e).1 (sw b d).1 := by
      obtain ⟨he,hd⟩ := Finset.mem_sigma.mp h
      obtain ⟨hd,hdis⟩ := Finset.mem_filter.mp hd
      obtain ⟨he₀,he₁,_,heV⟩ := hmem a e he
      obtain ⟨hd₀,hd₁,_,hdV⟩ := hmem b d (Finset.mem_erase.mp hd).2
      have hneq := (hDisj a b e d hdis).1
      simp [K,V,H,f,Lf,signedVisitRow,signedRetainedEdge,signedReceiverMask,
        he₀,he₁,hd₀,hd₁,heV,hdV,hneq]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun t _ _ => hK t))
    rw [Finset.sum_image hf.injOn]
    refine Finset.sum_congr rfl ?_
    rintro ⟨e,d⟩ hp
    exact (hTerm e d hp).symm
  have hCp (e d) (hd : d∈E) : edgeCprime (F:=F) L χ Z e d =
      scTau N*(Lf e.1 d.1+Lf e.2 d.1+Lf e.1 d.2+Lf e.2 d.2) := by
    have hneq := (Finset.mem_filter.mp hd).2.1.ne
    unfold edgeCprime cpair
    simp [Lf,J,Finset.sum_insert,hneq]
    ring <;> simp
  have hEq :
      (∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Z e d) e d) =
        scTau N*((∑ p∈A₀,Lf p.1.1 p.2.1)+(∑ p∈A₀,Lf p.1.2 p.2.1)+
          (∑ p∈A₀,Lf p.1.1 p.2.2)+(∑ p∈A₀,Lf p.1.2 p.2.2)) := by
    unfold A₀
    rw [←Finset.sum_sigma' E (fun e => (E.erase e).filter (fun d => SignedEdgeDisjoint e d)) (fun e d => Lf e.1 d.1),
      ←Finset.sum_sigma' E (fun e => (E.erase e).filter (fun d => SignedEdgeDisjoint e d)) (fun e d => Lf e.2 d.1),
      ←Finset.sum_sigma' E (fun e => (E.erase e).filter (fun d => SignedEdgeDisjoint e d)) (fun e d => Lf e.1 d.2),
      ←Finset.sum_sigma' E (fun e => (E.erase e).filter (fun d => SignedEdgeDisjoint e d)) (fun e d => Lf e.2 d.2)]
    simp only [signedDisjointWeight,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : SignedEdgeDisjoint e d
    · have hf₀ (i k : Fin N) : 0 ≤ Lf i k :=
        mul_nonneg (signed_suffixH_nonneg F L (Z i) (Z k))
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have ht : 0 ≤ scTau N := by unfold scTau powScale; positivity
      rw [if_pos h,if_pos h,hCp e d (Finset.mem_erase.mp hd).2,
        max_eq_right (mul_nonneg ht (add_nonneg (add_nonneg (add_nonneg (hf₀ _ _) (hf₀ _ _)) (hf₀ _ _)) (hf₀ _ _)))]
    · simp only [if_neg h]
  change _ ≤ 4*scTau N*(∑ t∈I,K t)
  rw [hEq]
  have h0 := hsum false false
  have h1 := hsum true false
  have h2 := hsum false true
  have h3 := hsum true true
  change (∑ p∈A₀,Lf p.1.1 p.2.1) ≤ _ at h0
  change (∑ p∈A₀,Lf p.1.2 p.2.1) ≤ _ at h1
  change (∑ p∈A₀,Lf p.1.1 p.2.2) ≤ _ at h2
  change (∑ p∈A₀,Lf p.1.2 p.2.2) ≤ _ at h3
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h0 h1) h2) h3)
    (by unfold scTau powScale; positivity)).trans_eq (by ring)

end ChaosF.S7
