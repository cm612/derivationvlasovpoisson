module
public import ChaosF.Section7.Proofs.SignedCrossListFromTuples
public import ChaosF.Section7.Proofs.SignedLocalRetainedEdges

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- The directed exterior tree. The suffix meets the first vertex of
the first visit. The full edge may meet either vertex of that visit. -/
noncomputable def signedExteriorBase {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (a : Bool) (t : Fin 5 → Fin N) : ℝ :=
  signedVisitRow (F:=F) L A Z S (t 0) (t 1)*
    signedVisitRow (F:=F) L A Z S (t 2) (t 3)*
    signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 4)*
    signedRetainedEdge (F:=F) L A Z S .full (t (if a then 1 else 0)) (t 2)

set_option maxHeartbeats 1700000 in
/-- Keep the literal disjoint D−C complement: the fifth slot is outside
both pairs. Only the two possible full-edge attachments remain. -/
theorem signed_exterior_list_from_tuples {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Z : Config N) (S : Finset (Fin N)) :
    let E := signedSuffixEdges (F:=F) L A Z S
    let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
    let J := fun i => ‖Jhat F L χ Z i‖
    let W := fun a => ∑ t∈I, signedExteriorBase (F:=F) L A Z S a t*(J (t 0)+J (t 4))
    (∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d =>
      (edgeDprime (F:=F) L χ Z e-edgeCprime (F:=F) L χ Z e d)*edgeBprime (F:=F) L.I.a Z e d) e d) ≤
      4*scTau N*(W false+W true) := by
  classical
  let E := signedSuffixEdges (F:=F) L A Z S
  let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
  let J := fun i => ‖Jhat F L χ Z i‖
  let H := signedRetainedEdge (F:=F) L A Z S .suffix
  let V := signedVisitRow (F:=F) L A Z S
  let B := signedRetainedEdge (F:=F) L A Z S .full
  let C := fun i j => coarseBcap F N L.I.a (Z i) (Z j)
  let K := fun a (t : Fin 5 → Fin N) => signedExteriorBase (F:=F) L A Z S a t*(J (t 0)+J (t 4))
  let U := E.sigma (fun e => (E.erase e).filter (fun d => SignedEdgeDisjoint e d))
  let R := fun (e d : Fin N×Fin N) => ((Finset.univ.erase e.1).erase e.2) \ ({d.1,d.2}:Finset (Fin N))
  let U' := U.sigma (fun p => R p.1 p.2)
  let Lf := fun i k => Hw F L Z i k*(J i+J k)
  let sw := fun (b : Bool) (e : Fin N×Fin N) => if b then e.swap else e
  let G := fun (a b c : Bool) (e d : Fin N×Fin N) k =>
    Lf (sw b e).1 k*C (if a then (sw b e).2 else (sw b e).1) (sw c d).1
  have hC (i j) : 0 ≤ C i j := le_min zero_le_one (coarseB_nonneg _ _ _ _ _)
  have hLf (i k) : 0 ≤ Lf i k :=
    mul_nonneg (signed_suffixH_nonneg F L (Z i) (Z k)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hK (a t) : 0 ≤ K a t := by
    have he (k : SignedEdgeKind) (i j : Fin N) : 0 ≤ signedRetainedEdge (F:=F) L A Z S k i j :=
      (signed_local_retained_edge_eq (F:=F) L A Z S k i j ) ▸
        signed_local_retained_edge_nonneg (F:=F) L A S k i j (Z i) (Z j)
    unfold K signedExteriorBase
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (he .visit _ _) (he .visit _ _)) (he .suffix _ _)) (he .full _ _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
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
  have hR (b c : Bool) (e d : Fin N×Fin N) (k : Fin N) (hk : k∈R e d) :
      k≠(sw b e).1 ∧ k≠(sw b e).2 ∧ k≠(sw c d).1 ∧ k≠(sw c d).2 := by
    have h₀ : k≠e.1 ∧ k≠e.2 ∧ k≠d.1 ∧ k≠d.2 := by
      simp [R] at hk
      tauto
    cases b <;> cases c <;> simp [sw] at * <;> tauto
  have hTerm (a b c : Bool) : (∑ p∈U',G a b c p.1.1 p.1.2 p.2) ≤ ∑ t∈I,K a t := by
    let f := fun p : Sigma (fun _ : Sigma (fun _ : Fin N×Fin N => Fin N×Fin N) => Fin N) =>
      ![(sw b p.1.1).1,(sw b p.1.1).2,(sw c p.1.2).1,(sw c p.1.2).2,p.2]
    have hf : Function.Injective f := by
      rintro ⟨⟨e,d⟩,k⟩ ⟨⟨e',d'⟩,k'⟩ he
      have h0 : (sw b e).1=(sw b e').1 := congrFun he 0
      have h1 : (sw b e).2=(sw b e').2 := congrFun he 1
      have h2 : (sw c d).1=(sw c d').1 := congrFun he 2
      have h3 : (sw c d).2=(sw c d').2 := congrFun he 3
      have h4 : k=k' := congrFun he 4
      have he' := hsw b (Prod.ext h0 h1)
      have hd' := hsw c (Prod.ext h2 h3)
      subst e'; subst d'; subst k'; rfl
    have hSub : U'.image f ⊆ I := by
      intro t ht
      obtain ⟨⟨⟨e,d⟩,k⟩,hp,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hed,hk⟩ := Finset.mem_sigma.mp hp
      obtain ⟨he,hd⟩ := Finset.mem_sigma.mp hed
      obtain ⟨hd,hdis⟩ := Finset.mem_filter.mp hd
      obtain ⟨_,_,h01,_⟩ := hmem b e he
      obtain ⟨_,_,h23,_⟩ := hmem c d (Finset.mem_erase.mp hd).2
      obtain ⟨h02,h03,h12,h13⟩ := hDisj b c e d hdis
      obtain ⟨h40,h41,h42,h43⟩ := hR b c e d k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i l hil
      fin_cases i <;> fin_cases l <;> simp [f] at hil ⊢ <;> tauto
    have hPoint (e d k) (hp : (⟨⟨e,d⟩,k⟩ : Sigma (fun _ : Sigma (fun _ : Fin N×Fin N => Fin N×Fin N) => Fin N))∈U') :
        K a (f ⟨⟨e,d⟩,k⟩)=G a b c e d k := by
      obtain ⟨hed,hk⟩ := Finset.mem_sigma.mp hp
      obtain ⟨he,hd⟩ := Finset.mem_sigma.mp hed
      obtain ⟨hd,hdis⟩ := Finset.mem_filter.mp hd
      obtain ⟨he₀,he₁,_,heV⟩ := hmem b e he
      obtain ⟨hd₀,hd₁,_,hdV⟩ := hmem c d (Finset.mem_erase.mp hd).2
      obtain ⟨h02,_,h12,_⟩ := hDisj b c e d hdis
      have h40 := (hR b c e d k hk).1.symm
      cases a <;>
        simp [K,signedExteriorBase,G,f,C,Lf,signedVisitRow,signedRetainedEdge,signedReceiverMask,
          he₀,he₁,hd₀,hd₁,heV,hdV,h02,h12,h40] <;> ring
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun t _ _ => hK a t))
    rw [Finset.sum_image hf.injOn]
    exact Finset.sum_congr rfl (fun ⟨⟨e,d⟩,k⟩ hp => (hPoint e d k hp).symm)
  have hBe (e d) (hd : d∈E) : edgeBprime (F:=F) L.I.a Z e d =
      C e.1 d.1+C e.2 d.1+C e.1 d.2+C e.2 d.2 := by
    have hn := (Finset.mem_filter.mp hd).2.1.ne
    unfold edgeBprime bpair
    simp only [Fin.isValue,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false]
    simp [Finset.sum_insert,hn,C,coarseBcap,coarseB_eq]
    ring
  let f := fun (p : Sigma (fun _ : Fin N×Fin N => Fin N×Fin N)) k =>
    (Lf p.1.1 k+Lf p.1.2 k)*
      (C p.1.1 p.2.1+C p.1.2 p.2.1+C p.1.1 p.2.2+C p.1.2 p.2.2)
  have hEq : (∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d =>
      (edgeDprime (F:=F) L χ Z e-edgeCprime (F:=F) L χ Z e d)*edgeBprime (F:=F) L.I.a Z e d) e d) =
      scTau N*(∑ p∈U',f p.1 p.2) := by
    rw [←Finset.sum_sigma' U (fun p => R p.1 p.2) f]
    unfold U
    rw [←Finset.sum_sigma' E (fun e => (E.erase e).filter (fun d => SignedEdgeDisjoint e d))
      (fun e d => ∑ k∈R e d,f ⟨e,d⟩ k)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [Finset.mul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    by_cases hdis : SignedEdgeDisjoint e d
    · rw [if_pos hdis,signedDisjointWeight,if_pos hdis,signed_disjoint_price_complement L χ Z e d hdis,
        hBe e d (Finset.mem_erase.mp hd).2]
      change max 0 ((scTau N*(∑ k ∈ R e d, (Lf e.1 k+Lf e.2 k)))*
        (C e.1 d.1+C e.2 d.1+C e.1 d.2+C e.2 d.2)) = _
      rw [max_eq_right (mul_nonneg (mul_nonneg (by unfold scTau powScale; positivity)
        (Finset.sum_nonneg fun _ _ => add_nonneg (hLf _ _) (hLf _ _)))
        (add_nonneg (add_nonneg (add_nonneg (hC _ _) (hC _ _)) (hC _ _)) (hC _ _)))]
      unfold f
      rw [mul_assoc,Finset.sum_mul]
    · simp [signedDisjointWeight,hdis]
  have hsplit (p : Sigma (fun _ : Sigma (fun _ : Fin N×Fin N => Fin N×Fin N) => Fin N)) :
      f p.1 p.2 =
        (G false false false p.1.1 p.1.2 p.2+G true false false p.1.1 p.1.2 p.2+
         G false true false p.1.1 p.1.2 p.2+G true true false p.1.1 p.1.2 p.2)+
        (G false false true p.1.1 p.1.2 p.2+G true false true p.1.1 p.1.2 p.2+
         G false true true p.1.1 p.1.2 p.2+G true true true p.1.1 p.1.2 p.2) := by
    simp only [f,G,sw,Bool.false_eq_true,if_true,if_false,Prod.fst_swap,Prod.snd_swap]
    ring
  change (∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d =>
    (edgeDprime (F:=F) L χ Z e-edgeCprime (F:=F) L χ Z e d)*edgeBprime (F:=F) L.I.a Z e d) e d) ≤
    4*scTau N*((∑ t∈I,K false t)+(∑ t∈I,K true t))
  rw [hEq]
  simp_rw [hsplit,Finset.sum_add_distrib]
  have h := add_le_add
    (add_le_add (add_le_add (add_le_add (hTerm false false false) (hTerm true false false))
      (hTerm false true false)) (hTerm true true false))
    (add_le_add (add_le_add (add_le_add (hTerm false false true) (hTerm true false true))
      (hTerm false true true)) (hTerm true true true))
  exact (mul_le_mul_of_nonneg_left h (by unfold scTau powScale; positivity)).trans_eq (by ring)

end ChaosF.S7
