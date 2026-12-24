module
public import ChaosF.Section4.Proofs.FdiffEdgeWeights
public import ChaosF.Section4.Proofs.FdiffPriceSquare
public import ChaosF.Section4.Proofs.RatioPrefix

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Edge budgets for any symmetric subset of near edges incident to
the final targets. All quantitative tests are imposed on the fixed
source list before the target removals. -/
theorem fdiff_near_weights {N : ℕ} (I : Step N) (E : Env) (Z : Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hI : I.Scales) (he : 0<E.ε N)
    (back : Bool) (S D Vset : Finset (Fin N)) (Λ Cp : ℝ) (hΛ : 0≤Λ) (hCp : 0<Cp) (mp : ℕ)
    (hp : I.Prices E back Λ S Z) (hp' : I.InnerPrices E back Λ S Z)
    (Q : Fin N → Fin N → Prop) (hQ : ∀ i j,Q i j↔Q j i)
    (hnear : ∀ i j,Q i j → I.near E back (Z i) (Z j))
    (hD : ∀ i∈S,∀ j∈S.erase i,Q i j → i∉D ∧ j∉D)
    (hV : ∀ i∈S,∀ j∈S.erase i,Q i j → i∈Vset)
    (A : Fin N → Fin N → ℝ) (R M : Fin N → ℝ)
    (hA : ∀ i j,0≤A i j) (hR : ∀ i,0≤R i) (hM : ∀ i,0≤M i)
    (hPrice : ∑ i∈Dᶜ,∑ j∈(Dᶜ.erase i).filter (fun j=>I.near E back (Z i) (Z j) ∧
         I.pb E back (Z i) (Z j)^2/I.pu E back (Z i) (Z j)≤I.h/likelihoodScale N ∧
         I.h*I.pb E back (Z i) (Z j)/I.pr E back (Z i) (Z j)≤Omega (E.ε N) I.h N),
        I.h*I.pb E back (Z i) (Z j)/I.pr E back (Z i) (Z j)*(A i j+charge N*I.h)≤
          Cp*logScale N^mp*(I.h*CPlus (E.ε N) I.h I.d N)) :
    let b := fun i j=>I.pb E back (Z i) (Z j)
    let u := fun i j=>I.pu E back (Z i) (Z j)
    let r := fun i j=>I.pr E back (Z i) (Z j)
    let U := fun i j=>I.h*b i j/r i j
    let V := fun i j=>∑ k∈((S.erase i).erase j).filter (fun k=>r i k≤I.d),b i k
    let Ω := Omega (E.ε N) I.h N
    fdiffEdgeSum S Q (fun i j=>b i j^2/u i j)≤Λ*I.h ∧
    fdiffEdgeSum S Q (fun i j=>U i j*(V i j+V j i))≤2*Λ*(I.h*Real.sqrt ((N:ℝ)*I.h^3)) ∧
    fdiffEdgeSum S Q (fun i j=>U i j*(A i j+A j i+4*Cf*charge N*I.h))≤
      (1+2*Cf)*2*Cp*logScale N^mp*(I.h*CPlus (E.ε N) I.h I.d N) ∧
    fdiffEdgeSum S Q (fun i j=>U i j*(R i+R j))≤
      2*Real.sqrt (2*Λ*logScale N^2*I.h^3/(E.ε N)^2)*Real.sqrt (Λ*(∑ i∈S,R i^2)) ∧
    fdiffEdgeSum S Q (fun i j=>U i j*(M i+M j))≤2*Ω*Λ*(∑ i∈Vset,M i) := by
  classical
  intro b u r U V Ω
  obtain ⟨hh,_,_,_,_⟩ := miss_step_scales I hN hI
  have hq : 0≤charge N := by unfold charge; positivity
  have hCf := hE.data.C_pos
  have hr (i j : Fin N) : 0<r i j := (ratio_price_min I E hE ht hN back (Z i) (Z j)).2.1
  have hu (i j : Fin N) : 0<u i j := (div_pos (hr i j) hh).trans_le (le_max_right _ _)
  have hb (i j : Fin N) : 0≤b i j := by
    change 0≤charge N/(r i j*u i j)
    exact div_nonneg hq (mul_nonneg (hr i j).le (hu i j).le)
  have hU (i j : Fin N) : 0≤U i j := div_nonneg (mul_nonneg hh.le (hb i j)) (hr i j).le
  have hUsym (i j : Fin N) : U i j=U j i := by unfold U b r; rw [ratio_pb_symm I E back (Z i) (Z j),ratio_pr_symm I E back (Z i) (Z j)]
  have hV' (i j : Fin N) : 0≤V i j := sum_nonneg fun k _=>hb _ _
  have hΩ : 0≤Ω := by unfold Ω Omega charge likelihoodScale; positivity
  let P := fun i j=> I.near E back (Z i) (Z j)
  have hsub (i : Fin N) : (S.erase i).filter (Q i)⊆(S.erase i).filter (P i) := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hnear i j (mem_filter.mp hj).2⟩
  have hdegree (i : Fin N) (hi : i∈S) : (((S.erase i).filter (Q i)).card:ℝ)≤Λ :=
    (by exact_mod_cast (Finset.card_le_card (hsub i)) : (((S.erase i).filter (Q i)).card:ℝ)≤(((S.erase i).filter (P i)).card:ℝ)).trans (hp.degree i hi)
  have hmono (F : Fin N → Fin N → ℝ) (hF : ∀ i j,0≤F i j) : fdiffEdgeSum S Q F≤fdiffEdgeSum S P F := by
    unfold fdiffEdgeSum
    exact sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg (hsub i) fun j _ _=>hF i j
  have hsymmetric (W : Fin N → Fin N → ℝ) :
      fdiffEdgeSum S Q (fun i j=>U i j*(W i j+W j i))=2*fdiffEdgeSum S Q (fun i j=>U i j*W i j) := by
    simp_rw [mul_add,fdiff_edge_add]
    have h : fdiffEdgeSum S Q (fun i j=>U i j*W j i)=fdiffEdgeSum S Q (fun i j=>U i j*W i j) := by
      calc
        _ = fdiffEdgeSum S Q (fun i j=>U j i*W j i) := by unfold fdiffEdgeSum; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; change U i j*W j i=U j i*W j i; rw [hUsym i j]
        _ = _ := fdiff_edgeSwap S Q hQ (fun i j=>U i j*W i j)
    rw [h]; ring
  refine ⟨(hmono _ fun i j=>div_nonneg (sq_nonneg _) (hu i j).le).trans hp.sum₁,?_,?_,?_,?_⟩
  · rw [hsymmetric V,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (hmono _ (fun i j=>mul_nonneg (hU i j) (hV' i j))).trans ?_
    unfold fdiffEdgeSum
    simp_rw [V,mul_sum]
    have ht₁ (i j k : Fin N) : U i j*b i k=I.h*b i j*b i k/r i j := by unfold U; ring
    simp_rw [ht₁]
    exact hp.sum₂
  · let W := fun i j=>A i j+charge N*I.h
    have hW : ∀ i j,0≤W i j := fun i j=>add_nonneg (hA i j) (mul_nonneg hq hh.le)
    have hW' (i j : Fin N) : A i j+A j i+4*Cf*charge N*I.h≤(1+2*Cf)*(W i j+W j i) := by
      unfold W
      nlinarith [mul_nonneg hCf.le (hA i j),mul_nonneg hCf.le (hA j i),mul_nonneg hq hh.le]
    calc
      _ ≤ fdiffEdgeSum S Q (fun i j=>U i j*((1+2*Cf)*(W i j+W j i))) := by unfold fdiffEdgeSum; exact sum_le_sum fun i _=>sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hW' i j) (hU i j)
      _ = (1+2*Cf)*2*fdiffEdgeSum S Q (fun i j=>U i j*W i j) := by
        have h (i j : Fin N) : U i j*((1+2*Cf)*(W i j+W j i))=(1+2*Cf)*(U i j*(W i j+W j i)) := by ring
        simp_rw [h,fdiff_edge_mul,hsymmetric W]; ring
      _ ≤ _ := by
        let Ptest := fun i j=>P i j ∧ b i j^2/u i j≤I.h/likelihoodScale N ∧ U i j≤Ω
        have ht : ∑ i∈S,∑ j∈(S.erase i).filter (Q i),U i j*W i j≤
            ∑ i∈Dᶜ,∑ j∈(Dᶜ.erase i).filter (Ptest i),U i j*W i j := by
          -- The rows with no eligible partners may be dropped before extending to Dᶜ.
          have hs : ∑ i∈S,∑ j∈(S.erase i).filter (Q i),U i j*W i j=
              ∑ i∈S.filter (fun i=>i∉D),∑ j∈(S.erase i).filter (Q i),U i j*W i j := by
            symm; apply sum_subset (filter_subset _ _)
            intro i hi hn
            have hiD : i∈D := by by_contra h; exact hn (mem_filter.mpr ⟨hi,h⟩)
            have hz : (S.erase i).filter (Q i)=∅ := eq_empty_iff_forall_notMem.mpr fun j hj=>(hD i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1 hiD
            simp [hz]
          rw [hs]
          have hsubrow (i : Fin N) (hi : i∈S.filter (fun i=>i∉D)) : (S.erase i).filter (Q i)⊆(Dᶜ.erase i).filter (Ptest i) := by
            intro j hj
            have hiS := (mem_filter.mp hi).1
            have hj' := (mem_filter.mp hj).1
            have hjS := mem_of_mem_erase hj'
            have hij := (ne_of_mem_erase hj').symm
            have hN := hnear i j (mem_filter.mp hj).2
            have hjD := (hD i hiS j hj' (mem_filter.mp hj).2).2
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm,mem_compl.mpr hjD⟩,hN,hp.max₁ i hiS j hjS hij hN,hp'.omega i hiS j hjS hij hN⟩
          refine (sum_le_sum fun i hi=>sum_le_sum_of_subset_of_nonneg (hsubrow i hi) fun j _ _=>mul_nonneg (hU i j) (hW i j)).trans ?_
          apply sum_le_sum_of_subset_of_nonneg
          · exact fun i hi=>mem_compl.mpr (mem_filter.mp hi).2
          · exact fun i _ _=>sum_nonneg fun j _=>mul_nonneg (hU i j) (hW i j)
        exact (mul_le_mul_of_nonneg_left ((show fdiffEdgeSum S Q (fun i j=>U i j*W i j)≤_ from ht).trans hPrice) (by positivity)).trans_eq (by ring)
  · rw [hsymmetric (fun i _=>R i),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (fdiff_edge_weight_cs S Q U R Λ hΛ hdegree).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt ((hmono _ fun i j=>sq_nonneg _).trans (fdiff_price_square I E hE ht hN hI he back Z S Λ hΛ hp))
  · rw [hsymmetric (fun i _=>M i)]
    rw [mul_assoc 2 Ω,mul_assoc 2 (Ω*Λ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact fdiff_edge_miss S Vset Q U M Λ Ω hΛ hΩ hM hdegree
      (fun i hi j hj=>hp'.omega i hi j (mem_of_mem_erase (mem_filter.mp hj).1) (ne_of_mem_erase (mem_filter.mp hj).1).symm (hnear i j (mem_filter.mp hj).2))
      (fun i hi j hj=>hV i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
end ChaosF.Proofs
