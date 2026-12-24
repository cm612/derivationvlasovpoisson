module
public import RepulsiveChaos.Restart.Rest.Coefficient.Degree
public import RepulsiveChaos.Step.Rest.PriceTupleSelection

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical StepRest
open scoped ENNReal

def encounterSupport {N : ℕ} (e : Fin N × Fin N) : Finset (Fin N) := {e.1,e.2}

theorem encounterSupport_card {N : ℕ} (e : Fin N × Fin N) : (encounterSupport e).card≤2 := by
  unfold encounterSupport
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- The edge list is on the base graph outside R. Its incidence bound holds
even at a source which will not be retained as a centre. -/
noncomputable def encounterEdges {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ)
    (Z : Config N) (R : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun e => e.1∉R ∧ e.2∈localSet d φ a b Z e.1\R)

theorem encounterEdges_incidence {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ)
    (Z : Config N) (R : Finset (Fin N)) (M : ℝ) (hM : 0≤M)
    (hdeg : ∀ i∉R, (((localSet d φ a b Z i)\R).card:ℝ)≤M) :
    ∀ i : Fin N, (((encounterEdges φ a b d Z R).filter (fun e => i∈encounterSupport e)).card:ℝ)≤2*M := by
  intro i
  let A := encounterEdges φ a b d Z R
  by_cases hi : i∈R
  · have he : A.filter (fun e=>i∈encounterSupport e)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hmem : i=e.1 ∨ i=e.2 := by simpa [encounterSupport] using (Finset.mem_filter.mp he).2
      rcases hmem with heq|heq
      · exact h.1 (heq ▸ hi)
      · exact (Finset.mem_sdiff.mp h.2).2 (heq ▸ hi)
    change ((A.filter _).card:ℝ)≤_
    rw [he];simp;linarith
  · let L := (localSet d φ a b Z i)\R
    have hs : A.filter (fun e=>i∈encounterSupport e) ⊆ L.image (fun j=>(i,j)) ∪ L.image (fun j=>(j,i)) := by
      rintro ⟨j,k⟩ he
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hm : i=j ∨ i=k := by simpa [encounterSupport] using (Finset.mem_filter.mp he).2
      rcases hm with rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,h.2,rfl⟩)
      · have hj : j∈L := by
          refine Finset.mem_sdiff.mpr ⟨?_,h.1⟩
          have hloc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h.2).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hloc.1.symm,(contactPair_symm φ a b d (Z j) _).1 hloc.2⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    have hc : (A.filter (fun e=>i∈encounterSupport e)).card≤2*L.card := by
      have h₁ := Finset.card_le_card hs
      have h₂ := Finset.card_union_le (L.image (fun j=>(i,j))) (L.image (fun j=>(j,i)))
      have h₃ : (L.image (fun j=>(i,j))).card≤L.card := Finset.card_image_le
      have h₄ : (L.image (fun j=>(j,i))).card≤L.card := Finset.card_image_le
      omega
    have hc' : ((A.filter (fun e=>i∈encounterSupport e)).card:ℝ)≤2*(L.card:ℝ) := by exact_mod_cast hc
    exact hc'.trans (mul_le_mul_of_nonneg_left (hdeg i hi) (by norm_num))

set_option maxHeartbeats 500000 in
/-- Apply the disjoint tuple test first to high-price flags on the contact
graph, delete their endpoints, then apply the test to the low prices.
Delete only centres: every local source of each surviving centre is
still included in the sum. -/
theorem encounter_price_selection {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ)
    (Z : Config N) (R S : Finset (Fin N)) (M : ℝ) (hM : 0≤M)
    (hclean : ∀ i∈S,i∉R ∧ ∀ j∈localSet d φ a b Z i,j∉R)
    (hdeg : ∀ i∉R,(((localSet d φ a b Z i)\R).card:ℝ)≤M)
    (v : Fin N × Fin N → ℝ) (hv : ∀ e,0≤v e) (θ : ℝ) (hθ : 0≤θ)
    (mV mB : ℝ) (n : ℕ)
    (hV : TupleBudget encounterSupport v mV n 2)
    (hB : TupleBudget encounterSupport (fun e=>if θ<v e then 1 else 0) mB n 2) :
    ∃ S' : Finset (Fin N), S'⊆S ∧
      ((N-S'.card:ℕ):ℝ)≤((N-S.card:ℕ):ℝ)+2*(2*Real.exp 1*mB+8*(n:ℝ)*M) ∧
      (∑ i∈S',∑ j∈localSet d φ a b Z i,v (i,j))≤2*Real.exp 1*mV+8*(n:ℝ)*M*θ := by
  let A := encounterEdges φ a b d Z R
  let Bad := A.filter (fun e=>θ<v e)
  let removed := Bad.biUnion encounterSupport
  let S' := S\removed
  have hcount := encounterEdges_incidence φ a b d Z R M hM hdeg
  have hBrow (i : Fin N) :
      (∑ e∈Bad.filter (fun e=>i∈encounterSupport e),if θ<v e then (1:ℝ) else 0)≤2*M := by
    have he : (∑ e∈Bad.filter (fun e=>i∈encounterSupport e),if θ<v e then (1:ℝ) else 0)=
        ((Bad.filter (fun e=>i∈encounterSupport e)).card:ℝ) := by
      calc
        _ = ∑ e∈Bad.filter (fun e=>i∈encounterSupport e),(1:ℝ) := by
          apply Finset.sum_congr rfl
          intro e he;rw [if_pos (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2]
        _ = _ := by simp
    rw [he]
    exact (show ((Bad.filter (fun e=>i∈encounterSupport e)).card:ℝ)≤((A.filter (fun e=>i∈encounterSupport e)).card:ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hcount i)
  have hBad := tuple_budget_subset encounterSupport (fun e=>if θ<v e then (1:ℝ) else 0) mB n 2 hB Bad (2*M) (by positivity) hBrow
  have hbe : (∑ e∈Bad,if θ<v e then (1:ℝ) else 0)=(Bad.card:ℝ) := by
    calc
      _ = ∑ e∈Bad,(1:ℝ) := by apply Finset.sum_congr rfl;intro e he;rw [if_pos (Finset.mem_filter.mp he).2]
      _ = _ := by simp
  rw [hbe] at hBad
  norm_num at hBad
  have hO : (removed.card:ℝ)≤2*(Bad.card:ℝ) := by
    have h : removed.card≤∑ e∈Bad,(encounterSupport e).card := Finset.card_biUnion_le
    have h' : (∑ e∈Bad,(encounterSupport e).card)≤∑ _e∈Bad,2 := Finset.sum_le_sum fun e _=>encounterSupport_card e
    have h'' : (∑ _e∈Bad, (2:ℕ))=2*Bad.card := by simp [Nat.mul_comm]
    rw [h''] at h'
    exact_mod_cast h.trans h' 
  have hSsub : S'⊆S := Finset.sdiff_subset
  have hS' : ((N-S'.card:ℕ):ℝ)≤((N-S.card:ℕ):ℝ)+(removed.card:ℝ) := by
    have hdiff := Finset.card_sdiff_add_card_inter S removed
    have hsc : S.card≤N := by simpa using S.card_le_univ
    have hinc := Finset.card_le_card (Finset.inter_subset_right : S∩removed⊆removed)
    exact_mod_cast (show N-S'.card≤(N-S.card)+removed.card by change S'.card+(S∩removed).card=S.card at hdiff;omega)
  refine ⟨S',hSsub,?_,?_⟩
  · nlinarith only [hS',hO,hBad]
  let A' := A.filter (fun e=>e.1∈S')
  have hlow (e : Fin N × Fin N) (he : e∈A') : v e≤θ := by
    by_contra! hh
    have hb : e∈Bad := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hh⟩
    have ho : e.1∈removed := Finset.mem_biUnion.mpr ⟨e,hb,by simp [encounterSupport]⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2).2 ho
  have hVrow (i : Fin N) : (∑ e∈A'.filter (fun e=>i∈encounterSupport e),v e)≤2*M*θ := by
    refine (Finset.sum_le_sum fun e he=>hlow e (Finset.mem_filter.mp he).1).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hc : ((A'.filter (fun e=>i∈encounterSupport e)).card:ℝ)≤((A.filter (fun e=>i∈encounterSupport e)).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    exact mul_le_mul_of_nonneg_right (hc.trans (hcount i)) hθ
  have hval := tuple_budget_subset encounterSupport v mV n 2 hV A' (2*M*θ) (by positivity) hVrow
  have heq : A'=S'.biUnion (fun i=> (localSet d φ a b Z i).image (fun j=>(i,j))) := by
    ext e
    rcases e with ⟨i,j⟩
    simp only [A',A,encounterEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hiR,hj,hjR⟩,hi⟩
      exact ⟨i,hi,j,hj,rfl,rfl⟩
    · rintro ⟨k,hk,l,hl,hki,hlj⟩
      subst k;subst l
      exact ⟨⟨(hclean i (hSsub hk)).1,hl,(hclean i (hSsub hk)).2 j hl⟩,hk⟩
  have hsum : (∑ e∈A',v e)=∑ i∈S',∑ j∈localSet d φ a b Z i,v (i,j) := by
    rw [heq,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_image]
      exact fun j _ k _ h=> (Prod.mk.inj h).2
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro e he he'
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨l,hl,h⟩ := Finset.mem_image.mp he'
      exact hij (Prod.mk.inj h).1.symm
  rw [← hsum]
  norm_num at hval
  nlinarith only [hval]

end RepulsiveChaos.RestartRest
