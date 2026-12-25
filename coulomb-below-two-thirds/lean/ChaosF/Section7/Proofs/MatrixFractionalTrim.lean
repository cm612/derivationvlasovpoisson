module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Fractional incidence trimming. If every adaptively weighted subfamily
of incidence at most J has total mass at most M, one can remove at most
d M/J vertices and retain total *unweighted* mass at most M. This is
valid even for dense tuple families. At a maximal fractional selection
the only incompletely selected positive tuples meet saturated vertices. -/
theorem matrix_fractional_trim {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq ι] [DecidableEq V] (support : ι→Finset V) (d : ℕ)
    (hcard : ∀ a,(support a).card≤d) (T : ι→ℝ) (hT : ∀ a,0≤T a)
    (J M : ℝ) (hJ : 0<J) (_hM : 0≤M)
    (hG : ∀ w : ι→ℝ,(∀ a,0≤w a ∧ w a≤1)→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈support a),w a*T a≤J)→
      (∑ a,w a*T a)≤M) :
    ∃ O : Finset V,(O.card:ℝ)≤d*M/J ∧
      ∑ a∈Finset.univ.filter (fun a=>Disjoint O (support a)),T a≤M := by
  let row := fun (w : ι→ℝ) (i : V)=>∑ a∈Finset.univ.filter (fun a=>i∈support a),w a*T a
  let mass := fun w : ι→ℝ=>∑ a,w a*T a
  let K := {w : ι→ℝ | ∀ i,row w i≤J}
  let X := Icc (0:ι→ℝ) 1 ∩ K
  have hrowc (i : V) : Continuous (fun w=>row w i) :=
    continuous_finsetSum _ fun a _=>(continuous_apply a).mul continuous_const
  have hmassc : Continuous mass := continuous_finsetSum _ fun a _=>(continuous_apply a).mul continuous_const
  have hK : IsClosed K := by
    have he : K=⋂ i : V,{w : ι→ℝ | row w i≤J} := by ext w; simp [K]
    rw [he]
    exact isClosed_iInter fun i=>isClosed_le (hrowc i) continuous_const
  have hX : IsCompact X := isCompact_Icc.inter_right hK
  have hz : (0:ι→ℝ)∈X := by
    refine ⟨⟨le_rfl,zero_le_one⟩,?_⟩
    intro i
    simpa [row] using hJ.le
  obtain ⟨w,hw,hmax⟩ := hX.exists_isMaxOn ⟨0,hz⟩ hmassc.continuousOn
  have hw' (a : ι) : 0≤w a ∧ w a≤1 := ⟨hw.1.1 a,hw.1.2 a⟩
  have hrow (i : V) : row w i≤J := hw.2 i
  have hmass : mass w≤M := hG w hw' hrow
  let O := Finset.univ.filter (fun i=>row w i=J)
  have hfull (a : ι) (ha : Disjoint O (support a)) : w a*T a=T a := by
    by_cases hzero : T a=0
    · simp [hzero]
    have hTa : 0<T a := lt_of_le_of_ne (hT a) (Ne.symm hzero)
    by_contra! hne
    have hwa : w a<1 := lt_of_le_of_ne (hw' a).2 (fun he=>hne (by rw [he,one_mul]))
    have hi (i : V) (hi : i∈support a) : row w i<J := by
      refine lt_of_le_of_ne (hrow i) ?_
      intro he
      exact (Finset.disjoint_left.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩) hi
    let E := insert (1-w a) ((support a).image fun i=>(J-row w i)/T a)
    have hEn : E.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
    let δ := E.min' hEn
    have hδ : 0<δ := by
      have hm : δ∈E := Finset.min'_mem _ _
      rcases Finset.mem_insert.mp hm with h|h
      · rw [h]; linarith
      · obtain ⟨i,hi',he⟩ := Finset.mem_image.mp h
        rw [←he]
        exact div_pos (sub_pos.mpr (hi i hi')) hTa
    have hδa : δ≤1-w a := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hδi (i : V) (hi' : i∈support a) : δ*T a≤J-row w i :=
      (le_div_iff₀ hTa).mp (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi')))
    let w' := fun b=>w b+(if b=a then δ else 0)
    have hw'B (b : ι) : 0≤w' b ∧ w' b≤1 := by
      unfold w'
      split_ifs with hb
      · subst b; exact ⟨add_nonneg (hw' a).1 hδ.le,by linarith⟩
      · simpa using hw' b
    have hroweq (i : V) : row w' i=row w i+(if i∈support a then δ*T a else 0) := by
      unfold row w'
      simp_rw [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    have hw'K (i : V) : row w' i≤J := by
      rw [hroweq]
      split_ifs with h
      · linarith [hδi i h]
      · simpa using hrow i
    have hmem : w'∈X := ⟨⟨fun b=>(hw'B b).1,fun b=>(hw'B b).2⟩,hw'K⟩
    have hmass' : mass w'=mass w+δ*T a := by
      unfold mass w'
      simp_rw [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
      simp
    have hle := hmax hmem
    change mass w'≤mass w at hle
    rw [hmass'] at hle
    linarith [mul_pos hδ hTa]
  have hrow₀ (i : V) : 0≤row w i :=
    Finset.sum_nonneg fun a _=>mul_nonneg (hw' a).1 (hT a)
  have htot : ∑ i,row w i=∑ a,((support a).card:ℝ)*(w a*T a) := by
    unfold row
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  have hO : (O.card:ℝ)*J≤d*M := by
    calc
      _ = ∑ i∈O,row w i := by
        rw [show (∑ i∈O,row w i)=∑ i∈O,J from Finset.sum_congr rfl fun i hi=>(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i,row w i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hrow₀ i)
      _ ≤ (d:ℝ)*mass w := by
        rw [htot]
        unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_right (by exact_mod_cast hcard a) (mul_nonneg (hw' a).1 (hT a))
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
  refine ⟨O,(le_div_iff₀ hJ).mpr hO,?_⟩
  have hs : ∑ a∈Finset.univ.filter (fun a=>Disjoint O (support a)),T a=
      ∑ a∈Finset.univ.filter (fun a=>Disjoint O (support a)),w a*T a :=
    Finset.sum_congr rfl fun a ha=>(hfull a (Finset.mem_filter.mp ha).2).symm
  exact hs.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _=>mul_nonneg (hw' a).1 (hT a))).trans hmass)

/-- For the adaptive test with additive incidence penalty, the saturation
threshold A/k yields a trimming of O(k) vertices and a total cost O(A).
Here A can be any positive upper bound for the leading weighted mean. -/
theorem matrix_fractional_confidence_trim {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq ι] [DecidableEq V] (support : ι→Finset V) (d : ℕ)
    (hcard : ∀ a,(support a).card≤d) (T : ι→ℝ) (hT : ∀ a,0≤T a)
    (A k : ℝ) (hA : 0<A) (hk : 0<k)
    (hG : ∀ w : ι→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈support a),w a*T a≤J)→
      (∑ a,w a*T a)≤2*Real.exp 1*A+2*k*d*J) :
    ∃ O : Finset V,(O.card:ℝ)≤d*(2*Real.exp 1+2*d)*k ∧
      ∑ a∈Finset.univ.filter (fun a=>Disjoint O (support a)),T a≤(2*Real.exp 1+2*d)*A := by
  let J := A/k
  let M := (2*Real.exp 1+2*d)*A
  have hJ : 0<J := div_pos hA hk
  have hM : 0≤M := by unfold M; positivity
  obtain ⟨O,hO,hS⟩ := matrix_fractional_trim support d hcard T hT J M hJ hM
    (fun w hw hj=>(hG w hw J hJ.le hj).trans_eq (by unfold J M; field_simp))
  refine ⟨O,hO.trans_eq ?_,hS⟩
  unfold J M
  field_simp

/-- A bounded-degree symmetric graph enlarges a removed source set
to every neighbour that must be removed from the tested receiver list,
without changing the frozen source list itself. -/
theorem matrix_expand_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (S₀ O : Finset V) (Adj : V→V→Prop) (hsym : ∀ i j,Adj i j→Adj j i)
    (D : ℕ) (hdeg : ∀ i∈S₀,(S₀.filter (Adj i)).card≤D) :
    ∃ O' : Finset V,O⊆O' ∧ O'.card≤(1+D)*O.card ∧
      ∀ r ∈ S₀, ∀ l ∈ S₀, Adj r l → l ∈ O → r ∈ O' := by
  let B := (O∩S₀).biUnion fun i=>S₀.filter (Adj i)
  let O' := O∪B
  have hB : B.card≤O.card*D := by
    calc
      _≤∑ i∈O∩S₀,(S₀.filter (Adj i)).card := Finset.card_biUnion_le
      _≤∑ _i∈O∩S₀,D := Finset.sum_le_sum fun i hi=>hdeg i (Finset.mem_inter.mp hi).2
      _≤_ := by rw [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right D (Finset.card_le_card Finset.inter_subset_left)
  refine ⟨O',Finset.subset_union_left,?_,?_⟩
  · exact (Finset.card_union_le O B).trans (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm D O.card]; omega)
  · intro r hr l hl hrl hlO
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_inter.mpr ⟨hlO,hl⟩,
      Finset.mem_filter.mpr ⟨hr,hsym _ _ hrl⟩⟩)

end ChaosF.Proofs
