module
public import RepulsiveChaos.Blocks.Comparison.GroupWindow
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.PairBins
public import RepulsiveChaos.Blocks.Comparison.SmallComponents
public import RepulsiveChaos.Blocks.Bumps.SumActive
public import RepulsiveChaos.Step.Rest.SmallComponentImpulse

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Filter Classical
variable {N : ℕ}

set_option maxHeartbeats 1200000 in
/-- LW2-13 in the endpoint-null form needed for a group entering at c. -/
theorem group_exterior_open (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1)
    (hd : stepSide tuning N ≤ groupRadius N)
    (hfar : ∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow)
    (i : Fin N) (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ b.len) (hJ : ∀ u ∈ Ico a c, Disjoint (launchGroup δ (blockInitial b) i) (blockActive b es u)) :
    physicalExterior δ σ (blockPath b) (fun _ => launchGroup δ (blockInitial b) i) a c ≤
      ∑ i' ∈ launchGroup δ (blockInitial b) i, regularCrossImpulse b es a c i' +
      (∫ u in Icc a c, ∑ i' ∈ launchGroup δ (blockInitial b) i, ∑ l ∈ blockActive b es u,
        if pairDist (blockPath b u) i' l ≤ groupRadius N then physicalPairForce δ σ (blockPath b u) i' l else 0) +
      (launchGroup δ (blockInitial b) i).card*Cfarrow*(c-a) := by
  obtain ⟨hbδ,hbσ,_,_,_,_,_⟩ := h.fields
  subst δ
  subst σ
  let J := launchGroup b.δ (blockInitial b) i
  let F := fun u k j=>physicalPairForce b.δ b.σ (blockPath b u) k j
  let Cross := fun u k=>if k∈blockActive b es u then 0 else
    ∑ j∈Finset.univ.filter (fun j=>j∉blockActive b es u ∧ ¬sameLaunchGroup b.δ (blockInitial b) k j ∧ pairDist (blockPath b u) k j≤groupRadius N),F u k j
  let Near := fun u k=>∑ j∈blockActive b es u,if pairDist (blockPath b u) k j≤groupRadius N then F u k j else 0
  let Ext := fun u k=>∑ j∈Finset.univ.filter (fun j=>j∉J),F u k j
  have hN1 : 1≤N := by have := h.n2;omega
  have hF0 (u : ℝ) (k j : Fin N) : 0≤F u k j := physicalPairForce_nonneg _ _ _ _ _
  have hNearEq (u : ℝ) (k : Fin N) : Near u k=
      ∑ j∈Finset.univ.filter (fun j=>j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N),F u k j := by
    unfold Near
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [and_assoc]
  have hRow (u : ℝ) (hu : u∈Ico a c) (k : Fin N) (hk : k∈J) :
      Ext u k≤Cross u k+Near u k+Cfarrow := by
    have hku : k∉blockActive b es u := fun hu'=>Finset.disjoint_left.mp (hJ u hu) hk hu'
    have hT : u∈Icc 0 b.len := ⟨ha.trans hu.1,hu.2.le.trans hc⟩
    have hFar := hfar u hT k
    have hsplit := split_outside b.δ b.σ (blockPath b u) J k hk (stepSide tuning N) (groupRadius N) hd
    have hNear : (∑ j∈Finset.univ.filter (fun j=>j∉J ∧ pairDist (blockPath b u) k j≤groupRadius N),F u k j)≤
        Near u k+Cross u k := by
      rw [hNearEq]
      unfold Cross
      rw [if_neg hku]
      apply sum_le_sum_union_of_subset (F u k) (hF0 u k)
      intro j hj
      have h' := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_union]
      by_cases hb : j∈blockActive b es u
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,h'.2⟩)
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,?_,h'.2⟩)
        intro hkj
        have hik := (Finset.mem_filter.mp hk).2
        exact h'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameLaunchGroup_equivalence b.δ (blockInitial b)).trans hik hkj⟩)
    change (∑ j∈Finset.univ.filter (fun j=>j∉J),F u k j)≤_
    change (∑ j∈Finset.univ.filter (fun j=>j∉J),F u k j) ≤ _ at hsplit
    linarith only [hsplit,hFar,hNear]
  have hPt (u : ℝ) (hu : u∈Ico a c) : (∑ k∈J,Ext u k)≤(∑ k∈J,Cross u k)+(∑ k∈J,Near u k)+(J.card:ℝ)*Cfarrow := by
    refine (Finset.sum_le_sum fun k hk=>hRow u hu k hk).trans_eq ?_
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hε : 0<coreRadius b.δ N := coreRadius_pos hN1 b.δ
  let K := charge N*(coreRadius b.δ N)^(-2:ℝ)
  have hK : 0≤K := by unfold K charge;positivity
  have hFm (k j : Fin N) : Measurable (fun u=>F u k j) := physicalPairForce_measurable b hN1 hσ hσ' k j
  have hFcap (u : ℝ) (k j : Fin N) : F u k j≤K := (physicalPairForce_le b.δ b.σ hε hσ hσ' (blockPath b u) k j).2
  have hFI (k j : Fin N) : IntegrableOn (fun u=>F u k j) (Icc a c) :=
    (integrableOn_of_meas_bdd (hFm k j) (fun u=>hF0 u k j) (fun u=>hFcap u k j) c).mono_set (Icc_subset_Icc ha le_rfl)
  have hExtI (k : Fin N) : IntegrableOn (fun u=>Ext u k) (Icc a c) :=
    integrable_finsetSum _ fun j _=>hFI k j
  have hCrossI (k : Fin N) : IntegrableOn (fun u=>Cross u k) (Icc a c) := by
    have he : (fun u=>Cross u k)=(fun u=>∑ j : Fin N,if k∉blockActive b es u ∧ j∉blockActive b es u ∧
        ¬sameLaunchGroup b.δ (blockInitial b) k j ∧ pairDist (blockPath b u) k j≤groupRadius N then F u k j else 0) := by
      funext u
      unfold Cross
      by_cases hu : k∈blockActive b es u <;> simp [hu,Finset.sum_filter]
    rw [he]
    exact integrable_finsetSum _ fun j _=>cross_ind_integrable b es hN1 hσ hσ' k j a c ha
  have hNearI (k : Fin N) : IntegrableOn (fun u=>Near u k) (Icc a c) := by
    have he : (fun u=>Near u k)=(fun u=>∑ j : Fin N,if j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N then F u k j else 0) := by
      funext u
      rw [hNearEq,Finset.sum_filter]
    rw [he]
    apply integrable_finsetSum
    intro j _
    have hset : MeasurableSet {u : ℝ | j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N} :=
      (measurableSet_mem_blockActive b es j).inter (measurableSet_le (measurable_pairDist b hN1 hσ hσ' k j) measurable_const)
    have hm : Measurable (fun u=>if j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N then F u k j else 0) :=
      Measurable.ite hset (hFm k j) measurable_const
    refine (integrableOn_of_meas_bdd hm (M:=K) ?_ ?_ c).mono_set (Icc_subset_Icc ha le_rfl)
    · intro u;split_ifs <;> first | exact hF0 u k j | exact le_rfl
    · intro u;split_ifs <;> first | exact hFcap u k j | exact hK
  have hEI : IntegrableOn (fun u=>∑ k∈J,Ext u k) (Icc a c) := integrable_finsetSum _ fun k _=>hExtI k
  have hCI : IntegrableOn (fun u=>∑ k∈J,Cross u k) (Icc a c) := integrable_finsetSum _ fun k _=>hCrossI k
  have hNI : IntegrableOn (fun u=>∑ k∈J,Near u k) (Icc a c) := integrable_finsetSum _ fun k _=>hNearI k
  have hKint : IntegrableOn (fun _ : ℝ=>(J.card:ℝ)*Cfarrow) (Icc a c) := integrableOn_const
  have hAE : ∀ᵐ u ∂volume.restrict (Icc a c),u∈Ico a c := by
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  have hPtAE : ∀ᵐ u ∂volume.restrict (Icc a c),(∑ k∈J,Ext u k)≤(∑ k∈J,Cross u k)+(∑ k∈J,Near u k)+(J.card:ℝ)*Cfarrow :=
    hAE.mono hPt
  have hh := integral_mono_ae hEI ((hCI.add hNI).add hKint) hPtAE
  change (∫ u in Icc a c,∑ k∈J,Ext u k)≤(∫ u in Icc a c,(∑ k∈J,Cross u k)+(∑ k∈J,Near u k)+(J.card:ℝ)*Cfarrow) at hh
  have hCNI : IntegrableOn (fun u=>(∑ k∈J,Cross u k)+(∑ k∈J,Near u k)) (Icc a c) := hCI.add hNI
  rw [integral_add hCNI hKint,integral_add hCI hNI,integral_finsetSum J (fun k _=>hCrossI k),setIntegral_const,
    Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hac),smul_eq_mul] at hh
  change physicalExterior b.δ b.σ (blockPath b) (fun _=>J) a c≤
      (∑ k∈J,regularCrossImpulse b es a c k)+(∫ u in Icc a c,∑ k∈J,Near u k)+(J.card:ℝ)*Cfarrow*(c-a)
  exact hh.trans_eq (by unfold regularCrossImpulse Cross F;ring)

theorem group_exterior (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1)
    (hd : stepSide tuning N ≤ groupRadius N)
    (hfar : ∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow)
    (i : Fin N) (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ b.len) (hJ : ∀ u ∈ Icc a c, Disjoint (launchGroup δ (blockInitial b) i) (blockActive b es u)) :
    physicalExterior δ σ (blockPath b) (fun _ => launchGroup δ (blockInitial b) i) a c ≤
      ∑ i' ∈ launchGroup δ (blockInitial b) i, regularCrossImpulse b es a c i' +
      (∫ u in Icc a c, ∑ i' ∈ launchGroup δ (blockInitial b) i, ∑ l ∈ blockActive b es u,
        if pairDist (blockPath b u) i' l ≤ groupRadius N then physicalPairForce δ σ (blockPath b u) i' l else 0) +
      (launchGroup δ (blockInitial b) i).card*Cfarrow*(c-a) := by
  exact group_exterior_open δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow m₀ tuning f β b es h hσ hσ' hd hfar i a c ha hac hc
    (fun u hu=>hJ u ⟨hu.1,hu.2.le⟩)


/-- Symmetry of the raw absolute pair work. -/
theorem lw_pairAbs_symm (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) :
    pairAbs b u i j=pairAbs b u j i := by
  unfold pairAbs
  rw [← neg_sub (blockPath b u i).1 (blockPath b u j).1,coreForce_odd,smul_neg,
    ← neg_sub (score b.f (b.t₀+u) (blockPath b u i)) (score b.f (b.t₀+u) (blockPath b u j)),
    inner_neg_left,inner_neg_right,neg_neg]

theorem lw_group_incident (b : PhysicalBlock N) (u : ℝ) (J : Finset (Fin N))
    (i : Fin N) (hi : i∈J) :
    (∑ j∈J.erase i,pairAbs b u i j)≤2*(∑ j∈J,∑ k∈J.filter (fun k=>k<j),pairAbs b u k j) := by
  let F := pairAbs b u
  let W := fun j=>∑ k∈J.filter (fun k=>j<k),F j k
  have hF (j k : Fin N) : 0≤F j k := abs_nonneg _
  have hW (j : Fin N) : 0≤W j := Finset.sum_nonneg fun k _=>hF j k
  have hlow : (∑ j∈J,if j < i then F i j else 0)≤∑ j∈J,W j := by
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with hj'
    · rw [show F i j=F j i from lw_pairAbs_symm b u i j]
      exact Finset.single_le_sum (fun k _=>hF j k) (Finset.mem_filter.mpr ⟨hi,hj'⟩)
    · exact hW j
  have hupp : (∑ j∈J,if i < j then F i j else 0)≤∑ j∈J,W j := by
    rw [← Finset.sum_filter]
    exact Finset.single_le_sum (fun j _=>hW j) hi
  have he : (∑ j∈J.erase i,F i j)=(∑ j∈J,if j < i then F i j else 0)+∑ j∈J,if i < j then F i j else 0 := by
    rw [← Finset.sum_add_distrib,show J.erase i=J.filter (fun j=>j≠i) by ext j;simp [and_comm],Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rcases lt_trichotomy j i with h|rfl|h
    · simp [h,h.ne,not_lt_of_gt h]
    · simp
    · simp [h,h.ne',not_lt_of_gt h]
  rw [lw_pair_order J F]
  change (∑ j∈J.erase i,F i j)≤2*(∑ j∈J,W j)
  rw [he]
  linarith

/-- The mixed row of an outside launch group. -/
noncomputable def lwGroupNear (b : PhysicalBlock N) (es : List (GroupEntry N)) (i : Fin N) (u : ℝ) : ℝ :=
    ∑ k∈launchGroup b.δ (blockInitial b) i,∑ j∈blockActive b es u,
      if pairDist (blockPath b u) k j≤groupRadius N then physicalPairForce b.δ b.σ (blockPath b u) k j else 0

theorem lwGroupNear_nonneg (b : PhysicalBlock N) (es : List (GroupEntry N)) (i : Fin N) (u : ℝ) :
    0≤lwGroupNear b es i u := by
  unfold lwGroupNear
  exact Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun j _=>by split_ifs <;> first | exact physicalPairForce_nonneg _ _ _ _ _ | exact le_rfl

/-- The mixed rows, summed over inactive labels in any set: a mixed pair
can be counted at most the cardinality of its outside launch group. -/
theorem lw_group_mixed_mult (b : PhysicalBlock N) (es : List (GroupEntry N)) (hv : EntryTraceValid b es)
    (m₀ : ℕ) (hsize : ∀ i∉initialBlockSet b,(launchGroup b.δ (blockInitial b) i).card≤m₀)
    (A : Finset (Fin N)) (u : ℝ) :
    (∑ i∈A,if i∈blockActive b es u then 0 else lwGroupNear b es i u)≤(m₀:ℝ)*mixedSlice b es u := by
  let B := blockActive b es u
  let J := fun i=>launchGroup b.δ (blockInitial b) i
  let Q := fun k j=>if pairDist (blockPath b u) k j≤groupRadius N then physicalPairForce b.δ b.σ (blockPath b u) k j else 0
  have hQ (k j : Fin N) : 0≤Q k j := by unfold Q;split_ifs <;> first | exact physicalPairForce_nonneg _ _ _ _ _ | exact le_rfl
  have hsym (k j : Fin N) : Q k j=Q j k := by
    have hd : pairDist (blockPath b u) k j=pairDist (blockPath b u) j k := by unfold pairDist;exact norm_sub_rev _ _
    unfold Q
    rw [hd,StepRest.pairForce_symm]
  have hinact (i k : Fin N) (hi : i∉B) (hk : k∈J i) : k∉B := by
    intro hkB
    exact hi (blockActive_closed b es hv u hkB ((sameLaunchGroup_equivalence b.δ (blockInitial b)).symm (Finset.mem_filter.mp hk).2))
  have he : (∑ i∈A,if i∈B then 0 else lwGroupNear b es i u)=
      ∑ i∈A\B,∑ k∈J i,∑ j∈B,Q k j := by
    rw [show A\B=A.filter (fun i=>i∉B) by ext i;simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈B
    · simp [hi]
    · rw [if_neg hi,if_pos hi]
      rfl
  rw [he]
  calc
    _ = ∑ k : Fin N,∑ i∈A\B,if k∈J i then ∑ j∈B,Q k j else 0 := by
      calc
        _ = ∑ i∈A\B,∑ k : Fin N,if k∈J i then ∑ j∈B,Q k j else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp
        _ = _ := Finset.sum_comm
    _ ≤ ∑ k : Fin N,if k∈B then 0 else (m₀:ℝ)*∑ j∈B,Q k j := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k∈B
      · rw [if_pos hk]
        apply Finset.sum_nonpos
        intro i hi
        rw [if_neg (fun hki=>hinact i k (Finset.mem_sdiff.mp hi).2 hki hk)]
      · rw [if_neg hk,← Finset.sum_filter]
        have hsub : (A\B).filter (fun i=>k∈J i)⊆J k := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameLaunchGroup_equivalence b.δ (blockInitial b)).symm (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩
        have hc : ((A\B).filter (fun i=>k∈J i)).card≤m₀ :=
          (Finset.card_le_card hsub).trans (hsize k (fun hki=>hk ((mem_blockActive_iff' b es u k).mpr (Or.inl hki))))
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Finset.sum_nonneg fun j _=>hQ k j)
    _ = _ := by
      have he' : mixedSlice b es u=∑ j∈B,∑ k : Fin N,if k∈B then 0 else Q j k := by
        unfold mixedSlice
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k∈B <;> simp [hk,B,Q]
      rw [he',Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k∈B
      · simp [hk]
      · simp only [hk,if_false]
        congr 1
        exact Finset.sum_congr rfl (fun j _=>hsym k j)


/-- Truncation at the first entry time; the value at that time is immaterial. -/
theorem lw_group_truncate (a c d : ℝ) (had : a≤d) (hdc : d≤c)
    (p : ℝ→Prop) [DecidablePred p] (H : ℝ→ℝ)
    (hp : ∀ u∈Ico a c, ¬p u ↔ u<d) :
    (∫ u in Icc a c,if p u then 0 else H u)=∫ u in Icc a d,H u := by
  rw [← restrict_Ico_eq_restrict_Icc,← restrict_Ico_eq_restrict_Icc]
  have he : (∫ u in Ico a c,if p u then 0 else H u)=∫ u in Ico a c,(Ico a d).indicator H u := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro u hu
    by_cases h : p u
    · have hn : u∉Ico a d := fun hd=>((hp u hu).mpr hd.2) h
      simp [h,hn]
    · have hm : u∈Ico a d := ⟨hu.1,(hp u hu).mp h⟩
      simp [h,hm]
  rw [he,setIntegral_indicator measurableSet_Ico,inter_eq_right.mpr (Ico_subset_Ico_right hdc)]

/-- Measurable bounded mixed kernel with its active target. -/
theorem lw_near_kernel_integrable (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hN : 1≤N) (hσ : 0<b.σ) (hσ' : b.σ<1) (a c : ℝ) (ha : 0≤a) (k j : Fin N) :
    IntegrableOn (fun u=>if j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N
      then physicalPairForce b.δ b.σ (blockPath b u) k j else 0) (Icc a c) := by
  let K := charge N*(coreRadius b.δ N)^(-2:ℝ)
  have hK : 0≤K := by unfold K charge;exact mul_nonneg (by positivity) (Real.rpow_nonneg (coreRadius_pos hN b.δ).le _)
  have hset : MeasurableSet {u : ℝ | j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N} :=
    (measurableSet_mem_blockActive b es j).inter (measurableSet_le (measurable_pairDist b hN hσ hσ' k j) measurable_const)
  have hm : Measurable (fun u=>if j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N then physicalPairForce b.δ b.σ (blockPath b u) k j else 0) :=
    Measurable.ite hset (physicalPairForce_measurable b hN hσ hσ' k j) measurable_const
  refine (integrableOn_of_meas_bdd hm (M:=K) ?_ ?_ c).mono_set (Icc_subset_Icc ha le_rfl)
  · intro u
    split_ifs <;> first | exact physicalPairForce_nonneg _ _ _ _ _ | exact le_rfl
  · intro u
    split_ifs
    · exact (physicalPairForce_le b.δ b.σ (coreRadius_pos hN b.δ) hσ hσ' (blockPath b u) k j).2
    · exact hK

theorem lw_near_integrable (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hN : 1≤N) (hσ : 0<b.σ) (hσ' : b.σ<1) (a c : ℝ) (ha : 0≤a) (i : Fin N) :
    IntegrableOn (lwGroupNear b es i) (Icc a c) := by
  unfold lwGroupNear
  apply integrable_finsetSum
  intro k _
  have he : (fun u=>∑ j∈blockActive b es u,if pairDist (blockPath b u) k j≤groupRadius N then physicalPairForce b.δ b.σ (blockPath b u) k j else 0) =
      (fun u=>∑ j : Fin N,if j∈blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N then physicalPairForce b.δ b.σ (blockPath b u) k j else 0) := by
    funext u
    rw [show blockActive b es u=Finset.univ.filter (fun j=>j∈blockActive b es u) by ext j;simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j∈blockActive b es u <;> simp [hj]
  rw [he]
  exact integrable_finsetSum _ fun j _=>lw_near_kernel_integrable b es hN hσ hσ' a c ha k j

theorem lw_mixed_integrable (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hN : 1≤N) (hσ : 0<b.σ) (hσ' : b.σ<1) (a c : ℝ) (ha : 0≤a) :
    IntegrableOn (mixedSlice b es) (Icc a c) := by
  have he : mixedSlice b es=(fun u=>∑ k : Fin N,∑ j : Fin N,
      if k∈blockActive b es u ∧ j∉blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N
      then physicalPairForce b.δ b.σ (blockPath b u) k j else 0) := by
    funext u
    unfold mixedSlice
    rw [show blockActive b es u=Finset.univ.filter (fun k=>k∈blockActive b es u) by ext k;simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k∈blockActive b es u <;> simp [hk,Finset.sum_filter]
  rw [he]
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro j _
  have he' : (fun u=>if k∈blockActive b es u ∧ j∉blockActive b es u ∧ pairDist (blockPath b u) k j≤groupRadius N then physicalPairForce b.δ b.σ (blockPath b u) k j else 0) =
    {u : ℝ | j∉blockActive b es u}.indicator (fun u=>if k∈blockActive b es u ∧ pairDist (blockPath b u) j k≤groupRadius N then physicalPairForce b.δ b.σ (blockPath b u) j k else 0) := by
    funext u
    simp only [Set.indicator_apply,Set.mem_setOf_eq]
    have hd : pairDist (blockPath b u) k j=pairDist (blockPath b u) j k := by unfold pairDist;exact norm_sub_rev _ _
    rw [hd,StepRest.pairForce_symm]
    by_cases hj : j∈blockActive b es u <;> simp [hj]
  rw [he']
  exact (lw_near_kernel_integrable b es hN hσ hσ' a c ha j k).indicator (measurableSet_mem_blockActive b es j).compl


set_option maxHeartbeats 1800000 in
/-- LW2-14. The window of each initially outside label is truncated at
the entry of its launch group, and the total mixed charge is counted
at most m₀ times. -/
theorem group_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow Cimp : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) →
      (∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
        regularCrossImpulse b es a v i ≤ Cimp*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+(v-a)/groupRadius N)) →
      ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), groupSlice b es ab u ≤
        Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N) +
        Cg*∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), mixedSlice b es u := by
  have hσ1 : σ<1 := by linarith
  obtain ⟨Cv,hCv,N₁,hV⟩ := group_window δ σ T pad Cdata cdata hδ hδ' hσ hσ1 m₀
  let m : ℝ := m₀
  let A := m^2+m^3+m^2*|Cimp|+m^2*|Cfarrow|+1
  let C := 2*Cv*A
  let M := 2*Cv*m
  let Cg := C+M*m+1
  have hm : 0≤m := Nat.cast_nonneg _
  have hA : 0<A := by unfold A;positivity
  have hC : 0<C := by unfold C;positivity
  have hM : 0≤M := by unfold M;positivity
  refine ⟨Cg,by unfold Cg;positivity,N₁,?_⟩
  intro N hN f β b es h hfar hcr ab hab
  have hN1 : 1≤N := by have := h.n2;omega
  let a := ab.1-b.t₀
  let c := ab.2-b.t₀
  let L := logScale N
  let s := scatterS δ N
  let D := spacingD N
  let g := groupRadius N
  let W := bumpW δ N
  let X := s^2+s*D+s^3/W
  have hL : 1≤L := outer_logScale_one_le h.n2
  have hLK : 1≤L^K := one_le_pow₀ hL
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs1 : s≤1 := by
    have hsq : s^2≤1 := by
      dsimp [s]
      rw [scatterS_sq_eq δ N hN1]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
    nlinarith
  have hD : 0<D := spacingD_pos hN1
  have hg : 0<g := by change 0<L*D;positivity
  have hDg : D≤g := by change D≤L*D; nlinarith
  have hW : 0<W := bumpW_pos δ h.n2
  have hX : 0≤X := by dsimp [X];positivity
  have hd : stepSide tuning N≤g := by unfold stepSide;exact (mul_le_of_le_one_left hD.le ht.2.1).trans hDg
  obtain ⟨ha,hab',hc⟩ := lw_step_window δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h ab hab
  have hac : a≤c := sub_le_sub_right hab' _
  have hℓ : c-a≤D := by
    have hh := shortIntervals_step_le tuning ht N hN1 _ ab (h.steps.2.2.2.2 ab hab)
    have hstep : stepLength tuning N≤D := by
      unfold stepLength stepSide D
      exact (mul_le_of_le_one_left (mul_nonneg ht.1.le hD.le) ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1)
    dsimp [a,c];linarith
  have hf : RepulsiveData T pad Cdata cdata b.f := by rw [h.fields.2.2.1];exact h.data
  have hgood : b.initial∈goodInitial b.δ b.σ := by rw [h.fields.1,h.fields.2.1];exact h.good
  have hσb : 0<b.σ := by rwa [h.fields.2.1]
  have hσb' : b.σ<1 := by rwa [h.fields.2.1]
  let J := fun i=>launchGroup b.δ (blockInitial b) i
  let I := stepL b ab
  let Row := fun i u=>∑ j∈(J i).erase i,pairAbs b u i j
  let R := fun i u=>if i∈blockActive b es u then 0 else Row i u
  let Near := fun i u=>if i∈blockActive b es u then 0 else lwGroupNear b es i u
  have hGroup : ∀ i∉initialBlockSet b,(J i).card≤m₀ := by intro i hi;simpa only [J,h.fields.1] using h.groups i hi
  have hN0 (i : Fin N) (u : ℝ) : 0≤Near i u := by unfold Near;split_ifs <;> first | exact le_rfl | exact lwGroupNear_nonneg _ _ _ _
  have hwin (u : ℝ) (hu : u∈Icc 0 b.len) : b.t₀+u∈paddedWindow T pad :=
    stop_padded hf ⟨by linarith [h.time.1.1,hu.1],by linarith [h.time.2.1,hu.2]⟩
  have hPi (i j : Fin N) (d : ℝ) (had : a≤d) (hdc : d≤c) :
      IntegrableOn (fun u=>pairAbs b u i j) (Icc a d) :=
    (work_K_contOn b hf hgood hN1 hσb hσb' i j a d (Icc_subset_Icc ha (hdc.trans hc)) hwin).integrableOn_Icc
  have hRi (i : Fin N) : IntegrableOn (R i) (Icc a c) := by
    have he : R i={u : ℝ | i∈blockActive b es u}ᶜ.indicator (Row i) := by funext u;by_cases hi : i∈blockActive b es u <;> simp [R,hi]
    rw [he]
    exact (integrable_finsetSum _ fun j _=>hPi i j c hac le_rfl).indicator (measurableSet_mem_blockActive b es i).compl
  have hNi (i : Fin N) : IntegrableOn (Near i) (Icc a c) := by
    have he : Near i={u : ℝ | i∈blockActive b es u}ᶜ.indicator (lwGroupNear b es i) := by funext u;by_cases hi : i∈blockActive b es u <;> simp [Near,hi]
    rw [he]
    exact (lw_near_integrable b es hN1 hσb hσb' a c ha i).indicator (measurableSet_mem_blockActive b es i).compl
  have hMixI := lw_mixed_integrable b es hN1 hσb hσb' a c ha
  have hMix0 : 0≤∫ u in Icc a c,mixedSlice b es u :=
    integral_nonneg fun u=>Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>physicalPairForce_nonneg _ _ _ _ _
  have hPer (i : Fin N) : (∫ u in Icc a c,R i u)≤C*L^K*X+M*(∫ u in Icc a c,Near i u) := by
    by_cases hi : i∈blockActive b es a
    · have he : (∫ u in Icc a c,R i u)=0 := by
        calc
          _ = ∫ _u in Icc a c,(0:ℝ) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro u hu
            exact if_pos (blockActive_mono b es hu.1 hi)
          _ = 0 := by simp
      rw [he]
      exact add_nonneg (by positivity) (mul_nonneg hM (integral_nonneg (hN0 i)))
    · have hI0 : i∉initialBlockSet b := fun h0=>hi ((mem_blockActive_iff' b es a i).mpr (Or.inl h0))
      have hJ1 : 1≤(J i).card := Finset.card_pos.mpr ⟨i,self_mem_launchGroup _ _ _⟩
      have hJm := hGroup i hI0
      have hcard : ((J i).card:ℝ)≤m := by dsimp [m];exact_mod_cast hJm
      have hMem := (mem_blockActive_iff_enterMoment' b es h.trace h.time.2.2.1 i).2
      let d := if i∈blockActive b es b.len then min c (enterMoment b es i) else c
      have had : a≤d := by
        unfold d
        split_ifs with hl
        · have he : a<enterMoment b es i := lt_of_not_ge (fun hle=>hi ((hMem a ⟨ha,hac.trans hc⟩).mpr ⟨hl,hle⟩))
          exact le_min hac he.le
        · exact hac
      have hdc : d≤c := by unfold d;split_ifs <;> first | exact min_le_left _ _ | exact le_rfl
      have hp (u : ℝ) (hu : u∈Ico a c) : ¬i∈blockActive b es u ↔ u<d := by
        rw [hMem u ⟨ha.trans hu.1,hu.2.le.trans hc⟩]
        unfold d
        split_ifs with hl
        · simp [hl,not_le,lt_min_iff,hu.2]
        · simp [hl,hu.2]
      have hJdis (u : ℝ) (hu : u∈Ico a d) : Disjoint (J i) (blockActive b es u) := by
        have hi' := (hp u ⟨hu.1,hu.2.trans_le hdc⟩).mpr hu.2
        exact Finset.disjoint_left.mpr fun k hk hkB=>hi' (blockActive_closed b es h.trace u hkB ((sameLaunchGroup_equivalence _ _).symm (Finset.mem_filter.mp hk).2))
      have hr := lw_group_truncate a c d had hdc (fun u=>i∈blockActive b es u) (Row i) hp
      have hn := lw_group_truncate a c d had hdc (fun u=>i∈blockActive b es u) (lwGroupNear b es i) hp
      change (∫ u in Icc a c,R i u)=_ at hr
      change (∫ u in Icc a c,Near i u)=_ at hn
      have hRint : IntegrableOn (Row i) (Icc a d) := integrable_finsetSum _ fun j _=>hPi i j d had hdc
      let P := fun u=>∑ j∈J i,∑ k∈(J i).filter (fun k=>k<j),pairAbs b u k j
      have hPint : IntegrableOn P (Icc a d) := integrable_finsetSum _ fun j _=>integrable_finsetSum _ fun k _=>hPi k j d had hdc
      have hRp := setIntegral_mono_on hRint (hPint.const_mul 2) measurableSet_Icc (fun u _=>lw_group_incident b u (J i) i (self_mem_launchGroup _ _ _))
      change (∫ u in Icc a d,Row i u)≤∫ u in Icc a d,2*P u at hRp
      rw [integral_const_mul] at hRp
      have hV' := hV N hN b h.fields.1 h.fields.2.1 hf h.good h.time.1 h.time.2.1 (J i) hJ1 hJm a d ha had (hdc.trans hc)
      let E := physicalExterior δ σ (blockPath b) (fun _=>J i) a d
      let Y := ∫ u in Icc a c,Near i u
      have hY0 : 0≤Y := integral_nonneg (hN0 i)
      have hE := group_exterior_open δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow m₀ tuning f β b es h hσ hσ1 hd hfar i a d ha had (hdc.trans hc)
        (by simpa only [J,h.fields.1] using hJdis)
      have hE' : E≤(∑ j∈J i,regularCrossImpulse b es a d j)+Y+((J i).card:ℝ)*Cfarrow*(d-a) := by
        change E≤(∑ j∈J i,regularCrossImpulse b es a d j)+(∫ u in Icc a c,Near i u)+((J i).card:ℝ)*Cfarrow*(d-a)
        rw [hn]
        simpa only [E,J,← h.fields.1,← h.fields.2.1,lwGroupNear] using hE
      have hlen : 0≤d-a := sub_nonneg.mpr had
      have hlenD : d-a≤D := (sub_le_sub_right hdc a).trans hℓ
      have hlen1 : d-a≤1 := hlenD.trans (spacingD_le_one N hN1)
      have hratio : (d-a)/g≤1 := (div_le_one hg).mpr (hlenD.trans hDg)
      have hcr0 : 0≤L^K*s^2*(W⁻¹+(d-a)/g) := by positivity
      have hCross := Finset.sum_le_sum (s:=J i) (fun j _=>(hcr a d ⟨ha,hac.trans hc⟩ ⟨had,hdc.trans hc⟩ j).trans (by
        change Cimp*L^K*s^2*(W⁻¹+(d-a)/g)≤|Cimp| * L^K*s^2*(W⁻¹+(d-a)/g)
        nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self Cimp) hcr0]))
      have hCross' : (∑ j∈J i,regularCrossImpulse b es a d j)≤m*(|Cimp| *L^K*s^2*(W⁻¹+(d-a)/g)) := by
        refine hCross.trans ?_
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right hcard
        positivity
      have hFar : ((J i).card:ℝ)*Cfarrow*(d-a)≤m*|Cfarrow| *(d-a) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self Cfarrow) (by positivity : 0≤((J i).card:ℝ))).trans (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))) hlen
      have hE'' : E≤m*(|Cimp| *L^K*s^2*(W⁻¹+(d-a)/g))+Y+m*|Cfarrow| *(d-a) := by linarith only [hE',hCross',hFar]
      have hPair := (hr.trans_le hRp).trans (mul_le_mul_of_nonneg_left hV' (by norm_num : (0:ℝ)≤2))
      have h1 : s^2*(d-a)≤X := (mul_le_of_le_one_right (sq_nonneg s) hlen1).trans (by dsimp [X];nlinarith only [mul_nonneg hs hD.le,show 0≤s^3/W by positivity])
      have h2 : s*s≤X := by dsimp [X];nlinarith only [mul_nonneg hs hD.le,show 0≤s^3/W by positivity]
      have h3 : s*(d-a)≤X := (mul_le_mul_of_nonneg_left hlenD hs).trans (by dsimp [X];nlinarith only [sq_nonneg s,show 0≤s^3/W by positivity])
      have h4 : s*s^2*(W⁻¹+(d-a)/g)≤X := by
        have hh : s^3≤s^2 := by nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs1)]
        have ht := mul_le_mul_of_nonneg_left hratio (show 0≤s^3 by positivity)
        dsimp [X]
        simp only [div_eq_mul_inv] at ht ⊢
        nlinarith only [hh,ht,mul_nonneg hs hD.le]
      have hXL : X≤L^K*X := le_mul_of_one_le_left hX hLK
      have h1' := mul_le_mul_of_nonneg_left (h1.trans hXL) (sq_nonneg m)
      have h2' := mul_le_mul_of_nonneg_left (h2.trans hXL) (show 0≤m^3 by positivity)
      have h3' := mul_le_mul_of_nonneg_left (h3.trans hXL) (show 0≤m^2*|Cfarrow| by positivity)
      have h4' := mul_le_mul_of_nonneg_left h4 (show 0≤m^2*|Cimp| *L^K by positivity)
      have hnum : m^2*s^2*(d-a)+s*(m^3*s+m*E)≤A*L^K*X+m*Y := by
        have he := mul_le_mul_of_nonneg_left hE'' (mul_nonneg hs hm)
        have hYprice := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hm hY0)
        unfold A
        nlinarith only [he,h1',h2',h3',h4',hYprice,show 0≤L^K*X by positivity]
      change (∫ u in Icc a c,R i u)≤2*(Cv*(m^2*s^2*(d-a)+s*(m^3*s+m*E))) at hPair
      rw [← mul_assoc] at hPair
      refine hPair.trans ((mul_le_mul_of_nonneg_left hnum (by positivity : 0≤2*Cv)).trans_eq ?_)
      unfold C M Y
      ring
  change (∫ u in Icc a c,∑ i∈I,R i u)≤_
  rw [integral_finsetSum I (fun i _=>hRi i)]
  refine (Finset.sum_le_sum fun i _=>hPer i).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [← integral_finsetSum I (fun i _=>hNi i)]
  have hMult : (∫ u in Icc a c,∑ i∈I,Near i u)≤m*(∫ u in Icc a c,mixedSlice b es u) := by
    have hh := setIntegral_mono_on (integrable_finsetSum I (fun i _=>hNi i)) (hMixI.const_mul m) measurableSet_Icc
      (fun u _=>lw_group_mixed_mult b es h.trace m₀ hGroup I u)
    simpa only [integral_const_mul] using hh
  have hIc : (I.card:ℝ)≤Csize*likelihoodScale δ N := by
    unfold I stepL
    simpa only [h.fields.1,h.fields.2.1,h.fields.2.2.2.1] using h.size ab hab
  have hpow : L^K≤L^(K+3) := by rw [pow_add];exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hcp : 0≤Csize*likelihoodScale δ N := (Nat.cast_nonneg I.card).trans hIc
  have hp' := mul_le_mul_of_nonneg_right hIc (show 0≤C*L^K*X by positivity)
  have hq' := mul_le_mul_of_nonneg_left hMult hM
  have hC' : C≤Cg := by unfold Cg; linarith [mul_nonneg hM hm]
  have hM' : M*m≤Cg := by unfold Cg; linarith
  have hK' := mul_le_mul_of_nonneg_right (mul_le_mul hC' hpow (by positivity) (by unfold Cg;positivity)) (mul_nonneg hcp hX)
  have hMix' := mul_le_mul_of_nonneg_right hM' hMix0
  change _≤Cg*L^(K+3)*(Csize*likelihoodScale δ N)*X+Cg*(∫ u in Icc a c,mixedSlice b es u)
  nlinarith only [hp',hq',hK',hMix']

end RepulsiveChaos.BlockTestSplit
