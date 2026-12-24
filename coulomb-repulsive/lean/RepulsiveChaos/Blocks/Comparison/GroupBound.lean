module
public import RepulsiveChaos.Blocks.Comparison.GroupWindow
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.PairBins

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

end RepulsiveChaos.BlockTestSplit
