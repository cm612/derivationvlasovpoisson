module
public import RepulsiveChaos.Blocks.Comparison.GroupWindow
public import RepulsiveChaos.Blocks.Comparison.Partition
public import RepulsiveChaos.Step.Rest.SmallComponentWork
public import RepulsiveChaos.Blocks.Exterior

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

theorem lw_step_self (b : PhysicalBlock N) (ab : ℝ × ℝ) (i : Fin N) :
    i ∈ stepComp b ab i := by
  unfold stepComp componentLabels
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩

/-- Even without a validity assumption on tuning, a nonempty clipped grid
at a nonnegative final time has positive step length. -/
theorem lw_step_end (tuning : StepTuning) (N : ℕ) (t : ℝ) (ht : 0≤t)
    (ab : ℝ × ℝ) (hab : ab ∈ shortIntervals tuning N t) :
    ab.1 ≤ ab.2 ∧ ab.2 ≤ t := by
  obtain ⟨j,hj',rfl⟩ := (mem_shortIntervals_iff tuning N t ab).mp hab
  have hlen : 0 < stepLength tuning N := by
    by_contra! hn
    have hh : t / stepLength tuning N ≤ 0 := div_nonpos_of_nonneg_of_nonpos ht hn
    have hz : ⌈t / stepLength tuning N⌉₊ = 0 := Nat.ceil_eq_zero.mpr hh
    omega
  exact ⟨min_le_min_left t (mul_le_mul_of_nonneg_right (by linarith) hlen.le),min_le_left _ _⟩

/-- A member of a nonnegative chain begins no earlier than its head. -/
theorem lw_chain_head : ∀ (β : List (ℝ × ℝ)), β.IsChain (fun p q=>p.2=q.1) →
    (∀ ab∈β,ab.1≤ab.2) → ∀ ab∈β,(β.head?.getD (0,0)).1≤ab.1
  | [], _, _, ab, hab => by simp at hab
  | [a], _, _, ab, hab => by rw [List.mem_singleton.mp hab]; simp
  | a::b::β, hc, hp, ab, hab => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hab with rfl|hab
    · simp
    · have hh := lw_chain_head (b::β) hc.2 (fun q hq=>hp q (List.mem_cons_of_mem _ hq)) ab hab
      simp only [List.head?_cons,Option.getD_some] at hh ⊢
      linarith [hp a (by simp),hc.1]

theorem lw_step_window (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (ab : ℝ × ℝ) (hab : ab ∈ β) :
    0 ≤ ab.1-b.t₀ ∧ ab.1≤ab.2 ∧ ab.2-b.t₀≤b.len := by
  have ht : 0≤b.t₀+b.len := add_nonneg h.time.1.1 h.time.2.2.1
  have hmono (q : ℝ × ℝ) (hq:q∈β) := lw_step_end tuning N (b.t₀+b.len) ht q (h.steps.2.2.2.2 q hq)
  have hh := lw_chain_head β h.steps.2.1 (fun q hq=>(hmono q hq).1) ab hab
  rw [h.steps.2.2.1] at hh
  exact ⟨sub_nonneg.mpr hh,(hmono ab hab).1,by linarith [(hmono ab hab).2]⟩

/-- Construct the actual finite family of small components, retaining its
origin labels for the subsequent exterior estimate. -/
theorem small_components_with_origin (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (ab : ℝ × ℝ) (hab : ab ∈ β)
    (hend : ab.2-b.t₀∈Icc 0 b.len) :
    ∃ Js : Finset (Finset (Fin N)), Js.card ≤ blockBudget b ∧
      (∀ J ∈ Js, 1 ≤ J.card ∧ (J.card:ℝ) ≤ tuning.sizeC * logScale N ∧ ∃ i, J=stepComp b ab i) ∧
      ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), smallSlice b es ab u ≤ ∑ J ∈ Js, ∑ j ∈ J, ∑ i ∈ J.filter (fun i => i < j), pairAbs b u i j := by
  let B := blockActive b es (ab.2-b.t₀) \ stepL b ab
  let Js := B.image (stepComp b ab)
  refine ⟨Js, (Finset.card_image_le).trans ((Finset.card_le_card (Finset.sdiff_subset)).trans (h.cap _ hend)), ?_, ?_⟩
  · intro J hJ
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hJ
    have hiL : i ∉ stepL b ab := (Finset.mem_sdiff.mp hi).2
    have hn : (componentSize (fun u=>particleFlow b.δ b.σ u b.initial) ab.1 ab.2 (stepSide b.tuning N) i:ℝ) ≤ tuning.sizeC*logScale N := by
      simp only [stepL,largeLabels,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hiL
      rw [← h.fields.2.2.2.1]
      exact hiL
    refine ⟨Finset.card_pos.mpr ⟨i,lw_step_self b ab i⟩, ?_, i, rfl⟩
    apply le_trans _ hn
    norm_cast
    unfold componentSize stepComp
    omega
  · intro u hu
    let A := blockActive b es u \ stepL b ab
    have hAB : A⊆B := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨blockActive_mono b es hu.2 (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
    have hm : ∀ i∈A,stepComp b ab i∈Js := fun i hi=>Finset.mem_image.mpr ⟨i,hAB hi,rfl⟩
    let g := fun i : Fin N=>∑ j∈(stepComp b ab i).filter (fun j=>i<j),pairAbs b u i j
    change (∑ i∈A,g i)≤_
    rw [← Finset.sum_fiberwise_of_maps_to hm g]
    apply Finset.sum_le_sum
    intro J hJ
    rw [lw_pair_order J (pairAbs b u)]
    have hsub : A.filter (fun i=>stepComp b ab i=J) ⊆ J := by
      intro i hi
      rw [← (Finset.mem_filter.mp hi).2]
      exact lw_step_self b ab i
    calc
      (∑ i∈A.filter (fun i=>stepComp b ab i=J),g i) =
          ∑ i∈A.filter (fun i=>stepComp b ab i=J),∑ j∈J.filter (fun j=>i<j),pairAbs b u i j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [g,(Finset.mem_filter.mp hi).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>Finset.sum_nonneg fun j _=>abs_nonneg _)

/-- LW2-9, exactly the frozen interface. -/
theorem small_components (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (ab : ℝ × ℝ) (hab : ab ∈ β) :
    ∃ Js : Finset (Finset (Fin N)), Js.card ≤ blockBudget b ∧ (∀ J ∈ Js, 1 ≤ J.card ∧ (J.card:ℝ) ≤ tuning.sizeC * logScale N) ∧
      ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), smallSlice b es ab u ≤ ∑ J ∈ Js, ∑ j ∈ J, ∑ i ∈ J.filter (fun i => i < j), pairAbs b u i j := by
  obtain ⟨ha,hab',hc⟩ := lw_step_window δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h ab hab
  obtain ⟨Js,hcJ,hsmall,hslice⟩ := small_components_with_origin δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h ab hab ⟨by linarith,hc⟩
  exact ⟨Js,hcJ,fun J hJ=>⟨(hsmall J hJ).1,(hsmall J hJ).2.1⟩,hslice⟩


/-- On the relative window of a step, its component has only far exterior
partners, irrespective of its cardinality. -/
theorem lw_small_exterior {N : ℕ} (δ σ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (b : PhysicalBlock N) (hN : 1≤N) (hδb : b.δ=δ) (hσb : b.σ=σ)
    (hσ : 0<σ) (hσ' : σ<1) (ab : ℝ×ℝ)
    (ha : 0≤ab.1-b.t₀) (hab : ab.1≤ab.2) (hc : ab.2-b.t₀≤b.len)
    (hℓ : ab.2-ab.1≤spacingD N) (Cfarrow : ℝ)
    (hfar : ∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow)
    (htb : b.tuning=tuning) (r : Fin N) :
    physicalExterior δ σ (blockPath b) (fun _=>stepComp b ab r) (ab.1-b.t₀) (ab.2-b.t₀) ≤
      max 1 Cfarrow * ((stepComp b ab r).card:ℝ)*spacingD N := by
  let J := stepComp b ab r
  let A := ab.1-b.t₀
  let B := ab.2-b.t₀
  let F := fun u i j=>physicalPairForce δ σ (blockPath b u) i j
  have hAB : A≤B := sub_le_sub_right hab _
  have hsep (u : ℝ) (hu : u∈Icc A B) (i j : Fin N) (hi : i∈J) (hj : j∉J) :
      j≠i ∧ stepSide tuning N≤pairDist (blockPath b u) i j := by
    refine ⟨fun hji=>hj (hji.symm ▸ hi),?_⟩
    have heq := sameComponent_equiv (fun u=>particleFlow b.δ b.σ u b.initial) ab.1 ab.2 (stepSide b.tuning N)
    have hi' := (Finset.mem_filter.mp hi).2
    have hn : ¬sameComponent (fun u=>particleFlow b.δ b.σ u b.initial) ab.1 ab.2 (stepSide b.tuning N) i j :=
      fun hij=>hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq.trans hi' hij⟩)
    have hd : 0<stepSide b.tuning N := by rw [htb];unfold stepSide;exact mul_pos ht.1 (spacingD_pos hN)
    have htu : b.t₀+u∈Icc ab.1 ab.2 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hs := separation_of_not_same _ _ _ _ hd i j hn _ htu
    simpa only [blockPath,pairDist,htb] using hs
  have hp (u : ℝ) (hu : u∈Icc A B) : (∑ i∈J,∑ j∈Finset.univ.filter (fun j=>j∉J),F u i j)≤(J.card:ℝ)*max 1 Cfarrow := by
    calc
      _ ≤ ∑ i∈J, max 1 Cfarrow := by
        apply Finset.sum_le_sum
        intro i hi
        apply le_trans _ ((hfar u ⟨ha.trans hu.1,hu.2.trans hc⟩ i).trans (le_max_right _ _))
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsep u hu i j hi (Finset.mem_filter.mp hj).2⟩)
          (fun j _ _=>physicalPairForce_nonneg _ _ _ _ _)
      _ = _ := by simp
  have hX : Continuous (blockPath b) := (particleFlow_cont_all b.δ b.σ b.initial).comp (continuous_const.add continuous_id)
  have hFc (i j : Fin N) : Continuous (fun u=>F u i j) := by
    unfold F physicalPairForce
    have hXi (i : Fin N) : Continuous (fun u=>blockPath b u i) := (continuous_apply i).comp hX
    exact continuous_const.mul (((coreForce_bound (coreRadius_pos hN δ) hσ hσ').1.comp ((continuous_fst.comp (hXi i)).sub (continuous_fst.comp (hXi j)))).norm)
  have hI : IntegrableOn (fun u=>∑ i∈J,∑ j∈Finset.univ.filter (fun j=>j∉J),F u i j) (Icc A B) :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(hFc i j).continuousOn.integrableOn_Icc
  have hCI : IntegrableOn (fun _ : ℝ=>(J.card:ℝ)*max 1 Cfarrow) (Icc A B) := integrableOn_const
  have hM := setIntegral_mono_on hI hCI measurableSet_Icc hp
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hAB),smul_eq_mul] at hM
  change physicalExterior δ σ (blockPath b) (fun _=>J) A B≤_
  refine hM.trans ?_
  have hℓ' : B-A≤spacingD N := by dsimp [A,B];linarith
  nlinarith only [mul_le_mul_of_nonneg_right hℓ' (show 0≤(J.card:ℝ)*max 1 Cfarrow by positivity)]

/-- Weighted-work price on a fixed component. -/
theorem lw_small_pair_integral {N : ℕ} (δ σ T pad Cdata cdata : ℝ)
    (b : PhysicalBlock N) (hN : 1≤N) (hδb : b.δ=δ) (hσb : b.σ=σ)
    (hσ : 0<σ) (hσ' : σ<1) (hf : RepulsiveData T pad Cdata cdata b.f) (hg : b.initial∈goodInitial δ σ)
    (ht₀ : b.t₀∈Icc 0 T) (htlen : b.t₀+b.len≤T) (J : Finset (Fin N))
    (a c : ℝ) (ha : 0≤a) (hac : a≤c) (hc : c≤b.len) :
    (∫ u in Icc a c,∑ j∈J,∑ i∈J.filter (fun i=>i<j),pairAbs b u i j) ≤
      (4*|Cdata|+1)*((J.card:ℝ)^2*(scatterS δ N)^2*(c-a)+
        ∫ u in Icc a c,∑ i∈J,∑ j∈J.filter (fun j=>i<j),
          physicalPairForce δ σ (blockPath b u) i j*(scatterS δ N+pairSpeed (blockPath b u) i j)) := by
  let M := 4*|Cdata|+1
  let s := scatterS δ N
  let F := fun u i j=>physicalPairForce δ σ (blockPath b u) i j
  let W := fun u=>∑ i∈J,∑ j∈J.filter (fun j=>i<j),F u i j*(s+pairSpeed (blockPath b u) i j)
  have hM : 0<M := by dsimp [M];positivity
  have hs : 0≤s := Real.sqrt_nonneg _
  have hwin (u : ℝ) (hu : u∈Icc 0 b.len) : b.t₀+u∈paddedWindow T pad :=
    stop_padded hf ⟨by linarith [ht₀.1,hu.1],by linarith [hu.2]⟩
  have hsub : Icc a c ⊆ Icc 0 b.len := Icc_subset_Icc ha hc
  have hP (u : ℝ) (hu : u∈Icc a c) (i j : Fin N) : pairAbs b u i j≤M*(s^2+F u i j*(s+pairSpeed (blockPath b u) i j)) := by
    apply (lw_window_pair_price δ σ T pad Cdata cdata hN hσ' b hδb hσb hf u (hwin u (hsub hu)) i j).trans
    apply mul_le_mul_of_nonneg_left _ hM.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) (physicalPairForce_nonneg _ _ _ _ _))
  have hPt (u : ℝ) (hu : u∈Icc a c) : (∑ i∈J,∑ j∈J.filter (fun j=>i<j),pairAbs b u i j)≤M*((J.card:ℝ)^2*s^2+W u) := by
    refine (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hP u hu i j).trans ?_
    have he : (∑ i∈J,∑ j∈J.filter (fun j=>i<j),M*(s^2+F u i j*(s+pairSpeed (blockPath b u) i j))) =
        M*((∑ i∈J,∑ j∈J.filter (fun j=>i<j),s^2)+W u) := by unfold W;simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply add_le_add _ le_rfl
    calc
      (∑ i∈J,∑ j∈J.filter (fun j=>i<j),s^2)≤(∑ i∈J,∑ _j∈J,s^2) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>sq_nonneg s)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul];ring
  have hg' : b.initial∈goodInitial b.δ b.σ := by rwa [hδb,hσb]
  have hPi (i j : Fin N) : IntegrableOn (fun u=>pairAbs b u i j) (Icc a c) :=
    (work_K_contOn b hf hg' hN (by rwa [hσb]) (by rwa [hσb]) i j a c hsub hwin).integrableOn_Icc
  have hL : IntegrableOn (fun u=>∑ i∈J,∑ j∈J.filter (fun j=>i<j),pairAbs b u i j) (Icc a c) :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hPi i j
  have hX : Continuous (blockPath b) := (particleFlow_cont_all b.δ b.σ b.initial).comp (continuous_const.add continuous_id)
  have hWc : Continuous W := by
    unfold W
    apply continuous_finsetSum _
    intro i _
    apply continuous_finsetSum _
    intro j _
    have hXi (i : Fin N) : Continuous (fun u=>blockPath b u i) := (continuous_apply i).comp hX
    have hFc : Continuous (fun u=>F u i j) := by
      unfold F physicalPairForce
      exact continuous_const.mul (((coreForce_bound (coreRadius_pos hN δ) hσ hσ').1.comp ((continuous_fst.comp (hXi i)).sub (continuous_fst.comp (hXi j)))).norm)
    apply hFc.mul
    apply continuous_const.add
    unfold pairSpeed
    exact ((continuous_snd.comp (hXi i)).sub (continuous_snd.comp (hXi j))).norm
  have hWi : IntegrableOn W (Icc a c) := hWc.continuousOn.integrableOn_Icc
  have hCi : IntegrableOn (fun _ : ℝ=>(J.card:ℝ)^2*s^2) (Icc a c) := integrableOn_const
  have hh := setIntegral_mono_on hL ((hCi.add hWi).const_mul M) measurableSet_Icc hPt
  rw [integral_const_mul] at hh
  change (∫ u in Icc a c,∑ i∈J,∑ j∈J.filter (fun j=>i<j),pairAbs b u i j)≤M*(∫ u in Icc a c,(J.card:ℝ)^2*s^2+W u) at hh
  rw [integral_add hCi hWi,setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hac),smul_eq_mul] at hh
  simp_rw [lw_pair_order J (pairAbs b _)]
  exact hh.trans_eq (by unfold M W F s;ring)


set_option maxHeartbeats 1200000 in
/-- LW2-10, the sum of the fixed small-component estimates. -/
theorem small_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfarrow : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) →
      ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), smallSlice b es ab u ≤
        C*(logScale N)^3*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N) := by
  have hσ1 : σ<1 := by linarith
  obtain ⟨Cv,hCv,N₁,hV⟩ := StepRest.small_component_work δ σ hδ hδ' hσ hσ' (max 1 Cfarrow) (by positivity) tuning.sizeC
  let M := 4*|Cdata|+1
  let C := M*(tuning.sizeC^2+Cv)
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨C,by dsimp [C];positivity,N₁,?_⟩
  intro N hN f β b es h hfar ab hab
  have hN1 : 1≤N := by have := h.n2;omega
  let a := ab.1-b.t₀
  let c := ab.2-b.t₀
  let L := logScale N
  let s := scatterS δ N
  let D := spacingD N
  have hL : 1≤L := outer_logScale_one_le h.n2
  have hs : 0≤s := Real.sqrt_nonneg _
  have hD : 0<D := spacingD_pos hN1
  obtain ⟨ha,hab',hc⟩ := lw_step_window δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h ab hab
  have hac : a≤c := sub_le_sub_right hab' _
  have hℓ : ab.2-ab.1≤D := (shortIntervals_step_le tuning ht N hN1 _ ab (h.steps.2.2.2.2 ab hab)).trans (by
    unfold stepLength stepSide D
    exact (mul_le_of_le_one_left (mul_nonneg ht.1.le hD.le) ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have hℓ' : c-a≤D := by dsimp [a,c];linarith
  have hℓ1 : c-a≤1 := hℓ'.trans (spacingD_le_one N hN1)
  obtain ⟨Js,hJcard,hJsmall,hSlice⟩ := small_components_with_origin δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h ab hab ⟨by linarith,hc⟩
  have hf : RepulsiveData T pad Cdata cdata b.f := by rw [h.fields.2.2.1];exact h.data
  have hg : b.initial∈goodInitial b.δ b.σ := by rw [h.fields.1,h.fields.2.1];exact h.good
  have hσb : 0<b.σ := by rwa [h.fields.2.1]
  have hσb' : b.σ<1 := by rwa [h.fields.2.1]
  obtain ⟨hY,hPath⟩ := lw_block_path δ σ hN1 hσ hσ1 b h.fields.1 h.fields.2.1 h.good
  let P := fun J : Finset (Fin N) => fun u : ℝ=>∑ j∈J,∑ i∈J.filter (fun i=>i<j),pairAbs b u i j
  have hJbound (J : Finset (Fin N)) (hJ : J∈Js) :
      (∫ u in Icc a c,P J u)≤C*L^3*(s^2+s*D) := by
    obtain ⟨hJ1,hJsize,r,rfl⟩ := hJsmall J hJ
    let J := stepComp b ab r
    have hE := lw_small_exterior δ σ tuning ht b hN1 h.fields.1 h.fields.2.1 hσ hσ1 ab ha hab' hc hℓ Cfarrow hfar h.fields.2.2.2.1 r
    have hE' : physicalExterior δ σ (fun u=>particleFlow δ σ u (blockInitial b)) (fun _=>J) a c≤max 1 Cfarrow*(J.card:ℝ)*D := by
      have he : (fun u=>particleFlow δ σ u (blockInitial b))=blockPath b := funext fun u=>(hPath u).symm
      rw [he]
      exact hE
    have hW := hV N hN (blockInitial b) hY a c hac hℓ' J hJsize hJ1 hE'
    simp_rw [← hPath] at hW
    have hP := lw_small_pair_integral δ σ T pad Cdata cdata b hN1 h.fields.1 h.fields.2.1 hσ hσ1 hf h.good h.time.1 h.time.2.1 J a c ha hac hc
    refine hP.trans ?_
    have hsD : 0≤s^2+s*D := by positivity
    have hc2 : (J.card:ℝ)^2*s^2*(c-a)≤tuning.sizeC^2*L^3*(s^2+s*D) := by
      have hcard : (J.card:ℝ)^2≤(tuning.sizeC*L)^2 := pow_le_pow_left₀ (by positivity) hJsize 2
      have hLL : L^2≤L^3 := by nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL)]
      calc
        _≤(J.card:ℝ)^2*s^2 := mul_le_of_le_one_right (by positivity) hℓ1
        _≤(tuning.sizeC*L)^2*s^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg s)
        _≤_ := by
          have h1 := mul_le_mul_of_nonneg_right hLL (show 0≤tuning.sizeC^2*s^2 by positivity)
          have h2 := mul_nonneg (show 0≤tuning.sizeC^2*L^3 by positivity) (mul_nonneg hs hD.le)
          nlinarith only [h1,h2]
    unfold C
    apply (mul_le_mul_of_nonneg_left (add_le_add hc2 hW) hM.le).trans_eq
    ring
  have hwin (u : ℝ) (hu : u∈Icc 0 b.len) : b.t₀+u∈paddedWindow T pad :=
    stop_padded hf ⟨by linarith [h.time.1.1,hu.1],by linarith [h.time.2.1,hu.2]⟩
  have hPi (i j : Fin N) : IntegrableOn (fun u=>pairAbs b u i j) (Icc a c) :=
    (work_K_contOn b hf hg hN1 hσb hσb' i j a c (Icc_subset_Icc ha hc) hwin).integrableOn_Icc
  have hJI (J : Finset (Fin N)) : IntegrableOn (P J) (Icc a c) :=
    integrable_finsetSum _ fun j _=>integrable_finsetSum _ fun i _=>hPi i j
  have hSI : IntegrableOn (smallSlice b es ab) (Icc a c) := by
    have he : smallSlice b es ab=(fun u=>∑ i : Fin N,( {v : ℝ | i∈blockActive b es v ∧ i∉stepL b ab}).indicator
          (fun v=>∑ j∈(stepComp b ab i).filter (fun j=>i<j),pairAbs b v i j) u) := by
      funext u
      unfold smallSlice
      have he : blockActive b es u \ stepL b ab = Finset.univ.filter (fun i=>i∈blockActive b es u ∧ i∉stepL b ab) := by ext i; simp
      rw [he,Finset.sum_filter]
      simp only [Set.indicator_apply,Set.mem_setOf_eq]
    rw [he]
    apply integrable_finsetSum
    intro i _
    have hm : MeasurableSet {v : ℝ | i∈blockActive b es v ∧ i∉stepL b ab} :=
      by
        by_cases hi : i∈stepL b ab
        · simp [hi]
        · simpa only [hi,not_false_eq_true,and_true] using measurableSet_mem_blockActive b es i
    exact (integrable_finsetSum _ fun j _=>hPi i j).indicator hm
  have hh := setIntegral_mono_on hSI (integrable_finsetSum _ fun J _=>hJI J) measurableSet_Icc hSlice
  rw [integral_finsetSum Js (fun J _=>hJI J)] at hh
  refine hh.trans ((Finset.sum_le_sum fun J hJ=>hJbound J hJ).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hcJ : (Js.card:ℝ)≤blockBudget b := by exact_mod_cast hJcard
  have hpos : 0≤C*L^3*(s^2+s*D) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hcJ hpos]

end RepulsiveChaos.BlockTestSplit
