module
public import RepulsiveChaos.Blocks.Comparison.GroupWindow
public import RepulsiveChaos.Blocks.Comparison.Partition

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

end RepulsiveChaos.BlockTestSplit
