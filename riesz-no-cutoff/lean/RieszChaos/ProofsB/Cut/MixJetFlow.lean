module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.M3.FlowPosition

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs RepulsiveChaos.ExampleSplit
open scoped ContDiff Interval

theorem cut_mix_flow_uniform_of_field
    (D : CutTrial) {m : ℕ} (hm : 1 ≤ m)
    (hJ : JetH unitW 0 m Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g))) :
    (∀ t ∈ profileTimeInterval D.T, ∀ s ∈ profileTimeInterval D.T, ContDiff ℝ m (D.flow.Φ t s)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval D.T, ∀ s ∈ profileTimeInterval D.T,
      ∀ k, 1 ≤ k → k ≤ m → ∀ z, ‖iteratedFDeriv ℝ k (D.flow.Φ t s) z‖ ≤ C) ∧
    (∀ k ≤ m, Continuous (fun p :
      (profileTimeInterval D.T ×ˢ profileTimeInterval D.T : Set (ℝ × ℝ)) × Phase =>
        iteratedFDeriv ℝ k (D.flow.Φ p.1.1.1 p.1.1.2) p.2)) := by
  let S : Set (ℝ × ℝ) := profileTimeInterval D.T ×ˢ profileTimeInterval D.T
  have hS : Bornology.IsBounded S :=
    Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (D.T + 1)) (Metric.isBounded_Icc 0 (D.T + 1))
  have hJ' : JetH unitW 0 m Phase (fun p : S => D.flow.Φ p.1.1 p.1.2) :=
    flow_jet (β := 0) le_rfl zero_le_one hm hJ D.clamped S hS
  obtain ⟨hcd, ⟨C, hC⟩, hc, -⟩ := jet_to_contDiff m hJ'
  refine ⟨fun t ht s hs => hcd ⟨(t,s), ht, hs⟩, ⟨max C 0, le_max_right _ _, ?_⟩, hc⟩
  intro t ht s hs k hk1 hkm z
  exact (by simpa [unitW] using hC (⟨(t,s), ht, hs⟩ : S) z k hk1 hkm :
    ‖iteratedFDeriv ℝ k (D.flow.Φ t s) z‖ ≤ C).trans (le_max_left _ _)

theorem cut_mix_flow_slice_of_field
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : CutTrial) {m : ℕ} (hm : 1 ≤ m)
    (hJ : JetH unitW 0 m Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)))
    (M : Phase →L[ℝ] E) :
    (∀ t ∈ profileTimeInterval D.T, ∀ s ∈ profileTimeInterval D.T, ∀ x,
      ContDiff ℝ m (fun w => M (D.flow.Φ t s (x,w)))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval D.T, ∀ s ∈ profileTimeInterval D.T,
      ∀ k, 1 ≤ k → k ≤ m → ∀ x v,
        ‖iteratedFDeriv ℝ k (fun w => M (D.flow.Φ t s (x,w))) v‖ ≤ C) ∧
    (∀ k ≤ m, Continuous (fun p :
      (profileTimeInterval D.T ×ˢ profileTimeInterval D.T : Set (ℝ × ℝ)) × Phase =>
        iteratedFDeriv ℝ k (fun w => M (D.flow.Φ p.1.1.1 p.1.1.2 (p.2.1,w))) p.2.2)) := by
  obtain ⟨hcd, ⟨C, hC, hbd⟩, hc⟩ := cut_mix_flow_uniform_of_field D hm hJ
  let L := ContinuousLinearMap.inr ℝ Pos Pos
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖((0 : Pos), w)‖ ≤ 1 * ‖w‖
    simp [Prod.norm_def]
  refine ⟨?_, ⟨‖M‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩, ?_⟩
  · intro t ht s hs x
    exact M.contDiff.comp ((hcd t ht s hs).comp (contDiff_const.prodMk contDiff_id))
  · intro t ht s hs k hk1 hkm x v
    rw [mthree_flow_slice_deriv (hcd t ht s hs) hkm]
    refine (M.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)).trans
      (hbd t ht s hs k hk1 hkm (x,v))
  · intro k hk
    have hpre := (ContinuousMultilinearMap.continuous_precomp
      (fun _ : Fin k => L)).comp (hc k hk)
    have hpost := M.continuous_postcomp_continuousMultilinearMap.comp hpre
    refine hpost.congr (fun p => ?_)
    simpa only [Function.comp_apply] using
      (mthree_flow_slice_deriv (hcd p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2) hk M p.2.1 p.2.2).symm

theorem cut_mix_flow_position_of_field
    (D : CutTrial) {m : ℕ} (hm : 1 ≤ m)
    (hJ : JetH unitW 0 m Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) D.T, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ k, 1 ≤ k → k ≤ m → ∀ x v,
        ‖iteratedFDeriv ℝ k (fun w => (D.flow.Φ (s+u) s (x,w)).1) v‖ ≤ C * u := by
  obtain ⟨hcd, ⟨C, hC, hbd⟩, hc⟩ :=
    cut_mix_flow_slice_of_field D hm hJ (ContinuousLinearMap.snd ℝ Pos Pos)
  refine ⟨C, hC, ?_⟩
  intro s hs u hu k hk hkm x v
  let A : ℝ → Pos → Pos := fun r w => (D.flow.Φ (s+r) s (x,w)).2
  have hs' : s ∈ profileTimeInterval D.T := mem_profileTimeInterval_of_mem_Icc D.hT.le hs
  have ht (r : ℝ) (hr : r ∈ Icc 0 u) : s+r ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hr.1, add_le_add hs.2 (hr.2.trans hu.2)⟩
  have hAc (j : ℕ) (hj : j ≤ m) :
      ContinuousOn (fun p : ℝ × Pos => iteratedFDeriv ℝ j (A p.1) p.2)
        (Icc 0 u ×ˢ univ) := by
    let S : Set (ℝ × ℝ) := profileTimeInterval D.T ×ˢ profileTimeInterval D.T
    let g : (Icc 0 u ×ˢ (univ : Set Pos) : Set (ℝ × Pos)) → S × Phase :=
      fun p => (⟨(s+p.1.1,s), ht _ p.2.1, hs'⟩, (x,p.1.2))
    have hg : Continuous g := by
      apply Continuous.prodMk
      · exact ((continuous_const.add (continuous_fst.comp continuous_subtypeVal)).prodMk
          continuous_const).subtype_mk _
      · exact continuous_const.prodMk (continuous_snd.comp continuous_subtypeVal)
    exact continuousOn_iff_continuous_domRestrict.mpr ((hc j hj).comp hg)
  have hEq (w : Pos) :
      (D.flow.Φ (s+u) s (x,w)).1 = x + ∫ r in (0 : ℝ)..u, A r w :=
    independentPath_position_eq_integral D.flow.characteristic hs D.hT.le hu.1 hu.2 (x,w)
  have hnorm := mthree_flow_integral_norm hkm hu.1 (B := fun _ => x) contDiff_const
    hEq (fun r hr => hcd (s+r) (ht r hr) s hs' x) hAc
      (fun r hr w => hbd (s+r) (ht r hr) s hs' k hk hkm x w) v
  simpa [iteratedFDeriv_const_of_ne (by omega : k ≠ 0) x] using hnorm

/-- Uniform derivatives and the short-time improvement for the position
component on fixed-position slices. -/
theorem cut_mix_flow_jets_of_field
    (D : CutTrial)
    (hJ : JetH unitW 0 4 Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g))) :
    (∀ s ∈ Icc (0 : ℝ) D.T, ∀ u ∈ Icc (0 : ℝ) 1, ContDiff ℝ 4 (D.flow.Φ (s+u) s)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) D.T, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ k, 1 ≤ k → k ≤ 3 → ∀ x v,
      ‖iteratedFDeriv ℝ k (D.flow.Φ (s+u) s) (x,v)‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (fun w => (D.flow.Φ (s+u) s (x,w)).1) v‖ ≤ C * u := by
  obtain ⟨hcd, ⟨C, hC, hbd⟩, -⟩ :=
    cut_mix_flow_uniform_of_field D (m := 4) (by omega) hJ
  obtain ⟨B, hB, hpos⟩ :=
    cut_mix_flow_position_of_field D (m := 4) (by omega) hJ
  have ht (s : ℝ) (hs : s ∈ Icc (0 : ℝ) D.T) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 hu.2⟩
  refine ⟨fun s hs u hu => hcd (s+u) (ht s hs u hu) s
    (mem_profileTimeInterval_of_mem_Icc D.hT.le hs), ⟨max C B, hC.trans (le_max_left _ _), ?_⟩⟩
  intro s hs u hu k hk1 hk3 x v
  exact ⟨(hbd (s+u) (ht s hs u hu) s (mem_profileTimeInterval_of_mem_Icc D.hT.le hs)
    k hk1 (by omega) (x,v)).trans (le_max_left _ _),
    (hpos s hs u hu k hk1 (by omega) x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1)⟩

end RieszChaos.ProofsB
