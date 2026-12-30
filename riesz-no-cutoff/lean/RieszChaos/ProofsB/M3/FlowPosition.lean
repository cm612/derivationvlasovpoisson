module

public import RieszChaos.ProofsB.M3.FlowIntegral
public import RieszChaos.ProofsB.M3.FlowSlice
public import RieszChaos.ProofsB.S5.S5Independent

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ContDiff Interval

/-- Velocity derivatives of the position carry one elapsed-time factor. -/
theorem mthree_flow_position
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ k, 1 ≤ k → k ≤ m → ∀ x v,
        ‖iteratedFDeriv ℝ k (fun w => (Φ (s+u) s (x,w)).1) v‖ ≤ C * u := by
  obtain ⟨hcd, ⟨C, hC, hbd⟩, hc⟩ :=
    mthree_flow_slice hα hf hΦ hm (ContinuousLinearMap.snd ℝ Pos Pos)
  refine ⟨C, hC, ?_⟩
  intro s hs u hu k hk hkm x v
  let A : ℝ → Pos → Pos := fun r w => (Φ (s+r) s (x,w)).2
  have hs' : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hf.hT.le hs
  have ht (r : ℝ) (hr : r ∈ Icc 0 u) : s+r ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 hr.1, add_le_add hs.2 (hr.2.trans hu.2)⟩
  have hAc (j : ℕ) (hj : j ≤ m) :
      ContinuousOn (fun p : ℝ × Pos => iteratedFDeriv ℝ j (A p.1) p.2)
        (Icc 0 u ×ˢ univ) := by
    let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
    let g : (Icc 0 u ×ˢ (univ : Set Pos) : Set (ℝ × Pos)) → S × Phase :=
      fun p => (⟨(s+p.1.1,s), ht _ p.2.1, hs'⟩, (x,p.1.2))
    have hg : Continuous g := by
      apply Continuous.prodMk
      · exact ((continuous_const.add (continuous_fst.comp continuous_subtypeVal)).prodMk
          continuous_const).subtype_mk _
      · exact continuous_const.prodMk (continuous_snd.comp continuous_subtypeVal)
    exact continuousOn_iff_continuous_domRestrict.mpr ((hc j hj).comp hg)
  have hEq (w : Pos) :
      (Φ (s+u) s (x,w)).1 = x + ∫ r in (0 : ℝ)..u, A r w :=
    independentPath_position_eq_integral hΦ.characteristics hs hf.hT.le hu.1 hu.2 (x,w)
  have hnorm := mthree_flow_integral_norm hkm hu.1 (B := fun _ => x) contDiff_const
    hEq (fun r hr => hcd (s+r) (ht r hr) s hs' x) hAc
      (fun r hr w => hbd (s+r) (ht r hr) s hs' k hk hkm x w) v
  simpa [iteratedFDeriv_const_of_ne (by omega : k ≠ 0) x] using hnorm

/-- Uniform derivatives and the short-time improvement for the position
component on fixed-position slices. -/
theorem mthree_flow_jets
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) :
    (∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ContDiff ℝ 4 (Φ (s+u) s)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ k, 1 ≤ k → k ≤ 3 → ∀ x v,
      ‖iteratedFDeriv ℝ k (Φ (s+u) s) (x,v)‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (fun w => (Φ (s+u) s (x,w)).1) v‖ ≤ C * u := by
  obtain ⟨hcd, ⟨C, hC, hbd⟩, -⟩ :=
    mthree_flow_uniform hα hf hΦ (m := 4) (by omega)
  obtain ⟨B, hB, hpos⟩ :=
    mthree_flow_position hα hf hΦ (m := 3) (by omega)
  have ht (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      s+u ∈ profileTimeInterval T := ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 hu.2⟩
  refine ⟨fun s hs u hu => hcd (s+u) (ht s hs u hu) s
    (mem_profileTimeInterval_of_mem_Icc hf.hT.le hs), ⟨max C B, hC.trans (le_max_left _ _), ?_⟩⟩
  intro s hs u hu k hk1 hk3 x v
  exact ⟨(hbd (s+u) (ht s hs u hu) s (mem_profileTimeInterval_of_mem_Icc hf.hT.le hs)
    k hk1 (by omega) (x,v)).trans (le_max_left _ _),
    (hpos s hs u hu k hk1 hk3 x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1)⟩

end RieszChaos.ProofsB
