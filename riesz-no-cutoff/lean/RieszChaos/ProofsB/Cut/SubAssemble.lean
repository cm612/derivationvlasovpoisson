module

public import RieszChaos.ProofsB.Cut.SubAssemblyData
public import RieszChaos.ProofsB.Cut.SubStageAdd

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 650000 in
theorem cut_sub_assemble (D : CutTrial)
    (hr : cut_sub_ready D)
    (hsmall : cut_sub_decaying_stage D (cut_sub_small_kernel D))
    (hmid : cut_sub_decaying_stage D (cut_sub_middle_kernel D))
    (houter : cut_sub_independent_input D) :
    cut_sub_family_at D.α D.T D.F D.χ D.S := by
  classical
  obtain ⟨A,hA,hAe⟩ := hsmall
  obtain ⟨M,hM,hMe⟩ := hmid
  obtain ⟨I,B,hB,hI⟩ := houter
  let V (N : ℕ) (R : ℝ) : ConfigObservable N :=
    fun r Z => (A N r Z + M N r Z) + I N R r Z
  let Q (N : ℕ) (R : ℝ) := fun s z w =>
    bKernel (linearisedKernel D.α (D.F N)) s z w - cut_sub_regular_kernel D N R s z w
  let ready (N : ℕ) (R : ℝ) : Prop :=
    SmoothSymmetricCorrection D.T (D.S N) (V N R) ∧
      ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N) (V N R) (Q N R) s
  let P : (N : ℕ) → ℝ → ConfigObservable N :=
    fun N R => if ready N R then V N R else fun _ _ => 0
  have hQ (N : ℕ) (R s : ℝ) (z w : Phase) :
      (cut_sub_small_kernel D N s z w + cut_sub_middle_kernel D N s z w) +
        cut_sub_outer_kernel D R N s z w = Q N R s z w := by
    unfold cut_sub_small_kernel cut_sub_middle_kernel cut_sub_outer_kernel Q
    abel
  have hzero (N : ℕ) (R s : ℝ) (hR : 0 < R) (hs : s ∈ Icc 0 D.T) :
      MicroIntegrable D.T (D.F N) (D.S N) (fun _ _ => 0) (Q N R) s := by
    refine ⟨integrable_zero _ _ _,?_⟩
    have hz (Z : Config N) : particleTransportDerivative D.T (D.S N) (fun _ _ => 0) s Z = 0 := by
      unfold particleTransportDerivative
      simp
    simpa only [hz,zero_add,Q] using hr.2 N R s hR hs
  refine ⟨P,?_,?_,fun R => B R + R,?_ ,?_⟩
  · intro N R _
    by_cases h : ready N R
    · simpa only [P,ite_eq_left h] using h.1
    · simpa only [P,ite_eq_right h] using zero_smoothSymmetricCorrection D.T (D.S N)
  · intro N R s hR hs
    by_cases h : ready N R
    · simpa only [P,ite_eq_left h,Q,cut_sub_regular_kernel] using h.2 s hs
    · simpa only [P,ite_eq_right h,Q,cut_sub_regular_kernel] using hzero N R s hR hs
  · simpa only [add_zero,id_eq] using hB.add
      (tendsto_id.mono_left (show (𝓝[>] (0:ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  · filter_upwards [hI,self_mem_nhdsWithin] with R hI hR
    have hRp : 0 < R := hR
    filter_upwards [hA,hM,hI,hAe (R/2) (by positivity),hMe (R/2) (by positivity)]
      with N hA hM hI hAe hMe
    have H (s : ℝ) (hs : s ∈ Icc 0 D.T) :=
      cut_sub_stage_add D N hs (hr.1 N s hs) hA.1 hM.1 (hA.2 s hs) (hM.2 s hs)
    have J (s : ℝ) (hs : s ∈ Icc 0 D.T) :=
      cut_sub_stage_add D N hs (hr.1 N s hs) (H s hs).1 hI.1 (H s hs).2.1 (hI.2 s hs).1
    have hRdy : ready N R := by
      have hs₀ : (0:ℝ) ∈ Icc 0 D.T := ⟨le_rfl,D.hT.le⟩
      refine ⟨(J 0 hs₀).1,fun s hs => ?_⟩
      exact indg_microIntegrable_congr (hQ N R s) (J s hs).2.1
    intro s hs
    change microSubcriticalError D.α D.T (D.F N) D.χ (D.S N) (P N R) R s ≤ _
    rw [show P N R = V N R from ite_eq_left hRdy]
    have hJE := (J s hs).2.2
    have hQ' : (fun z w => (cut_sub_small_kernel D N s z w + cut_sub_middle_kernel D N s z w) +
        cut_sub_outer_kernel D R N s z w) = Q N R s := funext fun z => funext (hQ N R s z)
    unfold cut_sub_stage_error at hJE
    dsimp only at hJE
    rw [hQ'] at hJE
    refine hJE.trans ?_
    have hAM := (H s hs).2.2.trans (add_le_add (hAe s hs) (hMe s hs))
    have hOut := (hI.2 s hs).2
    change cut_sub_stage_error D N (fun r Z => A N r Z + M N r Z)
        (fun r z w => cut_sub_small_kernel D N r z w + cut_sub_middle_kernel D N r z w) s +
        cut_sub_stage_error D N (I N R) (cut_sub_outer_kernel D R N) s ≤ _
    exact (add_le_add hAM hOut).trans_eq (by ring)

end RieszChaos.ProofsB
