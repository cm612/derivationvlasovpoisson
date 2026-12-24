module
public import ChaosF.Section5.Proofs.FutureEndpointTests

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

/-- Actual inner step scales, time interval and omission budget. -/
theorem future_run_inner {N : ℕ} (hN : 2≤N) {E : Env} {T : ℝ} (hET : E.T=T) (hT : 0<T)
    {Z : ℝ→Config N} {te : ℝ} (hte : te∈obsMesh T N)
    (hL : innerLen T N∈Icc (scH N/2) (scH N)) (R : Run N) (j : ℕ) (hj : j<nSteps (innerLen T N) te) :
    let I := R.inner E Z te j
    I.Inner ∧ I.InTime T ∧ likelihoodScale N≤I.P ∧ 0<I.P ∧
    I.a=startOf (innerLen T N) j ∧ I.b=endOf (innerLen T N) te j := by
  intro I
  have hh : 0<scH N := (future_step_scales N hN).1
  have hp : 0<likelihoodScale N := by unfold likelihoodScale; positivity
  obtain ⟨n,hte'⟩ := hte
  have ht0 : 0≤te := by rw [hte']; exact le_min hT.le (by positivity)
  have htT : te≤T := by rw [hte']; exact min_le_left _ _
  have hl : 0 < innerLen T N := (half_pos hh).trans_le hL.1
  obtain ⟨ha,hab,hb,hlen⟩ := future_step_grid_bounds (innerLen T N) te hl ht0 j hj
  have hIa : I.a=startOf (innerLen T N) j := by simp only [I,Run.inner,Run.bare,hET]
  have hIb : I.b=endOf (innerLen T N) te j := by simp only [I,Run.inner,Run.bare,hET]
  have hI : I.Inner := ⟨rfl,rfl⟩
  have hP : likelihoodScale N≤I.P := by
    change likelihoodScale N≤likelihoodScale N+_
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact ⟨hI,⟨by rw [hIa]; exact ha,by rw [hIa,hIb]; exact hab,by rw [hIb]; exact hb.trans htT,
    by rw [hIa,hIb,hI.1]; exact hlen.trans hL.2⟩,hP,hp.trans_le hP,hIa,hIb⟩

end ChaosF.Proofs
