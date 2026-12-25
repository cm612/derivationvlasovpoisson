module
public import ChaosF.Section7.Proofs.CurShiftJointMaps
public import ChaosF.Section6.Proofs.CoarseLaw

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Fixed polynomial-free density caps on both launch marginals,
and exact unit support for the conditional offset. -/
theorem cur_shift_density_bounds (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) :
    ∃ D Dh : ℝ,0<D ∧ 0<Dh ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s : ℝ),N₀≤N→F.Setup s P Bs T pad Cf cf N→
      IsProbabilityMeasure (F.hatLaw N s) ∧ (∀ z,IsProbabilityMeasure (F.offLaw N s z)) ∧
      (∀ z,0<F.hatDens N s z) ∧ F.hatLaw N s≤ENNReal.ofReal Dh • markLaw F.E.f s ∧
      (∀ z ξ,ENNReal.ofReal (F.offDens N s z ξ)≤ENNReal.ofReal D) ∧
      (∀ z ξ,1<‖ξ‖→ENNReal.ofReal (F.offDens N s z ξ)=0) ∧
      (∀ z,F.offLaw N s z {ξ | 1<‖ξ‖}=0) := by
  obtain ⟨C,hC,N₁,h₁⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨Ch,hCh,N₂,h₂⟩ := coarse_laws P hP Bs T pad Cf cf
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Pos) 1).exists_bound_of_continuousOn hP.ψ.smooth.continuous.continuousOn
  let B' := 1+max 0 B
  have hB' : 0<B' := by unfold B'; positivity
  have hψ (ξ : Pos) : P.ψ ξ≤B' := by
    by_cases h : ξ∈Metric.closedBall (0:Pos) 1
    · have H := hB ξ h
      rw [Real.norm_of_nonneg (hP.ψ.nonneg ξ)] at H
      unfold B'; linarith [le_max_right 0 B]
    · have H : 1<‖ξ‖ := by simpa [Metric.mem_closedBall,dist_zero_right,not_le] using h
      rw [hP.ψ.support ξ H]; exact hB'.le
  let D := (1+C)*B'
  refine ⟨D,1+Ch,by unfold D; positivity,by positivity,N₁+N₂,?_⟩
  intro F N s hN hF
  obtain ⟨hhat,hprob,hunit,hD⟩ := h₁ F N s (by omega) hF
  obtain ⟨_,_,_,hdom⟩ := h₂ F N s (by omega) hF (F.hatLaw N s) (Or.inl rfl)
  have hR := od_scRf_bounds (show 1≤N by have := hF.two; omega)
  refine ⟨hhat,hprob,fun z=>(hD z).1,hdom,?_,?_,hunit⟩
  · intro z ξ
    apply ENNReal.ofReal_le_ofReal
    have H := (abs_le.mp ((hD z).2.2.2 ξ)).2
    have H' : F.offDens N s z ξ≤(1+C*scRf N)*P.ψ ξ := by linarith
    refine H'.trans ?_
    unfold D
    exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hR.2 hC.le]) (hψ ξ) (hP.ψ.nonneg ξ) (by positivity)
  · intro z ξ hξ
    have H := (hD z).2.2.2 ξ
    rw [hP.ψ.support ξ hξ,mul_zero,sub_zero] at H
    rw [abs_eq_zero.mp (le_antisymm H (abs_nonneg _)),ENNReal.ofReal_zero]

end ChaosF.Proofs
