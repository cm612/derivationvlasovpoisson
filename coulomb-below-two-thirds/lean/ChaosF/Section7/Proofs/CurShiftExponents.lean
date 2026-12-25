module
public import ChaosF.Section7.Proofs.CurScaledExponents
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open Filter

/-- The displacement and its derivative cost are polynomially
smaller than the coarse radius and speed respectively. -/
theorem cur_shift_exponents (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      C*logScale N^m*(N:ℝ)^(-759640*eta)≤scRf N ∧
      C*logScale N^m*(N:ℝ)^(-759640*eta)≤scH N*powScale (-90000) N/4 := by
  obtain ⟨Nr,hNr⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C (257721*eta) 1 m (by norm_num [eta]) one_pos)
  obtain ⟨Nv,hNv⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C (408760*eta) (1/4) m (by norm_num [eta]) (by norm_num))
  refine ⟨Nr+Nv,?_⟩
  intro N hNN hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h₁ : (N:ℝ)^(-759640*eta)=(N:ℝ)^(-257721*eta)*scRf N := by
    unfold scRf powScale; rw [←Real.rpow_add hn]
    congr 1
    norm_num [eta]
  have h₂ : (N:ℝ)^(-759640*eta)=(N:ℝ)^(-408760*eta)*scH N*powScale (-90000) N := by
    unfold scH powScale
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    congr 1
    norm_num [eta]
  refine ⟨?_,?_⟩
  · rw [h₁,←mul_assoc]
    have h := mul_le_mul_of_nonneg_right (hNr N (by omega)) (show 0≤scRf N by unfold scRf powScale; positivity)
    simpa only [one_mul,logScale,neg_mul] using h
  · rw [h₂]
    have h := mul_le_mul_of_nonneg_right (hNv N (by omega)) (show 0≤scH N*powScale (-90000) N by unfold scH powScale; positivity)
    unfold logScale
    exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))

end ChaosF.Proofs
