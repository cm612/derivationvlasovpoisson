module

public import RieszChaos.ProofsB.InfoGram.FixedEvent

/-! # Finish the finite fixed-data theorem once the uniform affinity estimate is known -/

@[expose] public section
namespace RieszChaos
open Set

/-- The deterministic last step of the finite case: the affinity estimate
uniform in observation time implies the full likelihood conclusion.
Selecting the datum and making the affinity uniform using the time modulus
belong to the stated input, not to the event-to-affinity inference. -/
theorem infoGram_fixed_finite_of_uniform_affinity (M : ℕ) (P : ℝ)
    (hA : ∃ (T C : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteFixedDatum M T x ∧ 2 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ choice : FixedQChoice, ∀ t ∈ fixedMidTimeInterval T,
        fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t ≤
          C * (N : ℝ)^(-(3*P/2))) :
    ∃ (T C : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteFixedDatum M T x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedEventSupProbability T N choice (fixedDatumFlows x N)
          (fixedDatumProfile x) (P*Real.log (N : ℝ)) ≤ C*(N : ℝ)^(-P) := by
  obtain ⟨T,C,x,N₀,hC,hx,hN₀,H⟩ := hA
  refine ⟨T,C,x,N₀,hC,hx,hN₀,?_⟩
  intro N hN choice
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold fixedEventSupProbability
  obtain ⟨u,hu⟩ := fixedMidTimeInterval_nonempty hx.hT.le
  refine csSup_le ⟨_,⟨⟨u,hu⟩,rfl⟩⟩ ?_
  rintro y ⟨t,rfl⟩
  have ht := fixedMidTimeInterval_subset_timeInterval hx.hT.le t.2
  refine ((infoGram_fixed_event hx (by omega) choice ht _).trans
    (mul_le_mul_of_nonneg_left (H N hN choice t.1 t.2) (Real.exp_pos _).le)).trans_eq ?_
  rw [show P * Real.log (N : ℝ) / 2 = Real.log N * (P/2) by ring, ← Real.rpow_def_of_pos hn]
  rw [mul_comm ((N : ℝ)^(P/2)), mul_assoc, ← Real.rpow_add hn]
  congr 2
  ring

end RieszChaos
