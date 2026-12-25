module

public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundTruncations

/-! # A bounded smooth profile supplies zero-block data at every finite order -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem fixed_oscillatory_smooth_input (B : CbSmoothProfile) :
    ∀ n≥6,∃ C : ℕ→ℝ,
      W1PerturbInput n 2 0 ((2:ℝ)^(-(n+25:ℝ))) C (B:Phase→ℝ) (fun _ _=>0) := by
  have H := B.2.2
  choose C hC HC using H
  intro n hn
  refine ⟨C,⟨hn,le_rfl,by positivity,le_rfl,hC,B.2.1.of_le (by simp),fun i=>Fin.elim0 i,
    fun j _=>HC j,?_⟩⟩
  intro j hj z
  simp only [Fin.sum_univ_zero]
  exact mul_nonneg (hC j) (by positivity)

end RieszChaos.ProofsB
