module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.LongDefs
public import RepulsiveChaos.Blocks.Launch.Cap

/-! # A polynomial box for all labels, including the omitted labels -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open RepulsiveChaos (productLaw)

theorem lngA_ready_box (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f → ∀ N ≥ N₀, 2 ≤ N →
      ∀ t ∈ Icc 0 T, SampleGood a 1 (productLaw f t N)
        {Z : Config N | ∀ i, ‖Z i‖ ≤ (N:ℝ)^2} := by
  obtain ⟨N₀,h₀⟩ := dns_phase_cap_tail 0 T pad Cf cf le_rfl a
  refine ⟨N₀, ?_⟩
  intro f hf N hn hN t ht
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hscale : likelihoodScale N ≤ RepulsiveChaos.likelihoodScale 0 N :=
    Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eta])
  refine ⟨?_,?_⟩
  · rw [show {Z : Config N | ∀ i, ‖Z i‖ ≤ (N:ℝ)^2} =
      ⋂ i : Fin N, {Z : Config N | ‖Z i‖ ≤ (N:ℝ)^2} by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  · rw [one_mul]
    refine (measure_mono ?_).trans ((h₀ f hf.toDensData N hn t ht).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hscale (neg_nonpos.mpr ha.le)))))
    intro Z hZ
    obtain ⟨i,hi⟩ := not_forall.mp hZ
    refine ⟨i,?_⟩
    have hnorm : ‖Z i‖ ≤ ‖(Z i).1‖ + ‖(Z i).2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact lt_of_le_of_lt (by nlinarith : (N:ℝ) ≤ (N:ℝ)^2) ((lt_of_not_ge hi).trans_le hnorm)

end ChaosF.Proofs
