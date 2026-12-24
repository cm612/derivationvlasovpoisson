module

public import ChaosF.Section7.Proofs.SignedTubeDwell

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- Assign each spatial shell occupation to an effective-speed class.
For the smallest speed class the entire step is an admissible dwell
bound; all larger classes use the tangent-line estimate. -/
theorem signed_class_occupation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V A : ℝ → E) (a b h r C : ℝ)
    (hlen : b-a ≤ h) (hh : 0 < h) (hr : 0 < r)
    (hC : 0 ≤ C) (hsmall : C*h^2 ≤ 1/24)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ C*‖X t‖)
    (U : Finset ℝ) (hU : ∀ u∈U, 0 < u)
    (hcover : ∀ t∈Icc a b, ‖X t‖ ≤ r → ∃ u∈U,
      r ≤ h*u ∧ ‖V t‖ ≤ u ∧ (u ≤ 2*r/h ∨ u/2 ≤ ‖V t‖)) :
    volume {t ∈ Icc a b | ‖X t‖ ≤ r} ≤ ∑ u∈U,
      if ∃ t∈Icc a b, ‖X t‖ ≤ r ∧ ‖V t‖ ≤ u then ENNReal.ofReal (16*r/u) else 0 := by
  let G := {t ∈ Icc a b | ‖X t‖ ≤ r}
  change volume G ≤ _
  by_cases hG : G.Nonempty
  · obtain ⟨t,ht,hxt⟩ := hG
    obtain ⟨u,hu,hrw,hvt,hcases⟩ := hcover t ht hxt
    have hpos := hU u hu
    have he : (if ∃ t∈Icc a b, ‖X t‖ ≤ r ∧ ‖V t‖ ≤ u
        then ENNReal.ofReal (16*r/u) else 0) = ENNReal.ofReal (16*r/u) :=
      if_pos ⟨t,ht,hxt,hvt⟩
    have hb : volume G ≤ ENNReal.ofReal (16*r/u) := by
      rcases hcases with hsmallv | hlarge
      · refine (measure_mono (show G ⊆ Icc a b from fun _ hx => hx.1)).trans ?_
        rw [Real.volume_Icc]
        apply ENNReal.ofReal_le_ofReal
        have h' := (le_div_iff₀ hh).mp hsmallv
        apply (le_div_iff₀ hpos).mpr
        nlinarith [mul_le_mul_of_nonneg_right hlen hpos.le]
      · exact signed_tube_dwell X V A a b t h r u C ht hlen hh.le hr.le hpos hrw hC hsmall
          hX hV hA hxt ⟨hlarge,hvt⟩
    exact hb.trans (he ▸ Finset.single_le_sum (f := fun u => if ∃ t∈Icc a b,
      ‖X t‖ ≤ r ∧ ‖V t‖ ≤ u then ENNReal.ofReal (16*r/u) else 0) (fun _ _ => zero_le) hu)
  · rw [Set.not_nonempty_iff_eq_empty.mp hG,measure_empty]
    exact zero_le

end ChaosF.S7
