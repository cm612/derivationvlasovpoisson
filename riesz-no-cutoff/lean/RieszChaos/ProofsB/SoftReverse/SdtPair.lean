module

public import RieszChaos.ProofsB.SoftReverse.SdtAbs
public import RieszChaos.ProofsB.SoftReverse.SdtVisit3
public import RieszChaos.ProofsB.SoftReverse.SdtMeas

/-! # The two-time pair bound (prefix `sdt_`)

`∫ E_p(X_s) E_q(X_r) dμ(z') ≤ C' (d + |r-s|)^{-(p+q-3)}` for `p, q < 3 < p + q`, `μ = vlasovMeasure g 0`,
from the abstract dyadic lemma `sdt_abstract` and the visit bound `sdt_visit`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

theorem sdt_pair (p q : ℝ) (hp0 : 0 < p) (hp3 : p < 3) (hq0 : 0 < q) (hq3 : q < 3)
    (hpq : 3 < p + q) (C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
      ∀ s ∈ softTimeInterval T, ∀ r ∈ softTimeInterval T, ∀ z : Phase,
        Integrable (fun z' : Phase => sdyE p d (sdyX Φ s z z') * sdyE q d (sdyX Φ r z z'))
            (vlasovMeasure g 0) ∧
          ∫ z', sdyE p d (sdyX Φ s z z') * sdyE q d (sdyX Φ r z z') ∂(vlasovMeasure g 0)
            ≤ C' * (d + |r - s|) ^ (-(p + q - 3)) := by
  obtain ⟨V, hV0, hV⟩ := sdt_visit C
  obtain ⟨Ca, hCa0, hCa⟩ := sdt_abstract p q hp0 hp3 hq0 hq3 hpq V hV0
  refine ⟨Ca, hCa0, ?_⟩
  intro d T χ g Φ hD s hs r hr z
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have hT1 : T ≤ 1 := by
    nlinarith [hD.T_small, hD.C_one, hD.T_pos, mul_nonneg (sub_nonneg.mpr hD.C_one) hD.T_pos.le]
  have hh1 : |r - s| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hr.1, hr.2, hs.1, hs.2], by linarith [hr.1, hr.2, hs.1, hs.2]⟩
  refine hCa (vlasovMeasure g 0) (fun z' => sdyX Φ s z z') (fun z' => sdyX Φ r z z') ?_ ?_
    d |r - s| hD.d_pos hD.d_le (abs_nonneg _) hh1 ?_ ?_
  · exact (sdt_sdyX_continuous_right hD.frame hs z).measurable
  · exact (sdt_sdyX_continuous_right hD.frame hr z).measurable
  · intro a b ha hb
    exact (hV d T χ g Φ hD s hs r hr z a b ha hb).1
  · intro hpos a b ha hb
    have hsr : s ≠ r := fun e => by
      rw [e, sub_self, abs_zero] at hpos
      exact lt_irrefl _ hpos
    exact (hV d T χ g Φ hD s hs r hr z a b ha hb).2 hsr

end RieszChaos.ProofsB
