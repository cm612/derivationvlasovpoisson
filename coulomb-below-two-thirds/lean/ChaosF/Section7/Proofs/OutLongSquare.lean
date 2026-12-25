module

public import ChaosF.Section7.Proofs.OutLongCompare
public import ChaosF.Section4.Proofs.SquareEstimate

/-! # The square estimate on a longer step -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The exterior displacement estimates give the relative error input of
the square estimate, with a threshold uniform on both longer scales. -/
theorem out_long_square (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ)
    (c₀ A : ℝ) (hc₀ : 0 < c₀) (hA : 0 < A) (mA : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
        I.P ≤ Cl * logScale N ^ ml * pPlus I.h N →
        ∀ Z : ℝ → Config N, E.Solution Z →
        let δ := (N : ℝ) ^ (-c₀) * I.d
        ∀ S : Finset (Fin N), I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S →
          ∀ back, I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) →
          ExteriorImpulseBounds (Cl * logScale N ^ ml) I.h I.d (I.from' back) (I.to' back)
            (fun u i => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) Finset.univ i) →
          (∀ i ∈ S, ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤
            A * logScale N ^ mA * (I.h ^ 2 * (I.h + a0 I.d N))) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            S7.Small E I back (Z (I.from' back) i) (Z (I.from' back) j) →
            ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤
              powScale (-40) N * I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)) →
          ∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧
            ∑ i ∈ S, s i ^ 2 ≤ C * logScale N ^ m * I.h := by
  obtain ⟨N₁, hcompare⟩ := out_long_compare χ hχ T pad Cf cf Cl ml m₁ c₀ A hc₀ hA mA
  obtain ⟨C, hC, m, N₂, hsquare⟩ := square_estimate_proof χ hχ T pad Cf cf Cl ml m₁
  obtain ⟨N₃, hδsmall⟩ := cap_small_power c₀ (1 / 8) hc₀ (by norm_num)
  have hc : 0 < min (c₀ / 2) eta := lt_min (half_pos hc₀) (by norm_num [eta])
  obtain ⟨N₄, hhalf⟩ := cap_small_power (min (c₀ / 2) eta) (1 / 2) hc (by norm_num)
  refine ⟨C, hC, m, max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro E hE hET N hN hN2 I hI hd1 ht hP Z hZ δ S hlist back hprice hext hdisp hpair
  obtain ⟨_, _, hd, _, _⟩ := miss_step_scales I hN2 hI
  have hδ : δ ≤ I.d / 8 := by
    change (N : ℝ) ^ (-c₀) * I.d ≤ I.d / 8
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right (hδsmall N (by omega)) hd.le
  have hrel := hcompare E hE hET N (by omega) hN2 I hI hd1 ht Z hZ S hlist back hprice hdisp hpair
  refine hsquare E hE hET N (by omega) hN2 I hI ht hP Z hZ δ S hδ hlist back hprice hext ?_
  intro i hi j hj hij _ u hu
  have hρ : 0 ≤ max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ :=
    (norm_nonneg _).trans (le_max_right _ _)
  refine (hrel i hi j hj hij u hu).trans ?_
  simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using
    mul_le_mul_of_nonneg_right (hhalf N (by omega)) hρ

end ChaosF.Proofs
