module

public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- A single (un-centred) source in the two components of the coarse
forward impulse. -/
noncomputable def signedPairImpulse (F : Pred) {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (z z' : Phase) : Phase :=
  let K := fun u => charge N • outForce χ F.E.ζ (F.E.ε N) (rr L)
    ((F.E.φ u L.I.a z).1-(F.E.φ u L.I.a z').1)
  (∫ u in L.I.a..L.I.b, ((L.I.b-u)/L.I.h) • K u, ∫ u in L.I.a..L.I.b, K u)

theorem signed_pair_impulse_domination (F : Pred) {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (z z' : Phase) (hab : L.I.a ≤ L.I.b)
    (hh : 0 < L.I.h) (hlen : L.I.b-L.I.a ≤ L.I.h)
    (G : ℝ → ℝ) (hG : IntervalIntegrable G volume L.I.a L.I.b)
    (hG0 : ∀ u ∈ Icc L.I.a L.I.b, 0 ≤ G u)
    (hforce : ∀ u ∈ Icc L.I.a L.I.b,
      ‖charge N • outForce χ F.E.ζ (F.E.ε N) (rr L)
        ((F.E.φ u L.I.a z).1-(F.E.φ u L.I.a z').1)‖ ≤ G u) :
    ‖signedPairImpulse F L χ z z'‖ ≤ ∫ u in L.I.a..L.I.b, G u := by
  let K := fun u => charge N • outForce χ F.E.ζ (F.E.ε N) (rr L)
    ((F.E.φ u L.I.a z).1-(F.E.φ u L.I.a z').1)
  let w := fun u => (L.I.b-u)/L.I.h
  have hGpos : 0 ≤ ∫ u in L.I.a..L.I.b, G u :=
    intervalIntegral.integral_nonneg hab hG0
  have hsub : uIoc L.I.a L.I.b ⊆ Icc L.I.a L.I.b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  change ‖((∫ u in L.I.a..L.I.b, w u • K u), ∫ u in L.I.a..L.I.b, K u)‖ ≤ _
  rw [norm_prod_le_iff]
  constructor
  · have hdom : ∀ u ∈ uIoc L.I.a L.I.b, ‖w u • K u‖ ≤ G u := by
      intro u hu
      have h'u := hsub hu
      have hw0 : 0 ≤ w u := div_nonneg (sub_nonneg.mpr h'u.2) hh.le
      have hw1 : w u ≤ 1 := (div_le_one hh).mpr (by linarith [h'u.1])
      rw [norm_smul,Real.norm_of_nonneg hw0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans (hforce u h'u)
    simpa only [abs_of_nonneg hGpos] using intervalIntegral.norm_integral_le_abs_of_norm_le
      (Filter.Eventually.of_forall hdom |> fun hp =>
        (ae_restrict_iff' measurableSet_uIoc).mpr hp) hG
  · have hdom : ∀ u ∈ uIoc L.I.a L.I.b, ‖K u‖ ≤ G u := fun u hu => hforce u (hsub hu)
    simpa only [abs_of_nonneg hGpos] using intervalIntegral.norm_integral_le_abs_of_norm_le
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall hdom)) hG

end ChaosF.S7
