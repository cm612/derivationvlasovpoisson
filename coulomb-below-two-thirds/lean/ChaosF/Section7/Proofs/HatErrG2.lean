module

public import ChaosF.Section7.Proofs.HatErrG1

/-! # hat_error glue (G2): triangle inequalities through the coarse array, shift and matrix sums -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

theorem hte_g_scRf_nonneg (N : ℕ) : 0 ≤ scRf N := hte_powScale_nonneg (-501919) N

/-- The pair force of the physical array against the coarse array `Zt`, through the array `Za` at `a`. -/
theorem hte_g_pair_tri {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ) {pad Cf cf : ℝ} (hχ : RadialCutoff χ)
    (hE : F.E.Good pad Cf cf) (hI : L.I.InTime F.E.T) (hε : 0 < F.E.ε N) (hrr : 0 < rr L) (s : ℝ)
    (hs : s ∈ Icc L.I.a L.I.b) (Zs Za Zt : Config N) (i l : Fin N) :
    ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zs i l u).1 -
        outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1‖ ≤
      (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zs i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Za i l u).1‖) +
      ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Za i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zt i l u).1‖ := by
  have hab : L.I.a ≤ L.I.b := hI.order
  have ha : L.I.a ∈ Icc L.I.a L.I.b := ⟨le_rfl, hab⟩
  exact hte_g_tri L.I.a L.I.b (charge N) hab (hte_charge_nonneg N) _ _ _
    (hte_g_out χ hχ hE L hI hε hrr s hs Zs i l) (hte_g_out χ hχ hE L hI hε hrr L.I.a ha Za i l)
    (hte_g_out χ hχ hE L hI hε hrr L.I.a ha Zt i l)

/-- The field difference of the physical array against the coarse array `Zt`, through the array `Za` at `a`. -/
theorem hte_g_E_tri {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ) {pad Cf cf : ℝ}
    (hE : F.E.Good pad Cf cf) (hI : L.I.InTime F.E.T) (s : ℝ) (hs : s ∈ Icc L.I.a L.I.b)
    (Zs Za Zt : Config N) (i : Fin N) :
    ∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path s Zs i u).1 - ChaosF.E F.E.f u (F.path L.I.a Zt i u).1‖ ≤
      (∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path s Zs i u).1 - ChaosF.E F.E.f u (F.path L.I.a Za i u).1‖) +
      ∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path L.I.a Za i u).1 - ChaosF.E F.E.f u (F.path L.I.a Zt i u).1‖ := by
  have hab : L.I.a ≤ L.I.b := hI.order
  have ha : L.I.a ∈ Icc L.I.a L.I.b := ⟨le_rfl, hab⟩
  have h := hte_g_tri L.I.a L.I.b 1 hab zero_le_one _ _ _ (hte_g_field hE L.I hI s hs (Zs i))
    (hte_g_field hE L.I hI L.I.a ha (Za i)) (hte_g_field hE L.I hI L.I.a ha (Zt i))
  simp only [one_mul] at h
  exact h

/-- The shift part over a sub-list of `univ.erase i` is at most `Drow`. -/
theorem hte_g_drow_sub {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Zc : Config N) (i : Fin N)
    (T : Finset (Fin N)) (hT : T ⊆ Finset.univ.erase i) (hrr0 : 0 ≤ rr L) (hab : L.I.a ≤ L.I.b) :
    ∑ l ∈ T, scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(F.rel (L.I.from' back) Zc i l u).1‖) ^ 3)⁻¹ ≤
      Drow F L back Zc i := by
  unfold Drow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg hT fun l _ _ => ?_
  refine mul_nonneg (mul_nonneg (hte_g_scRf_nonneg N) (hte_charge_nonneg N))
    (intervalIntegral.integral_nonneg hab fun u _ => inv_nonneg.2 (pow_nonneg ?_ 3))
  have := norm_nonneg (F.rel (L.I.from' back) Zc i l u).1
  linarith

/-- `h² dvv_i` is at most the step matrix term. -/
theorem hte_g_matT_ge {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (bk : Bool) (Zc : Config N)
    (S₀ : Finset (Fin N)) (i : Fin N) (hh : 0 < L.I.h) (hab : L.I.a ≤ L.I.b) :
    L.I.h ^ 2 * dvv F L Z i ≤ matT F L bk Zc (rr L) S₀ (dvv F L Z) i ∧
      0 ≤ matT F L bk Zc (rr L) S₀ (dvv F L Z) i := by
  have hX : 0 ≤ ∑ l ∈ S₀.erase i, L.I.Bker F.E bk (rr L) (Zc i) (Zc l) * (dvv F L Z i + dvv F L Z l) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hte_Bker_nonneg F L bk _ _ _ hh.le hab)
      (add_nonneg (hte_dvv_nonneg F L Z i) (hte_dvv_nonneg F L Z l))
  have hm : L.I.h ^ 2 * dvv F L Z i ≤ matT F L bk Zc (rr L) S₀ (dvv F L Z) i := by
    unfold matT
    rw [mul_add]
    linarith [mul_nonneg (sq_nonneg L.I.h) hX]
  exact ⟨hm, le_trans (mul_nonneg (sq_nonneg _) (hte_dvv_nonneg F L Z i)) hm⟩

/-- The sum over the list of the pair terms with the Bker weights is at most `matT`. -/
theorem hte_g_matT_sum {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (bk : Bool) (Zc : Config N)
    (S₀ : Finset (Fin N)) (i : Fin N) (K : ℝ) (hK : 0 ≤ K) :
    K * ∑ l ∈ S₀.erase i, L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) * L.I.Bker F.E bk (rr L) (Zc i) (Zc l) ≤
      K * matT F L bk Zc (rr L) S₀ (dvv F L Z) i := by
  apply mul_le_mul_of_nonneg_left _ hK
  unfold matT
  have e : ∑ l ∈ S₀.erase i, L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) * L.I.Bker F.E bk (rr L) (Zc i) (Zc l) =
      L.I.h ^ 2 * ∑ l ∈ S₀.erase i, L.I.Bker F.E bk (rr L) (Zc i) (Zc l) * (dvv F L Z i + dvv F L Z l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  have := mul_nonneg (sq_nonneg L.I.h) (hte_dvv_nonneg F L Z i)
  linarith

end S7

end ChaosF
