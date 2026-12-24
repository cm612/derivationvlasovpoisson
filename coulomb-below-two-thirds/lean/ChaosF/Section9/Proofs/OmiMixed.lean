module

public import ChaosF.Section9.Proofs.OmiMixedSplit
public import ChaosF.Section9.Proofs.OmiCrossCost
public import ChaosF.Section9.Proofs.OmiMixedScales

/-! # Part F, Section 9: the mixed impulse on one block (L11220–11234) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eb eUm ehs)
open MeasureTheory Set Classical

theorem omi_mixed_pairs (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z → ∀ te ∈ Icc 0 T, ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen T N) te, (∫ u in (startOf (blockLen T N) l)..(endOf (blockLen T N) te l), ∑ i ∈ R.U E Z te l,
        ∑ i' ∈ Finset.univ.filter (fun i' => i' ∉ R.U E Z te l ∧ ‖(Z u i).1 - (Z u i').1‖ ≤ min (scd N) (sc eb N)), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N) := by
  obtain ⟨c, hc, N₀, hbudget⟩ := omi_mixed_budget r hr
  refine ⟨c, hc, N₀, ?_⟩
  intro E hE hT N hN₀ hN Z _ te _ R hR l hl
  subst T
  let D := R.block E Z te l
  let H := R.H l
  let U := R.U E Z te l
  obtain ⟨hReady, hH, hcard, hY, hreg⟩ := hR l hl
  have hD : D.Physical E.T pad E.f := hReady.physical
  have htf : D.tf ≤ scBigH N := omi_block_tf hE.data.T_pos hN te l
  let M := r.C * logScale N ^ r.m * (charge N / D.ε) *
    (1 / sc eUm N + scBigH N / sc ehs N)
  have hnr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < D.ε := Real.rpow_pos_of_pos hnr _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hlog : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hU : 0 < sc eUm N := Real.rpow_pos_of_pos hnr _
  have hhs : 0 < sc ehs N := Real.rpow_pos_of_pos hnr _
  have hbig : 0 < scBigH N := Real.rpow_pos_of_pos hnr _
  have hC := hr.2.2.1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcross : (∑ i ∈ U, H.crossI D 0 (min D.tf (H.entry D i)) i) ≤ R.k * M := by
    calc
      _ ≤ ∑ _i ∈ U, M :=
        Finset.sum_le_sum fun i _ => omi_cross_cost hN D hD H hH hC hreg htf i
      _ = (U.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM
  have hdisp := hreg.displaced D.tf ⟨hD.range.1, le_rfl⟩
  have hk : 0 ≤ R.k := (Real.rpow_nonneg hnr.le _).trans hReady.k_low
  have hcost := hbudget N hN₀ hN E.β hE.beta R.k (H.Y D D.tf) hk hReady.k_up hY
  let a := startOf (blockLen E.T N) l
  let b := endOf (blockLen E.T N) te l
  let F := fun u => ∑ i ∈ U, ∑ j ∈ Finset.univ.filter
    (fun j => j ∉ U ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ min (scd N) (sc eb N)),
      charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖
  change (∫ u in a..b, F u) ≤ _
  have hshift : (∫ u in (0 : ℝ)..D.tf, ∑ i ∈ U, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ U ∧ D.r u i j ≤ min (scd N) (sc eb N)), D.F u i j) = ∫ u in a..b, F u := by
    change (∫ u in (0 : ℝ)..(b - a), F (a + u)) = ∫ u in a..b, F u
    rw [intervalIntegral.integral_comp_add_left, add_zero, show a + (b - a) = b by ring]
  rw [← hshift]
  calc
    _ ≤ H.Y D D.tf + H.displacedImpulse D D.tf +
        ∑ i ∈ U, H.crossI D 0 (min D.tf (H.entry D i)) i :=
      omi_mixed_split hN D hD H hH
    _ ≤ H.Y D D.tf + r.C * H.Y D D.tf + R.k * M :=
      add_le_add (add_le_add le_rfl hdisp) hcross
    _ = (1 + r.C) * H.Y D D.tf + R.k * M := by ring
    _ ≤ _ := hcost

#print axioms omi_mixed_pairs

end ChaosF.Proofs
