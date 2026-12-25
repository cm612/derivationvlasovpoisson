module

public import ChaosF.Section9.Proofs.LngBCompareLongInside
public import ChaosF.Section9.Proofs.LngBCompareFarCap
public import ChaosF.Section9.Proofs.LngBCompareExterior

/-! # The pair sum of one block after removing selected labels -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc Block Entries)
open S9 Set MeasureTheory Classical

variable {N : ℕ}

noncomputable def lngB_compare_cost (E : Env) (Z : Config N) (d : ℝ)
    (g : Fin N → Finset (Fin N)) (A B : Finset (Fin N)) : ℝ :=
  ∑ i ∈ A \ B, (2 * lngB_compare_inside E Z (g i) + A.card * (charge N * (d ^ 2)⁻¹))

lemma lngB_compare_cost_cont (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ) (Z : ℝ → Config N)
    (hz : E.Solution Z) (d : ℝ) (g : Fin N → Finset (Fin N)) (A B : Finset (Fin N)) :
    Continuous (fun u => lngB_compare_cost E (Z u) d g A B) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (lngB_compare_inside_cont hN E hζ Z hz (g i))).add continuous_const

theorem lngB_compare_cost_split (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : Config N) (d : ℝ) (hd : 0 < d) (g : Fin N → Finset (Fin N))
    (hg : ∀ i, i ∈ g i) (A B : Finset (Fin N)) :
    (∑ i ∈ A \ B, ∑ j ∈ A, Fω E Z i j) ≤
      lngB_compare_cost E Z d g A B + ∑ i ∈ A \ B, lngB_compare_near E Z d g i := by
  unfold lngB_compare_cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_right_comm]
  exact lngB_compare_split_row hN E hζ Z d hd g A i (hg i)

lemma lngB_compare_cost_int (E : Env) (Z : ℝ → Config N) (d : ℝ) (g : Fin N → Finset (Fin N))
    (A B : Finset (Fin N)) (a b C M : ℝ) (hab : a ≤ b) (hh : b - a ≤ scBigH N)
    (hM : 0 ≤ M) (hcard : (A.card : ℝ) ≤ C)
    (hcap : (A.card : ℝ) * (charge N * (d ^ 2)⁻¹) ≤ M)
    (hi : ∀ i, ContinuousOn (fun u => lngB_compare_inside E (Z u) (g i)) (Icc a b))
    (hb : ∀ i ∈ A \ B, (∫ u in a..b, lngB_compare_inside E (Z u) (g i)) ≤ M * scBigH N) :
    (∫ u in a..b, lngB_compare_cost E (Z u) d g A B) ≤ 3 * C * M * scBigH N := by
  let W := (A.card : ℝ) * (charge N * (d ^ 2)⁻¹)
  let F := fun (i : Fin N) u => 2 * lngB_compare_inside E (Z u) (g i) + W
  have hint (i : Fin N) : IntervalIntegrable (F i) volume a b :=
    ((continuousOn_const.mul (hi i)).add continuousOn_const).intervalIntegrable_of_Icc hab
  have hcost (i : Fin N) (h : i ∈ A \ B) : (∫ u in a..b, F i u) ≤ 3 * (M * scBigH N) := by
    have hc : IntervalIntegrable (fun u => 2 * lngB_compare_inside E (Z u) (g i)) volume a b :=
      (continuousOn_const.mul (hi i)).intervalIntegrable_of_Icc hab
    unfold F
    rw [intervalIntegral.integral_add hc intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have hW : (b - a) * W ≤ scBigH N * M :=
      (mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hab)).trans (mul_le_mul_of_nonneg_right hh hM)
    linarith [hb i h]
  have hc : ((A \ B).card : ℝ) ≤ C :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hcard
  have hh' : 0 ≤ scBigH N := (sub_nonneg.mpr hab).trans hh
  change (∫ u in a..b, ∑ i ∈ A \ B, F i u) ≤ _
  rw [intervalIntegral.integral_finsetSum (f := F) (fun i _ => hint i)]
  calc
    _ ≤ ∑ _i ∈ A \ B, 3 * (M * scBigH N) := Finset.sum_le_sum hcost
    _ = ((A \ B).card : ℝ) * (3 * (M * scBigH N)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C * (3 * (M * scBigH N)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
