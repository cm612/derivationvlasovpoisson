module

public import RieszChaos.ProofsB.SignCore.SgeWeightLabel

/-! # Small row sums for the undirected label weights -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace RieszChaos.ProofsB

open G

/-- The one-row good event, written using the primitive row predicate. -/
abbrev SgeRowsGood (C α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ)
    (Z : Config N) : Prop :=
  ∀ (j : Fin 2) (i j₁ j₂ : Fin N), PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z

private theorem sge_one_row_link_sum {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {C : ℝ} {Z : Config N} (hgood : SgeRowsGood C α T f χ row flow s N Z)
    (i : Fin N) :
    ∑ l ∈ predictionOmitIndex i i i, linkWeight row N flow.Φ s Z i l ≤
      C * (predictionTarget row N 0 + predictionTarget row N 1 / linkD row N +
        linkD row N * predictionTarget row N 0) := by
  have hc := hgood 0 i i i
  have hf := hgood 1 i i i
  have hc' := predictionHSum_coarse_le hN hc
  have hf' := predictionHSum_fine_le hN hf
  have hD : 0 < linkD row N := linkD_pos row hN
  have hcard : ∑ l ∈ predictionOmitIndex i i i,
        linkWeight row N flow.Φ s Z i l =
      predictionHSum row N (signB row N) flow.Φ s i i i Z +
        predictionHSum row N (signBPrime row N) flow.Φ s i i i Z / linkD row N +
        linkD row N * predictionHSum row N (signB row N) flow.Φ s i i i Z := by
    simp [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
      linkWeight, linkH, linkHPrime, predictionHSum]
  rw [hcard]
  have hdiv : predictionHSum row N (signBPrime row N) flow.Φ s i i i Z / linkD row N ≤
      (C * predictionTarget row N 1) / linkD row N :=
    div_le_div_of_nonneg_right hf' hD.le
  have hmul : linkD row N * predictionHSum row N (signB row N) flow.Φ s i i i Z ≤
      linkD row N * (C * predictionTarget row N 0) :=
    mul_le_mul_of_nonneg_left hc' hD.le
  calc predictionHSum row N (signB row N) flow.Φ s i i i Z +
        predictionHSum row N (signBPrime row N) flow.Φ s i i i Z / linkD row N +
        linkD row N * predictionHSum row N (signB row N) flow.Φ s i i i Z
      ≤ C * predictionTarget row N 0 + (C * predictionTarget row N 1) / linkD row N +
          linkD row N * (C * predictionTarget row N 0) := by
        exact add_le_add (add_le_add hc' hdiv) hmul
    _ = C * (predictionTarget row N 0 + predictionTarget row N 1 / linkD row N +
          linkD row N * predictionTarget row N 0) := by ring

private theorem sge_scale_link_row (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    predictionTarget row N 0 + predictionTarget row N 1 / linkD row N +
      linkD row N * predictionTarget row N 0 ≤ 3 * (N : ℝ) ^ (-predictionKappa) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have ha : -predictionA0 row + predictionKappa ≤ -predictionKappa := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have hb : predictionA1 row + 2 * predictionKappa + (-predictionA0 row + predictionKappa)
      ≤ -predictionKappa := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionA1, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  simp only [predictionTarget, linkD, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    ← Real.rpow_sub hp, ← Real.rpow_add hp,
    show predictionA1 row + predictionKappa - (predictionA1 row + 2 * predictionKappa) =
      -predictionKappa by ring]
  have h0 := Real.rpow_le_rpow_of_exponent_le hn ha
  have h1 := Real.rpow_le_rpow_of_exponent_le hn hb
  linarith

theorem sge_label_row_decay {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} (hrow : IsSignScaleRow row)
    {κ' : ℝ} (hκ : κ' < predictionKappa) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, ∀ Z : Config N,
      SgeRowsGood C α T f χ row flow s N Z → ∀ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, sgeLabelWeight κ' row N flow.Φ s Z s(i,j) ≤
        (N : ℝ) ^ (-(predictionKappa - κ') / 2) / 3 := by
  let c := (predictionKappa - κ') / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => 9 * C * (N : ℝ) ^ (-c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (9 * C)
  have hev := hlim'.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 1, hev] with N hN hsmall s Z hgood i
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : predictionOmitIndex i i i = Finset.univ.erase i := by
    ext j
    simp
  have hsum := sge_one_row_link_sum hN hgood i
  rw [hs] at hsum
  have heq : ∑ j ∈ Finset.univ.erase i, sgeLabelWeight κ' row N flow.Φ s Z s(i,j) =
      (N : ℝ) ^ κ' * ∑ j ∈ Finset.univ.erase i, linkWeight row N flow.Φ s Z i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [sge_labelWeight_apply, ite_eq_right (Finset.mem_erase.mp hj).1.symm]
  rw [heq]
  have hpow : (N : ℝ) ^ κ' * (C * (3 * (N : ℝ) ^ (-predictionKappa))) =
      (3 * C) * (N : ℝ) ^ (-c) * (N : ℝ) ^ (-c) := by
    calc
      _ = (3 * C) * ((N : ℝ) ^ κ' * (N : ℝ) ^ (-predictionKappa)) := by ring
      _ = (3 * C) * ((N : ℝ) ^ (-c) * (N : ℝ) ^ (-c)) := by
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
        congr 2
        dsimp [c]
        ring
      _ = _ := by ring
  have hsmall' : (3 * C) * (N : ℝ) ^ (-c) ≤ 1 / 3 := by
    change 9 * C * (N : ℝ) ^ (-c) < 1 at hsmall
    linarith
  rw [neg_div]
  change _ ≤ (N : ℝ) ^ (-c) / 3
  calc
    _ ≤ (N : ℝ) ^ κ' * (C * (3 * (N : ℝ) ^ (-predictionKappa))) :=
      mul_le_mul_of_nonneg_left (hsum.trans
        (mul_le_mul_of_nonneg_left (sge_scale_link_row row hrow hN) hC))
        (Real.rpow_nonneg hNp.le _)
    _ = _ := hpow
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsmall' (Real.rpow_nonneg hNp.le _)).trans_eq (by ring)

#print axioms sge_one_row_link_sum
#print axioms sge_scale_link_row
#print axioms sge_label_row_decay

end RieszChaos.ProofsB
