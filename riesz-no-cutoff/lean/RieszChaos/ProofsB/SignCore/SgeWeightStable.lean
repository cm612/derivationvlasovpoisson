module

public import RieszChaos.ProofsB.SignCore.SgeWeightRow
public import RieszChaos.ProofsB.SignCore.SgeWeightSharp
public import RieszChaos.ProofsB.SignCore.SgeWeightForceRow
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivExplicit

/-! # Stability from the strict good event to the good event -/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace RieszChaos.ProofsB

private theorem sge_time_sq_le_target (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (j : Fin 2) : (signH row N)^2 ≤ predictionTarget row N j := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  rw [signH, lengthScale, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  fin_cases j <;> simp only [predictionTarget, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] <;>
    apply Real.rpow_le_rpow_of_exponent_le hn <;>
    rcases hrow with rfl | rfl <;>
    norm_num [predictionA0, predictionA1, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]

/-- All omitted rows remain good in a fixed scaled neighbourhood of the
strict good set. The constants are uniform in the size and in the offsets. -/
theorem sge_good_row_near {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ Z W : Config N,
      SgeRowsGood (1/2) α T f χ row flow s N Z →
      (∀ i, ‖scalePhase (signBPrime row N) (signH row N) (W i - Z i)‖ ≤ δ) →
      SgeRowsGood 1 α T f χ row flow s N W := by
  obtain ⟨C, hC, hC'⟩ := sge_scaledFlow_lipschitz hf flow
  obtain ⟨L, hL, hLip⟩ := sge_field_lip_pos hf
  let A := forceOrderOneMajorant α χ hχ row
  have hd : (row.d : ℝ) < 1 := by linarith [hα.1]
  have hA : 0 ≤ A := forceOrderOneMajorant_nonneg hα hχ row hd
  have hp := predictionP_pos_s1 hd
  let ε := min (1 / (9 * (predictionP row + 1))) (min (1 / (36 * (A+1))) (1 / (8 * (L+1))))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let δ := ε / (2*C)
  have hδε : 2 * C * δ = ε := by dsimp [δ]; field_simp
  have he1 : ε * (predictionP row + 1) ≤ 1/9 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
    field_simp
  have he2 : 9 * A * ε ≤ 1/4 := by
    have hx : ε ≤ 1 / (36*(A+1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 36*(A+1))).1 hx
    nlinarith
  have he3 : L * ε ≤ 1/8 := by
    have hx : ε ≤ 1 / (8*(L+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 8*(L+1))).1 hx
    nlinarith
  refine ⟨δ, by dsimp [δ]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN s hs Z W hgood hc j i j₁ j₂ u hu
  let b := signBPrime row N
  let h := signH row N
  let l := predictionRadii row N j
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos' row hN
  have hh1 : h ≤ 1 := signH_le_one'' row hrow hN
  have hsc := signBPrime_le_signB_le_signH row hrow hN
  have hlr : IsS2Radius row N l := by
    fin_cases j
    · exact Or.inl (predictionRadii_zero row N)
    · exact Or.inr (predictionRadii_one row N)
  have hl : 0 < l := hlr.elim (fun e => e.symm ▸ signB_pos' row hN) (fun e => e.symm ▸ hb)
  have hbl : b ≤ l := hlr.elim (fun e => e.symm ▸ hsc.1) (fun e => e.symm ▸ le_rfl)
  have hlh : l ≤ h := hlr.elim (fun e => e.symm ▸ hsc.2) (fun e => e.symm ▸ hsc.1.trans hsc.2)
  let S := scalePhase b h
  have hind (v : ℝ) (hv : v ∈ Icc 0 h) (a : Fin N) :
      ‖S (independentRel flow.Φ s v (W a) (Z a))‖ ≤ C * δ :=
    (hC' s hs b h hb hh hh1 v hv (W a) (Z a)).trans (mul_le_mul_of_nonneg_left (hc a) hC.le)
  have hrel (a v) (hv : v ∈ Icc 0 h) :
      ‖S (independentRel flow.Φ s v (W i) (W a)) - S (independentRel flow.Φ s v (Z i) (Z a))‖ ≤ ε := by
    have he : S (independentRel flow.Φ s v (W i) (W a)) -
        S (independentRel flow.Φ s v (Z i) (Z a)) =
        S (independentRel flow.Φ s v (W i) (Z i)) -
          S (independentRel flow.Φ s v (W a) (Z a)) := by
      simp only [S, independentRel, scalePhase_sub]
      abel
    rw [he, ← hδε]
    exact (norm_sub_le _ _).trans ((add_le_add (hind v hv i) (hind v hv a)).trans_eq (by ring))
  have hpos (v) (hv : v ∈ Icc 0 h) :
      ‖position (independentRel flow.Φ s v (W i) (Z i))‖ ≤ b * ε := by
    have h' := hind v hv i
    have hsmall : C * δ ≤ ε := by nlinarith [show 0 ≤ C * δ by dsimp [δ]; positivity]
    dsimp only [S] at h'
    rw [norm_scalePhase_eq hb hh] at h'
    exact ((div_le_iff₀ hb).1 ((le_max_left _ _).trans (h'.trans hsmall))).trans_eq (mul_comm _ _)
  have hε₂ : b * ε * (predictionP row + 1) ≤ l / 2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he1 hb.le).trans (by linarith)
  let hQ := orderOneForceDerivInput hα hχ row hrow hd hdα hN hl hlh
  have hQA : hQ.C 1 = A := orderOneForceDerivInput_C_one hα hχ row hrow hd hdα hN hl hlh
  have Hmove : predictionHSum row N l flow.Φ s i j₁ j₂ W ≤
      (3/2) * predictionHSum row N l flow.Φ s i j₁ j₂ Z := by
    rw [predictionHSum, predictionHSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => sge_link_H_sharp hf flow row hrow hN hs hlr Z W i a he1 (hrel a)
  have Fmove := sge_force_row_move hα hχ hf flow row hrow hd hN hs hl hlh hbl hQ hL hLip Z W i j₁ j₂
    hε.le hε₂ hu hrel hpos
  rw [hQA] at Fmove
  let P V := predictionForceProcess α T χ f row flow s N l i j₁ j₂ u V
  let H := predictionHSum row N l flow.Φ s i j₁ j₂ Z
  have hH : 0 ≤ H := by
    unfold H predictionHSum predictionH
    exact Finset.sum_nonneg fun a _ => mul_nonneg (div_nonneg hh.le (Nat.cast_nonneg _))
      (intervalIntegral.integral_nonneg hh.le fun v _ => zero_le_one.trans (predictionM_ge_one row hN hl _ _))
  have hgood' : H + (h/l) * ‖P Z‖ ≤ (1/2) * predictionTarget row N j := hgood j i j₁ j₂ u hu
  have hf' : (h/l) * ‖P W‖ ≤ (h/l) * ‖P Z‖ + (1/4)*H + (1/8)*predictionTarget row N j := by
    have htri : ‖P W‖ ≤ ‖P Z‖ + ‖P W - P Z‖ := by
      calc
        _ = ‖P Z + (P W - P Z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    refine (mul_le_mul_of_nonneg_left htri (div_nonneg hh.le hl.le)).trans ?_
    rw [mul_add]
    have h1 := mul_le_mul_of_nonneg_right he2 hH
    have h2 := mul_le_mul he3 (sge_time_sq_le_target row hrow hN j) (by positivity) (by norm_num)
    change (h/l) * ‖P W - P Z‖ ≤ (9 * A * ε) * H + L * ε * h^2 at Fmove
    linarith
  change predictionHSum row N l flow.Φ s i j₁ j₂ W + (h/l) * ‖P W‖ ≤ _
  have hnF := mul_nonneg (div_nonneg hh.le hl.le) (norm_nonneg (P Z))
  linarith

#print axioms sge_time_sq_le_target
#print axioms sge_good_row_near

end RieszChaos.ProofsB
