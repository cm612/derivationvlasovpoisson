module

public import RieszChaos.ProofsB.S9.MicJDefs
public import RieszChaos.ProofsB.S9.MicJExpect
public import RieszChaos.Proofs.BeApplyCent
public import RieszChaos.Proofs.Centring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# S9: weighted expectation of `J^l`, definitions and helper lemmas

Definitions and helper lemmas for the weighted estimate of `eq:J`
(TeX 1590–1608): the weighted expectation, the two explicit shell inputs,
the Fubini reduction, and the splitting/integrability of the two
integrands of `J^l`.  The final assembly is in `MicJWeighted.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Weighted conditional expectation of `J^l` over the second mark. -/
noncomputable def predictionJWeightedExpectation (f : ℝ → Phase → ℝ) (α : ℝ) (C : ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) (ζ : Pos) : ℝ :=
  ∫ z' : Phase, predictionJAt C row N lval Φ s z z' *
    ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)

/-- The spatial-shell estimate for the first integrand of `J^l` (TeX 1590–1596):
the contribution of `u M^l_{ik} |K(x_k - ζ)|` integrated over the offset is
`O_*(N^η)`.

Its proof is the spatial-shell/weighted estimate of TeX 1590–1596: on a
shell of radius `c` in the relative position, `M^l` costs
`c^{-3+d}` and `eq:weighted` (`shl_M2_weighted`) gives
`C c^3 (c+u)^{-2+d}`, so the shell contributes
`C c^d (c+u)^{-2+d}`, summed dyadically from `c=lval` to `h_eff`; the
integral in `u` gives `O(h^{2d})` (and `O((log N)^2)` when `d=0`), both
absorbed by `N^η`. -/
structure MicJSpatialShellBound (α T : ℝ) (f : ℝ → Phase → ℝ)
    (flow : IndependentVlasovFlow α T f) : Prop where
  bound : ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (row : ScalesRow) (hrow : IsSignScaleRow row) (lval : ℝ),
        IsS2Radius row N lval → ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ z : Phase, ∀ ζ : Pos,
          ∫ u in (0 : ℝ)..(signH row N),
            u * (∫ z' : Phase,
              predictionM row N lval
                (position (independentRel flow.Φ s u z z'))
                (velocity (independentRel flow.Φ s u z z')) *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
            ≤ C * (N : ℝ) ^ η

/-- The velocity-shell estimate for the second integrand of `J^l`
(TeX 1596–1608): the contribution of
`1_{|Y|≤3B_l}/(ρ_l B_l^{2-d}) |K(x_k - ζ)|` integrated over the offset is
`O_*(N^η)`.

This is the explicit form of the coordinate-change input of TeX 1596–1608.
On a dyadic velocity shell `ρ_l(W) ∈ [U,2U]` (`0<U≤1/4`), with
`c = lval * U^{-predictionP}` (so `c ≍ B_l` and `c≤h`), the initial-to-offset
change of variables `(x_k(s), v_k(s+u))` has Jacobian `1+O(u²)`, and for
fixed final velocity `x_k(s) ↦ x_k(s+u)` is bi-Lipschitz by the variation
equations.  Hence
`E_k[1_{|Y|≤3B_l, U≤ρ_l<2U} |K(x_k-ζ)|] ≤ C c^{1+d} U^3`, while
`eq:weighted` gives the alternative bound `C c^3 (c+u)^{-2+d}`.  Dividing
by `U c^{2-d}` and integrating the minimum (splitting at
`u = c U^{-3/(2-d)}`) gives `C c^{2d} U^{(1-2d)/(2-d)}` per shell, which is
summable over dyadic `U`; the remaining `ρ_l ≥ 1/4` region is controlled by
`eq:weighted` alone.  This input concerns only the independent Vlasov flow
and does not assert the predicted-path regularity of S5. -/
structure MicJVelocityShellBound (α T : ℝ) (f : ℝ → Phase → ℝ)
    (flow : IndependentVlasovFlow α T f) : Prop where
  bound : ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (row : ScalesRow) (hrow : IsSignScaleRow row) (lval : ℝ),
        IsS2Radius row N lval → ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ z : Phase, ∀ ζ : Pos,
          ∫ u in (0 : ℝ)..(signH row N),
            (∫ z' : Phase,
              ((if ‖position (independentRel flow.Φ s u z z')‖ ≤
                    3 * predictionRadius row N lval
                      (velocity (independentRel flow.Φ s u z z'))
                  then (1 : ℝ) else 0) /
                (predictionRho row N lval
                    (velocity (independentRel flow.Φ s u z z')) *
                  predictionRadius row N lval
                    (velocity (independentRel flow.Φ s u z z')) ^
                    (2 - (row.d : ℝ)))) *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
            ≤ C * (N : ℝ) ^ η


/-- The coefficient multiplying `1_{|Y|≤3B_l}` in the second integrand of `J^l`. -/
noncomputable def predictionJCoeff (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) (u : ℝ) : ℝ :=
  let Y : Pos := position (independentRel Φ s u z₁ z₂)
  let W : Pos := velocity (independentRel Φ s u z₁ z₂)
  (if ‖Y‖ ≤ 3 * predictionRadius row N lval W then (1 : ℝ) else 0) /
    (predictionRho row N lval W *
      predictionRadius row N lval W ^ (2 - (row.d : ℝ)))

lemma predictionJBracket_eq_add (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) (u : ℝ) :
    predictionJBracket row N lval Φ s z₁ z₂ u =
      u * predictionM row N lval
          (position (independentRel Φ s u z₁ z₂))
          (velocity (independentRel Φ s u z₁ z₂)) +
        predictionJCoeff row N lval Φ s z₁ z₂ u := rfl

lemma predictionJCoeff_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (z₁ z₂ : Phase) (u : ℝ) :
    0 ≤ predictionJCoeff row N lval Φ s z₁ z₂ u := by
  dsimp only [predictionJCoeff]
  have hρpos := predictionRho_pos row N lval
    (velocity (independentRel Φ s u z₁ z₂)) (predictionTheta_pos row hN hl)
  have hBpos := predictionRadius_pos row hN hl
    (velocity (independentRel Φ s u z₁ z₂))
  have hpow : 0 < predictionRadius row N lval
      (velocity (independentRel Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) :=
    Real.rpow_pos_of_pos hBpos _
  have hnum : 0 ≤ (if ‖position (independentRel Φ s u z₁ z₂)‖ ≤
      3 * predictionRadius row N lval
        (velocity (independentRel Φ s u z₁ z₂))
      then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact div_nonneg hnum (by positivity)

lemma predictionJCoeff_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (z₁ z₂ : Phase) (u : ℝ) :
    predictionJCoeff row N lval Φ s z₁ z₂ u ≤
      1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ))) := by
  have hdrow : 0 ≤ (row.d : ℝ) ∧ (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨hd0, hd1⟩ := hdrow
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  dsimp only [predictionJCoeff]
  by_cases hY : ‖position (independentRel Φ s u z₁ z₂)‖ ≤
      3 * predictionRadius row N lval
        (velocity (independentRel Φ s u z₁ z₂))
  · rw [if_pos hY]
    have hρge : predictionTheta row N lval ≤
        predictionRho row N lval (velocity (independentRel Φ s u z₁ z₂)) :=
      predictionTheta_le_rho hd1 hN hl hlh _
    have hBge : lval ≤ predictionRadius row N lval
        (velocity (independentRel Φ s u z₁ z₂)) :=
      predictionRadius_ge_lval (row := row) hd1 hN hl hlh _
    have hρpos := predictionRho_pos row N lval
      (velocity (independentRel Φ s u z₁ z₂)) hθpos
    have hBpos := predictionRadius_pos row hN hl
      (velocity (independentRel Φ s u z₁ z₂))
    have hexp : 0 ≤ 2 - (row.d : ℝ) := by linarith
    have hBpow : lval ^ (2 - (row.d : ℝ)) ≤
        predictionRadius row N lval
          (velocity (independentRel Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) :=
      Real.rpow_le_rpow hl.le hBge hexp
    have hden_ge : predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)) ≤
        predictionRho row N lval (velocity (independentRel Φ s u z₁ z₂)) *
          predictionRadius row N lval
            (velocity (independentRel Φ s u z₁ z₂)) ^ (2 - (row.d : ℝ)) :=
      mul_le_mul hρge hBpow (Real.rpow_nonneg hl.le _) hρpos.le
    have hden_pos : 0 < predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)) :=
      mul_pos hθpos (Real.rpow_pos_of_pos hl _)
    simpa using one_div_le_one_div_of_le hden_pos hden_ge
  · rw [if_neg hY, zero_div]
    have hden_pos : 0 < predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)) :=
      mul_pos hθpos (Real.rpow_pos_of_pos hl _)
    positivity

lemma measurable_predictionJCoeff_snd (flow : IndependentVlasovFlow α T f)
    (s : ℝ) {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (z₁ : Phase) :
    Measurable (fun p : ℝ × Phase =>
      predictionJCoeff row N lval flow.Φ s z₁ p.2 p.1) := by
  have hb := measurable_predictionJBracket_snd (flow := flow) (s := s)
    (row := row) (N := N) hN hl z₁
  have hm := measurable_predictionM_snd (flow := flow) (s := s)
    (row := row) (N := N) (lval := lval) (z₁ := z₁)
  have hsub : Measurable (fun p : ℝ × Phase =>
      predictionJBracket row N lval flow.Φ s z₁ p.2 p.1 -
        p.1 * predictionM row N lval
          (position (independentRel flow.Φ s p.1 z₁ p.2))
          (velocity (independentRel flow.Φ s p.1 z₁ p.2))) :=
    hb.sub (measurable_fst.mul hm)
  have heq : (fun p : ℝ × Phase =>
      predictionJCoeff row N lval flow.Φ s z₁ p.2 p.1) =
      fun p : ℝ × Phase =>
        predictionJBracket row N lval flow.Φ s z₁ p.2 p.1 -
          p.1 * predictionM row N lval
            (position (independentRel flow.Φ s p.1 z₁ p.2))
            (velocity (independentRel flow.Φ s p.1 z₁ p.2)) := by
    funext p
    rw [predictionJBracket_eq_add]
    ring
  rw [heq]
  exact hsub

lemma predictionM_mul_kernel_integrable
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (ζ : Pos) (u : ℝ) :
    Integrable (fun z' : Phase =>
      predictionM row N lval
        (position (independentRel flow.Φ s u z z'))
        (velocity (independentRel flow.Φ s u z z')) *
      ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure f s) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure f s) := by
    obtain ⟨CK, hCK0, hCK⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
    have h := hCK s hsprof ζ
    simpa [position] using h.1
  have hMjoint := measurable_predictionM_snd (flow := flow) (s := s)
    (row := row) (N := N) (lval := lval) (z₁ := z)
  have hMmeas : Measurable (fun z' : Phase =>
      predictionM row N lval
        (position (independentRel flow.Φ s u z z'))
        (velocity (independentRel flow.Φ s u z z'))) := by
    have hmap : Measurable (fun z' : Phase => (u, z')) := by
      have hc : Measurable (fun _ : Phase => u) := measurable_const
      exact hc.prodMk measurable_id
    have hcomp := hMjoint.comp (f := fun z' : Phase => (u, z')) hmap
    simpa [Function.comp_def] using hcomp
  have hKmeas : Measurable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hbound : ∀ z' : Phase,
      ‖predictionM row N lval
          (position (independentRel flow.Φ s u z z'))
          (velocity (independentRel flow.Φ s u z z')) *
        ‖rieszKernel α (position z' - ζ)‖‖ ≤
      (1 + lval ^ (-3 + (row.d : ℝ))) *
        ‖rieszKernel α (position z' - ζ)‖ := by
    intro z'
    have hMnn := predictionM_nonneg row hN hl
      (position (independentRel flow.Φ s u z z'))
      (velocity (independentRel flow.Φ s u z z'))
    have hKnn : 0 ≤ ‖rieszKernel α (position z' - ζ)‖ := norm_nonneg _
    have hMle := predictionM_le row hrow hN hl hlh
      (position (independentRel flow.Φ s u z z'))
      (velocity (independentRel flow.Φ s u z z'))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMnn hKnn)]
    exact mul_le_mul_of_nonneg_right hMle hKnn
  refine Integrable.mono' (hKint.const_mul _)
    (hMmeas.mul hKmeas).aestronglyMeasurable (Eventually.of_forall hbound)

lemma predictionJCoeff_mul_kernel_integrable
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (ζ : Pos) (u : ℝ) :
    Integrable (fun z' : Phase =>
      predictionJCoeff row N lval flow.Φ s z z' u *
        ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure f s) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure f s) := by
    obtain ⟨CK, hCK0, hCK⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
    have h := hCK s hsprof ζ
    simpa [position] using h.1
  have hCjoint := measurable_predictionJCoeff_snd (flow := flow) (s := s)
    (row := row) (N := N) hN hl z
  have hCmeas : Measurable (fun z' : Phase =>
      predictionJCoeff row N lval flow.Φ s z z' u) := by
    have hmap : Measurable (fun z' : Phase => (u, z')) := by
      have hc : Measurable (fun _ : Phase => u) := measurable_const
      exact hc.prodMk measurable_id
    have hcomp := hCjoint.comp (f := fun z' : Phase => (u, z')) hmap
    simpa [Function.comp_def] using hcomp
  have hKmeas : Measurable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hCbound : ∀ z' : Phase,
      predictionJCoeff row N lval flow.Φ s z z' u ≤
        1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ))) :=
    fun z' => predictionJCoeff_le row hrow hN hl hlh flow.Φ s z z' u
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hCcoeff_nn : 0 ≤ 1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ))) := by
    have hexp : 0 ≤ 2 - (row.d : ℝ) := by
      have hd1 := predictionRow_d_lt_one row hrow
      linarith
    have hdenpos : 0 < predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)) :=
      mul_pos hθpos (Real.rpow_pos_of_pos hl _)
    positivity
  have hbound : ∀ z' : Phase,
      ‖predictionJCoeff row N lval flow.Φ s z z' u *
          ‖rieszKernel α (position z' - ζ)‖‖ ≤
        (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))) *
          ‖rieszKernel α (position z' - ζ)‖ := by
    intro z'
    have hCnn := predictionJCoeff_nonneg row hN hl flow.Φ s z z' u
    have hKnn : 0 ≤ ‖rieszKernel α (position z' - ζ)‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCnn hKnn)]
    exact mul_le_mul_of_nonneg_right (hCbound z') hKnn
  refine Integrable.mono' (hKint.const_mul _)
    (hCmeas.mul hKmeas).aestronglyMeasurable (Eventually.of_forall hbound)

/-- Fubini reduction of the weighted expectation to the offset integral of
the weighted bracket. -/
lemma predictionJWeightedExpectation_eq
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (C : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) :
    predictionJWeightedExpectation f α C row N lval flow.Φ s z ζ =
      (C / (N : ℝ)) *
        ∫ u in (0 : ℝ)..(signH row N),
          (∫ z' : Phase,
            predictionJBracket row N lval flow.Φ s z z' u *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) := by
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let Kfun : Phase → ℝ := fun z' => ‖rieszKernel α (position z' - ζ)‖
  let Bfun : ℝ → Phase → ℝ := fun u z' =>
    predictionJBracket row N lval flow.Φ s z z' u
  have hKint : Integrable Kfun (vlasovMeasure f s) := by
    obtain ⟨CK, hCK0, hCK⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
    have h := hCK s hsprof ζ
    -- `be_K_norm_bound` uses `w.1 - x`, which is `position w - ζ`
    simpa [Kfun, position] using h.1
  have hKmeas : Measurable Kfun :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hMbar_nn : 0 ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
    have := Real.rpow_nonneg hl.le (-3 + (row.d : ℝ))
    positivity
  let Mbar : ℝ := 1 + lval ^ (-3 + (row.d : ℝ))
  have hBjoint : Measurable (fun p : ℝ × Phase => Bfun p.1 p.2) :=
    measurable_predictionJBracket_snd (flow := flow) (s := s)
      (row := row) (N := N) hN hl z
  have hBmeas : Measurable (fun p : ℝ × Phase =>
      Bfun p.1 p.2 * Kfun p.2) :=
    hBjoint.mul (hKmeas.comp measurable_snd)
  haveI hfinU : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (signH row N))) := by
    rw [uIoc_of_le hh0]
    exact Real.isFiniteMeasure_restrict_Ioc 0 (signH row N)
  let νu : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) (signH row N))
  have hVint : Integrable (fun _ : ℝ => (65 * signH row N * Mbar)) νu :=
    integrable_const _
  have hProdInt : Integrable (Function.uncurry (fun u z' => Bfun u z' * Kfun z'))
      (νu.prod (vlasovMeasure f s)) := by
    refine Integrable.mono' (hVint.mul_prod hKint) hBmeas.aestronglyMeasurable ?_
    have hae_mem : ∀ᵐ p ∂(νu.prod (vlasovMeasure f s)),
        p.1 ∈ Set.uIoc (0 : ℝ) (signH row N) := by
      have hset : MeasurableSet {p : ℝ × Phase |
          p.1 ∈ Set.uIoc (0 : ℝ) (signH row N)} :=
        measurableSet_uIoc.preimage measurable_fst
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hset).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      exact ae_of_all _ (fun _ => hu)
    filter_upwards [hae_mem] with p hp
    rw [uIoc_of_le hh0] at hp
    have huI : p.1 ∈ Set.Icc (0 : ℝ) (signH row N) :=
      ⟨le_of_lt hp.1, hp.2⟩
    have hBnn : 0 ≤ Bfun p.1 p.2 :=
      predictionJBracket_nonneg hN hl flow.Φ s z p.2 huI.1 huI.2
    have hKnn : 0 ≤ Kfun p.2 := norm_nonneg _
    have hBle : Bfun p.1 p.2 ≤ 65 * signH row N * Mbar := by
      have h := predictionJBracket_le hrow hN hl hlh
        (position (independentRel flow.Φ s p.1 z p.2))
        (velocity (independentRel flow.Φ s p.1 z p.2)) huI.1 huI.2
      have hMle := predictionM_le row hrow hN hl hlh
        (position (independentRel flow.Φ s p.1 z p.2))
        (velocity (independentRel flow.Φ s p.1 z p.2))
      have h2 : 65 * signH row N *
          predictionM row N lval
            (position (independentRel flow.Φ s p.1 z p.2))
            (velocity (independentRel flow.Φ s p.1 z p.2)) ≤
          65 * signH row N * Mbar :=
        mul_le_mul_of_nonneg_left hMle (by positivity)
      exact (by simpa [Bfun, predictionJBracket, Mbar] using h.trans h2)
    calc ‖Bfun p.1 p.2 * Kfun p.2‖
        = Bfun p.1 p.2 * Kfun p.2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hBnn hKnn)]
      _ ≤ (65 * signH row N * Mbar) * Kfun p.2 :=
          mul_le_mul_of_nonneg_right hBle hKnn
  have hinner_eq : ∀ z' : Phase,
      (∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z' =
        ∫ u in (0 : ℝ)..(signH row N), Bfun u z' * Kfun z' := by
    intro z'
    exact (intervalIntegral.integral_mul_const (Kfun z') (fun u => Bfun u z')).symm
  have hswap := MeasureTheory.intervalIntegral_integral_swap
    (μ := vlasovMeasure f s) (a := (0 : ℝ)) (b := signH row N)
    (f := fun u z' => Bfun u z' * Kfun z') hProdInt
  unfold predictionJWeightedExpectation
  calc
    ∫ z' : Phase, predictionJAt C row N lval flow.Φ s z z' * Kfun z'
        ∂(vlasovMeasure f s)
      = ∫ z' : Phase,
          ((C / (N : ℝ)) * ∫ u in (0 : ℝ)..(signH row N), Bfun u z') *
            Kfun z' ∂(vlasovMeasure f s) := by
        simp [predictionJAt, Kfun, Bfun]
    _ = (C / (N : ℝ)) * ∫ z' : Phase,
          (∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z'
            ∂(vlasovMeasure f s) := by
        have hfun : (fun z' : Phase =>
            ((C / (N : ℝ)) * ∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z') =
            fun z' => (C / (N : ℝ)) *
              ((∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z') := by
          funext z'; ring
        rw [hfun, integral_const_mul]
    _ = (C / (N : ℝ)) * ∫ z' : Phase,
          (∫ u in (0 : ℝ)..(signH row N), Bfun u z' * Kfun z')
            ∂(vlasovMeasure f s) := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z' => hinner_eq z')
    _ = (C / (N : ℝ)) *
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ z' : Phase, Bfun u z' * Kfun z' ∂(vlasovMeasure f s) := by
        rw [hswap]

end RieszChaos
