module
public import RieszChaos.ProofsB.Cut.PathRelative

public import RieszChaos.ProofsB.Cut.RepDirection
public import RieszChaos.ProofsB.S5.S5OneStepCore
public import RieszChaos.ProofsB.S5.S5Independent

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

private theorem cut_repeat_tested_regular
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hχ : SmoothCutoff χ) {N : ℕ} {s h : ℝ}
    (hs : s ∈ Icc 0 T) (hT : 0 ≤ T) (hh : 0 < h) (hh1 : h ≤ 1)
    (n : ℕ) (i j : Fin N) (Z : Config N) :
    let B := fun t k u => backgroundPath α χ row flow.Φ n s N i j t k u Z
    let P := fun k t u => testedPath α χ row flow.Φ n s N i j k t u Z
    ∀ k t, ContinuousOn (P k t) (Icc 0 h) ∧
      (0 < t → ∀ u ∈ Ioo 0 h, HasDerivAt (fun q => position (P k t q))
        (velocity (P k t u)) u) := by
  intro B P
  have hind (k : Fin N) : ContinuousOn (fun u => independentPath flow.Φ s u (Z k)) (Icc 0 h) :=
    continuousOn_independentPath flow.characteristic hs hT hh1 (Z k)
  have hB (t : ℕ) (k : Fin N) : ContinuousOn (B t k) (Icc 0 h) := by
    induction t generalizing k with
    | zero => exact hind k
    | succ t ih =>
      by_cases hk : k = i ∨ k = j
      · simpa [B, backgroundPath, hk] using hind k
      · simp only [B, backgroundPath, dite_eq_right hk]
        refine continuousOn_integralUpdate _ _ hh.le (continuousOn_smul_const_fun ?_ _)
        refine continuousOn_finsetSum _ fun l _ => ?_
        exact continuousOn_predictionQ_comp hχ ((ih k).sub (ih l))
  intro k t
  induction t with
  | zero => exact ⟨hind k, by omega⟩
  | succ t ih =>
    let rhs := fun u => ((N : ℝ)⁻¹) • ∑ l ∈ predictionIndexSet i j,
      predictionQ α χ row N (signB row N)
        (position (P k t u - B n l u)) (velocity (P k t u - B n l u))
    have hrhs : ContinuousOn rhs (Icc 0 h) := by
      refine continuousOn_smul_const_fun (continuousOn_finsetSum _ fun l _ => ?_) _
      exact continuousOn_predictionQ_comp hχ (ih.1.sub (hB n l))
    have hcont := continuousOn_integralUpdate rhs (Z k) hh.le hrhs
    refine ⟨hcont, ?_⟩
    intro _ u hu
    let v := fun q => velocity (Z k) + ∫ r in (0 : ℝ)..q, rhs r
    have hv : ContinuousOn v (Icc 0 h) := continuous_snd.comp_continuousOn hcont
    have hint : IntervalIntegrable v volume 0 u := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu.1.le]
      exact hv.mono (Icc_subset_Icc_right hu.2.le)
    have hmeas := (hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo u hu
    have hder := (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hv.continuousAt (Icc_mem_nhds hu.1 hu.2))).const_add (position (Z k))
    exact hder

/-- Directional control for the actual predictors given relative position and
velocity comparisons with the independent pair. -/
theorem cut_path_direction_of_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} (hf : SgcPath α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 T) {n : ℕ} (hn : 0 < n)
    {i j : Fin N} (hij : i ≠ j) (Z : Config N)
    {L : ℝ} (hL : 0 ≤ L)
    (hfield : ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x - y‖)
    (hLh : L * signH row N ≤ 1 / 12) {ε δ t₀ : ℝ}
    (hδ : δ ≤ signW row N / 8)
    (hscale : 2 * signRstar row N + ε ≤ 3 * signW row N / 4) :
    let h := signH row N
    let Y := fun u =>
      position (predictedPath α χ row flow.Φ n s N i j i u Z) -
      position (predictedPath α χ row flow.Φ n s N i j j u Z)
    let W := fun u =>
      velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
      velocity (predictedPath α χ row flow.Φ n s N i j j u Z)
    let X := s2RelPos flow.Φ s (Z i) (Z j)
    let V := s2RelVel flow.Φ s (Z i) (Z j)
    let U := ‖V t₀‖ / 2
    t₀ ∈ Icc 0 h → ‖Y t₀‖ ≤ 2 * signRstar row N → signW row N ≤ ‖W t₀‖ →
    ‖X t₀ - Y t₀‖ ≤ ε → (∀ u ∈ Icc 0 h, ‖W u - V u‖ ≤ δ) →
    signW row N / 4 ≤ U ∧ ∃ e : Pos, ‖e‖ ≤ 1 ∧
      (∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
        U * (v - u) ≤ ⟪Y v, e⟫_ℝ - ⟪Y u, e⟫_ℝ) ∧
      (∀ u ∈ Icc 0 h, ‖W u‖ ≤ 3 * U) := by
  intro h Y W X V U ht₀ hvisit hactive hpos hvel
  have hh : 0 < h := signH_pos'' row hN
  have hh1 : h ≤ 1 := signH_le_one'' row hrow hN
  have htime (u : ℝ) (hu : u ∈ Icc 0 h) : s + u ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 hu.1, by linarith [hs.2, hu.2]⟩
  have hrel := cut_path_rel_deriv flow.characteristic hh.le (profileTimeInterval_subset hs)
    (htime h ⟨hh.le, le_rfl⟩) (Z i) (Z j)
  let A := fun u => rieszField α f (s + u) (position (flow.Φ (s + u) s (Z i))) -
    rieszField α f (s + u) (position (flow.Φ (s + u) s (Z j)))
  have hA (u : ℝ) (hu : u ∈ Icc 0 h) : ‖A u‖ ≤ L * ‖X u‖ :=
    hfield (s + u) (htime u hu) _ _
  have hw : 0 < signW row N := by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact Real.rpow_pos_of_pos hN' _
  have hregular := cut_repeat_tested_regular (flow := flow) (row := row)
    hχ hs hf.hT.le hh hh1 n i j Z
  have hYrew : Y = fun u => position (testedPath α χ row flow.Φ n s N i j i n u Z) -
      position (testedPath α χ row flow.Φ n s N i j j n u Z) := by
    simp [Y, predictedPath, hij, hij.symm]
  have hWrew : W = fun u => velocity (testedPath α χ row flow.Φ n s N i j i n u Z) -
      velocity (testedPath α χ row flow.Φ n s N i j j n u Z) := by
    simp [W, predictedPath, hij, hij.symm]
  have hYder (u : ℝ) (hu : u ∈ Ioo 0 h) : HasDerivAt Y (W u) u := by
    rw [hYrew, hWrew]
    exact ((hregular i n).2 hn u hu).sub ((hregular j n).2 hn u hu)
  have hYcont : ContinuousOn Y (Icc 0 h) := by
    rw [hYrew]
    exact continuous_fst.comp_continuousOn (hregular i n).1 |>.sub
      (continuous_fst.comp_continuousOn (hregular j n).1)
  exact cut_repeat_direction_of_close hh hh1 hL hLh hw hδ hscale hrel.1 hrel.2 hA
    hYcont hYder ht₀ hvisit hactive hpos hvel

end RieszChaos.ProofsB
