module

public import RieszChaos.ProofsB.Cut.RepRowLocalScales
public import RieszChaos.ProofsB.Cut.RepRowClose
public import RieszChaos.ProofsB.RieszFlowPotential

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter

/-- Uniform closeness and time continuity of all the tested and background
iterates on the one-row good event. The last background iterate uses the
fine radius, while earlier background and all tested iterates use the coarse radius. -/
theorem cut_repeat_all_closeness_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      let b := signBPrime row N
      let h := signH row N
      let e₀ := 2 * (signB row N / b) * predictionTarget row N 0
      let e₁ := 2 * predictionTarget row N 1
      let P := fun k t u => testedPath α χ row flow.Φ n s N i j k t u Z
      let A := fun t k u => backgroundPath α χ row flow.Φ n s N i j t k u Z
      let I := fun k u => independentPath flow.Φ s u (Z k)
      (∀ k : Fin N, (k = i ∨ k = j) → ∀ t : ℕ, t ≤ n →
        (∀ u ∈ Icc 0 h, ‖scalePhase b h (P k t u - I k u)‖ ≤ e₀) ∧
        ContinuousOn (P k t) (Icc 0 h)) ∧
      (∀ t : ℕ, t < n →
        (∀ (k : Fin N) u, u ∈ Icc 0 h → ‖scalePhase b h (A t k u - I k u)‖ ≤ e₀) ∧
        ∀ k : Fin N, ContinuousOn (A t k) (Icc 0 h)) ∧
      ((∀ (k : Fin N) u, u ∈ Icc 0 h → ‖scalePhase b h (A n k u - I k u)‖ ≤ e₁) ∧
        ∀ k : Fin N, ContinuousOn (A n k) (Icc 0 h)) := by
  have hd1 : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [cut_repeat_eventually_local_smallness_bundle row hrow
    (M := forceOrderOneMajorant α χ hχ row) (C := 1) zero_le_one, eventually_ge_atTop (1 : ℕ)] with N hsmall hN
  intro s hs n hn i j Z hij hgood b h e₀ e₁ P A I
  have hh1 : h ≤ 1 := signH_le_one'' row hrow hN
  let Q₀ := orderOneForceDerivInputSignB hα hχ row hrow hd1 hd hN
  let Q₁ := orderOneForceDerivInputSignBPrime hα hχ row hrow hd1 hd hN
  have hCQ := orderOneForceDerivInputs_C_one hα hχ row hrow hd1 hd hN
  have hsml : cut_repeat_LocalSmallnessCore row N 1 (Q₀.C 1) (Q₁.C 1) := by
    simpa only [Q₀, Q₁, hCQ.1, hCQ.2] using hsmall
  have hfield (k : Fin N) : ContinuousOn (fun t =>
      rieszField α f (s + t) (position (independentPath flow.Φ s t (Z k)))) (Icc 0 h) := by
    let F := fun t => (s + t, position (independentPath flow.Φ s t (Z k)))
    have hF : ContinuousOn F (Icc 0 h) :=
      (continuous_const.add continuous_id).continuousOn.prodMk
        (continuous_fst.comp_continuousOn
          (continuousOn_independentPath flow.characteristic hs hf.hT.le hh1 (Z k)))
    have hmaps : MapsTo F (Icc 0 h) (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
      intro t ht
      exact ⟨⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩, mem_univ _⟩
    exact (rieszField_continuousOn hα hf.toC2).comp hF hmaps
  refine ⟨?_, ?_, ?_⟩
  · have hc (k l : Fin N) (hk : k = i ∨ k = j) (hl : l = i ∨ l = j) (hkl : k ≠ l) :=
      cut_repeat_tested_path_close_row (flow := flow) hχ hrow hd1 hN hs hf.hT.le (C := 1)
        zero_le_one hgood Q₀ Q₁ hfield hk hl hkl hn
        hsml.1 hsml.2.1 hsml.2.2.1 hsml.2.2.2.1 hsml.2.2.2.2.1 hsml.2.2.2.2.2.1
    intro k hk t ht
    rcases hk with hki | hkj
    · subst k
      simpa only [one_mul] using hc i j (Or.inl rfl) (Or.inr rfl) hij t ht
    · subst k
      simpa only [one_mul] using hc j i (Or.inr rfl) (Or.inl rfl) hij.symm t ht
  · simpa only [one_mul] using
      cut_repeat_background_coarse_row (flow := flow) (i := i) (j := j) hχ hrow hd1 hN hs
        hf.hT.le (C := 1) zero_le_one hgood Q₀ hfield n hsml.1 hsml.2.1
  · simpa only [one_mul] using
      cut_repeat_background_final_row (flow := flow) (i := i) (j := j) hχ hrow hd1 hN hs
        hf.hT.le (C := 1) zero_le_one hgood Q₀ Q₁ hfield hn
        hsml.1 hsml.2.1 hsml.2.2.1 hsml.2.2.2.1

end RieszChaos.ProofsB
