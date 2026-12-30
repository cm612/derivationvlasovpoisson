module

public import RieszChaos.ProofsB.Cut.RepRowScales
public import RieszChaos.ProofsB.Cut.RepPredDirection
public import RieszChaos.ProofsB.Cut.TriBallistic
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.S5.S5PositionFactor
public import RieszChaos.ProofsB.Cut.RepRowLocalScales

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped InnerProductSpace

/-- The actual predictor is close to its independent reference in both
components, on the one-row good event with a uniform threshold. -/
theorem cut_repeat_predicted_closeness_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ u ∈ Icc 0 (signH row N),
        let P := fun k => predictedPath α χ row flow.Φ n s N i j k u Z
        let I := fun k => independentPath flow.Φ s u (Z k)
        ‖(position (I i) - position (I j)) - (position (P i) - position (P j))‖ ≤
          4 * signB row N * predictionTarget row N 0 ∧
        ‖(velocity (P i) - velocity (P j)) - (velocity (I i) - velocity (I j))‖ ≤
          4 * (signB row N / signH row N) * predictionTarget row N 0 := by
  have hd1 : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [cut_repeat_eventually_local_smallness_bundle row hrow
    (M := forceOrderOneMajorant α χ hχ row) (C := 1) zero_le_one, eventually_ge_atTop (1 : ℕ)] with N hsmall hN
  intro s hs n hn i j Z hij hgood u hu P I
  let b := signBPrime row N
  let h := signH row N
  let B := signB row N
  let q := predictionTarget row N 0
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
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
  have htest (k l : Fin N) (hk : k = i ∨ k = j) (hl : l = i ∨ l = j) (hkl : k ≠ l) :
      ‖scalePhase b h (testedPath α χ row flow.Φ n s N i j k n u Z - I k)‖ ≤
        2 * (B / b) * q := by
    have hc := cut_repeat_tested_path_close_row (flow := flow) hχ hrow hd1 hN hs hf.hT.le (C := 1)
      zero_le_one hgood Q₀ Q₁ hfield hk hl hkl hn
      hsml.1 hsml.2.1 hsml.2.2.1 hsml.2.2.2.1 hsml.2.2.2.2.1 hsml.2.2.2.2.2.1
    simpa only [one_mul] using (hc n le_rfl).1 u hu
  have hPi : ‖scalePhase b h (P i - I i)‖ ≤ 2 * (B / b) * q := by
    simpa [P, predictedPath, hij] using htest i j (Or.inl rfl) (Or.inr rfl) hij
  have hPj : ‖scalePhase b h (P j - I j)‖ ≤ 2 * (B / b) * q := by
    simpa [P, predictedPath, hij, hij.symm] using htest j i (Or.inr rfl) (Or.inl rfl) hij.symm
  have hp (k : Fin N) (hk : ‖scalePhase b h (P k - I k)‖ ≤ 2 * (B / b) * q) :
      ‖position (P k - I k)‖ ≤ 2 * B * q := calc
    _ ≤ (2 * (B / b) * q) * b :=
      (div_le_iff₀ hb).mp ((position_norm_div_le_norm_scalePhase hb hh _).trans hk)
    _ = _ := by field_simp <;> ring
  have hv (k : Fin N) (hk : ‖scalePhase b h (P k - I k)‖ ≤ 2 * (B / b) * q) :
      ‖velocity (P k - I k)‖ ≤ 2 * (B / h) * q := calc
    _ ≤ (2 * (B / b) * q) / (h / b) := (le_div_iff₀ (div_pos hh hb)).mpr
      (by rw [mul_comm]; exact (velocity_norm_mul_le_norm_scalePhase hb hh _).trans hk)
    _ = _ := by field_simp <;> ring
  have heqP : (position (I i) - position (I j)) - (position (P i) - position (P j)) =
      position (P j - I j) - position (P i - I i) := by
    change _ = (position (P j) - position (I j)) - (position (P i) - position (I i))
    abel
  have heqV : (velocity (P i) - velocity (P j)) - (velocity (I i) - velocity (I j)) =
      velocity (P i - I i) - velocity (P j - I j) := by
    change _ = (velocity (P i) - velocity (I i)) - (velocity (P j) - velocity (I j))
    abel
  constructor
  · rw [heqP]
    have hbound := (norm_sub_le _ _).trans (add_le_add (hp j hPj) (hp i hPi))
    exact hbound.trans_eq (by dsimp [B, q]; ring)
  · rw [heqV]
    have hbound := (norm_sub_le _ _).trans (add_le_add (hv i hPi) (hv j hPj))
    exact hbound.trans_eq (by dsimp [B, h, q]; ring)

/-- An active predicted encounter has one direction of progress throughout
the integration interval, uniformly over the start time. -/
theorem cut_repeat_predicted_direction_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      let h := signH row N
      let Y := fun u => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
        position (predictedPath α χ row flow.Φ n s N i j j u Z)
      let W := fun u => velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
        velocity (predictedPath α χ row flow.Φ n s N i j j u Z)
      ∀ t₀ ∈ Icc 0 h, ‖Y t₀‖ ≤ 2 * signRstar row N → signW row N ≤ ‖W t₀‖ →
        ∃ U ≥ signW row N / 4, ∃ e : Pos, ‖e‖ ≤ 1 ∧
          (∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
            U * (v - u) ≤ ⟪Y v, e⟫_ℝ - ⟪Y u, e⟫_ℝ) ∧
          (∀ u ∈ Icc 0 h, ‖W u‖ ≤ 3 * U) := by
  obtain ⟨L, hL, hfield⟩ := s2_field_lipschitz hf
  filter_upwards [cut_repeat_predicted_closeness_row flow hα hf hχ hrow hd,
    cut_repeat_row_scales row hrow L, eventually_ge_atTop (1 : ℕ)] with N hclose hsmall hN
  intro s hs n hn i j Z hij hg h Y W t₀ ht₀ hY hW
  have hclose' := hclose s hs n hn i j Z hij hg
  have hscale : 2 * signRstar row N + 4 * signB row N * predictionTarget row N 0 ≤
      3 * signW row N / 4 := by
    linarith only [hsmall.2.1, hsmall.2.2.2]
  have hgeom := cut_repeat_predicted_direction_of_close hf hframe hχ hrow hN hs hn hij Z
    hL hfield hsmall.1 hsmall.2.2.1 hscale ht₀ hY hW (hclose' t₀ ht₀).1
    (fun u hu => (hclose' u hu).2)
  exact ⟨_, hgeom.1, hgeom.2⟩

/-- An active prediction gives the ballistic constraint used by the
triangle estimate. -/
theorem cut_repeat_predicted_ballistic_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) {n : ℕ} (hn : 0 < n) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
        PredictionGoodRow 1 α T f χ row flow s N Z →
        ‖position (predictedPath α χ row flow.Φ n s N i j i u Z) -
          position (predictedPath α χ row flow.Φ n s N i j j u Z)‖ ≤ 2 * signRstar row N →
        ∀ V : ℝ, ‖velocity (Z i) - velocity (Z j)‖ ≤ V →
          ‖position (Z i) - position (Z j) + u • (velocity (Z i) - velocity (Z j))‖ ≤
            C * (1 + V) * (signRstar row N + u * signH row N ^ 2) := by
  apply cut_tri_predicted_ballistic_conditional flow hf flow.characteristic hf.hT.le hrow n
    (D := 1) zero_le_one
  filter_upwards [cut_repeat_predicted_closeness_row flow hα hf hχ hrow hd,
    cut_repeat_row_scales row hrow 0] with N hclose hsmall
  intro s hs u hu i j Z hij hg
  simpa only [one_mul] using ((hclose s hs n hn i j Z hij hg u hu).1.trans hsmall.2.1)

end RieszChaos.ProofsB
