module

public import ChaosF.Section7.Proofs.ArrProbeLaw
public import ChaosF.Section7.Proofs.ArrProbeUniform

/-! # Lifting the offset volume bound through a coarse measurable envelope -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

theorem arr_probe_lift :
    ∃ C : ℝ, 0 < C ∧ ∀ {N k : ℕ} (j : Fin k ↪ Fin N) (R : ℝ)
      (g : Phase → ℝ≥0∞), Measurable g → ∀ K : ℝ, 0 < K →
      (∀ (z : Phase) (x : Pos), ‖x‖ ≤ 1 → g (z + (R • x, 0)) ≤ ENNReal.ofReal K * g z) →
      ∀ (μ : Measure (Config N)) [SFinite μ],
      μ = volume.withDensity (fun Z : Config N => ∏ i, g (Z i)) →
      ∀ (W A B : Set (Config N)), MeasurableSet A → MeasurableSet B → W ⊆ A →
      (∀ Z ∈ W, ∀ ξ : Fin N → Pos, (∀ i ∈ Finset.univ.image j, ‖ξ i‖ ≤ 1) →
        Z + arrShift (Finset.univ.image j) R ξ ∈ B) →
      ∀ D : ℝ, 0 ≤ D →
      (∀ Z ∈ B, volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧
        Z - arrShift (Finset.univ.image j) R (Function.extend j x 0) ∈ A} ≤
        ENNReal.ofReal (D ^ k)) →
      μ W ≤ ENNReal.ofReal ((K * C * D) ^ k) * μ B := by
  obtain ⟨ρ,hρ,hunit,C,hC,hvol⟩ := arr_probe_uniform
  refine ⟨C,hC,?_⟩
  intro N k j R g hg K hK hd μ _ hμ W A B hA hB hWA hWB D hD hgrid
  obtain ⟨ν,hν,hs,hpush⟩ := arr_probe_law j ρ hunit
  let S := Finset.univ.image j
  have hneg (x : Fin N → Pos) : arrShift S (-R) x = -arrShift S R x := by
    funext i
    by_cases hi : i ∈ S <;> simp [arrShift,hi]
  have hsub : W ⊆ A ∩ arrReverse S (-R) ν B := by
    intro Z hZ
    refine ⟨hWA hZ,?_⟩
    filter_upwards [hs] with x hx
    rw [hneg,sub_neg_eq_add]
    exact hWB Z hZ x hx
  have hd' (z : Phase) (x : Pos) (hx : ‖x‖ ≤ 1) :
      g (z + ((-R) • x, 0)) ≤ ENNReal.ofReal K * g z := by
    simpa only [smul_neg,neg_smul] using hd z (-x) (by simpa using hx)
  have hfixed (Z : Config N) (hZ : Z ∈ B) :
      ν {x | Z + arrShift S (-R) x ∈ A} ≤ ENNReal.ofReal (C ^ k) * ENNReal.ofReal (D ^ k) := by
    let V := {Y | Z - Y ∈ A}
    have hV : MeasurableSet V := hA.preimage (measurable_const.sub measurable_id)
    simp_rw [hneg,← sub_eq_add_neg]
    change ν {x | arrShift (Finset.univ.image j) R x ∈ V} ≤ _
    rw [hpush R V hV]
    exact (hvol k _).trans (mul_le_mul_right (hgrid Z hZ) _)
  refine (measure_mono hsub).trans ((arr_shift_envelope S (-R) g hg _ hd' μ hμ
    ν hs A B hA hB _ hfixed).trans_eq ?_)
  have hcard : S.card = k := by simp [S, Finset.card_image_of_injective _ j.injective]
  rw [hcard,mul_pow,mul_pow,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hK.le]
  simp only [mul_assoc]

end ChaosF.Proofs
