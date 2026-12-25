module

public import ChaosF.Section9.Proofs.OmiRegularBlock

/-! # Crossing work in physical time on an old block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set MeasureTheory Classical

theorem omi_regular_shift_step (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N ≥ N₀, 2≤N → ∀ Z : ℝ → Config N, ∀ te : ℝ, ∀ R : Run N,
      R.Valid E Z te pad Cf cf r → ∀ l<nSteps (blockLen T N) te,
      let D := R.block E Z te l
      let H := R.H l
      let U := R.U E Z te l
      ∀ Y ⊆ Uᶜ, ∀ a b : ℝ, D.t₀≤a → a≤b → b≤D.t₀+D.tf → b-a≤scH N →
        let δ := H.displacedImpulse D (b-D.t₀) - H.displacedImpulse D (a-D.t₀)
        let F := fun u i => Finset.univ.filter (fun j => j∉U ∧ j∉D.grp i ∧ ‖(Z u i).1-(Z u j).1‖ < S9.dm N)
        (∫ u in a..b, ∑ i ∈ Y, ∑ j ∈ F u i, charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤
          Y.card * (r.C * logScale N ^ r.m * (charge N / D.ε) * (1/sc eUm N + scH N/sc ehs N)) + δ ∧
        (∫ u in a..b, ∑ i ∈ Y, ∑ j ∈ F u i, S9.Fω E (Z u) i j) ≤
          Y.card * (C * logScale N ^ 4 * (charge N/D.ε) * (1+scH N/sc ehs N)) + δ := by
  obtain ⟨C, hC, N₀, h⟩ := omi_regular_block T pad Cf cf r hr
  refine ⟨C, hC, N₀, ?_⟩
  intro E hE hT N hN₀ hN Z te R hR l hl
  let D := R.block E Z te l
  let H := R.H l
  let U := R.U E Z te l
  dsimp only
  intro Y hy a b ha hab hb hlen
  let δ := H.displacedImpulse D (b-D.t₀) - H.displacedImpulse D (a-D.t₀)
  let F (u : ℝ) (i : Fin N) := Finset.univ.filter
    (fun j => j ∉ U ∧ j ∉ D.grp i ∧ ‖(Z u i).1 - (Z u j).1‖ < dm N)
  let f (u : ℝ) := ∑ i ∈ Y, ∑ j ∈ F u i, charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖
  let w (u : ℝ) := ∑ i ∈ Y, ∑ j ∈ F u i, Fω E (Z u) i j
  let A := Y.card * (r.C * logScale N ^ r.m * (charge N / D.ε) * (1/sc eUm N + scH N/sc ehs N))
  let B := Y.card * (C * logScale N ^ 4 * (charge N / D.ε) * (1+scH N/sc ehs N))
  have h₀ : 0 ≤ a-D.t₀ := sub_nonneg.mpr ha
  have h₁ : a-D.t₀ ≤ b-D.t₀ := sub_le_sub_right hab _
  have h₂ : b-D.t₀ ≤ D.tf := by linarith only [hb]
  have h₃ : (b-D.t₀)-(a-D.t₀) ≤ scH N := by linarith only [hlen]
  obtain ⟨hf, hw⟩ := h E hE hT N hN₀ hN Z te R hR l hl Y hy
    (a-D.t₀) (b-D.t₀) h₀ h₁ h₂ h₃
  change (∫ u in (a-D.t₀)..(b-D.t₀), f (D.t₀ + u)) ≤ A + δ at hf
  change (∫ u in (a-D.t₀)..(b-D.t₀), w (D.t₀ + u)) ≤ B + δ at hw
  have heqa : D.t₀ + (a-D.t₀) = a := by ring
  have heqb : D.t₀ + (b-D.t₀) = b := by ring
  rw [intervalIntegral.integral_comp_add_left, heqa, heqb] at hf hw
  exact ⟨hf, hw⟩

end ChaosF.Proofs
