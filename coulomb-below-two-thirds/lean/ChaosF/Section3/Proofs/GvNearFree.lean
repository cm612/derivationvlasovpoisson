module

public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 3: near-free maps (step (B) of `group_visit_mean`)

A map `G : Phase → Phase` is near-free with time `t` and constant `C` (at scale `H`) if its position and velocity differences
are those of the free flow `(x, v) ↦ (x + t v, v)`, up to `C H² ‖Δ‖` and `C H ‖Δ‖` respectively.
This file proves the basic calculus: translations are near-free with time `0`, and compositions are near-free with the times added. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF

/-- `G` is near-free with time `t`, constant `C`, at scale `H`. -/
def NearFree (H t C : ℝ) (G : Phase → Phase) : Prop :=
  ∀ z z' : Phase, ‖(G z - G z').1 - ((z - z').1 + t • (z - z').2)‖ ≤ C * H ^ 2 * ‖z - z'‖ ∧
    ‖(G z - G z').2 - (z - z').2‖ ≤ C * H * ‖z - z'‖

/-- A phase vector of norm at most `M` is one whose two components have norm at most `M`. -/
lemma gn_norm_le (x : Phase) (M : ℝ) (h1 : ‖x.1‖ ≤ M) (h2 : ‖x.2‖ ≤ M) : ‖x‖ ≤ M := by
  rw [Prod.norm_def]
  exact max_le h1 h2

/-- Translation by a fixed phase vector is near-free with time `0` and constant `0`. -/
lemma gn_translate (H : ℝ) (a : Phase) : NearFree H 0 0 (fun z => z + a) := by
  intro z z'
  have h : z + a - (z' + a) = z - z' := by abel
  simp only [h, zero_smul, add_zero, sub_self, norm_zero, mul_zero]
  simp

/-- The norm of `t • v` in `Pos` is `|t| ‖v‖`. -/
lemma gn_smul_norm (t : ℝ) (v : Pos) : ‖t • v‖ = |t| * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- Composition of near-free maps: the times add, and the constants combine. -/
lemma gn_comp (H t₁ t₂ C₁ C₂ : ℝ) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ht₁ : |t₁| ≤ 3 * H) (ht₂ : |t₂| ≤ 3 * H) (G₁ G₂ : Phase → Phase)
    (h₁ : NearFree H t₁ C₁ G₁) (h₂ : NearFree H t₂ C₂ G₂) :
    NearFree H (t₁ + t₂) (5 * (C₁ + C₂ * (5 + C₁))) (G₂ ∘ G₁) := by
  intro z z'
  have hnΔ : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hH2 : H ^ 2 ≤ 1 := by nlinarith
  have hH2n : 0 ≤ H ^ 2 := sq_nonneg H
  obtain ⟨ha₁, hb₁⟩ := h₁ z z'
  -- the image difference `Δ₁ = G₁ z - G₁ z'` is at most `(5 + C₁) ‖Δ‖`
  have hfst : ‖(z - z').1‖ ≤ ‖z - z'‖ := norm_fst_le _
  have hsnd : ‖(z - z').2‖ ≤ ‖z - z'‖ := norm_snd_le _
  have hK1 : ‖G₁ z - G₁ z'‖ ≤ (5 + C₁) * ‖z - z'‖ := by
    apply gn_norm_le
    · have e1 := norm_add_le ((G₁ z - G₁ z').1 - ((z - z').1 + t₁ • (z - z').2)) ((z - z').1 + t₁ • (z - z').2)
      rw [sub_add_cancel] at e1
      have e2 := norm_add_le ((z - z').1) (t₁ • (z - z').2)
      rw [gn_smul_norm] at e2
      have e3 : |t₁| * ‖(z - z').2‖ ≤ 3 * ‖z - z'‖ := by
        have : |t₁| * ‖(z - z').2‖ ≤ (3 * H) * ‖z - z'‖ :=
          mul_le_mul ht₁ hsnd (norm_nonneg _) (by positivity)
        have h3 : (3 * H) * ‖z - z'‖ ≤ 3 * ‖z - z'‖ := by nlinarith
        linarith
      have e4 : C₁ * H ^ 2 * ‖z - z'‖ ≤ C₁ * ‖z - z'‖ := by
        have : C₁ * H ^ 2 ≤ C₁ := by nlinarith
        nlinarith
      have e5 := norm_nonneg ((G₁ z - G₁ z').1)
      linarith [ha₁]
    · have e1 := norm_add_le ((G₁ z - G₁ z').2 - (z - z').2) ((z - z').2)
      rw [sub_add_cancel] at e1
      have e4 : C₁ * H * ‖z - z'‖ ≤ C₁ * ‖z - z'‖ := by
        have : C₁ * H ≤ C₁ := by nlinarith
        nlinarith
      linarith [hb₁]
  have hK0 : 0 ≤ 5 + C₁ := by linarith
  obtain ⟨ha₂, hb₂⟩ := h₂ (G₁ z) (G₁ z')
  have t1 : C₂ * H ^ 2 * ‖G₁ z - G₁ z'‖ ≤ C₂ * H ^ 2 * ((5 + C₁) * ‖z - z'‖) :=
    mul_le_mul_of_nonneg_left hK1 (by positivity)
  have t2 : C₂ * H * ‖G₁ z - G₁ z'‖ ≤ C₂ * H * ((5 + C₁) * ‖z - z'‖) :=
    mul_le_mul_of_nonneg_left hK1 (by positivity)
  have hC₁H2 : C₁ * H ^ 2 * ‖z - z'‖ ≥ 0 := by positivity
  have hsplit : (G₂ (G₁ z) - G₂ (G₁ z')).1 - ((z - z').1 + (t₁ + t₂) • (z - z').2) =
      ((G₂ (G₁ z) - G₂ (G₁ z')).1 - ((G₁ z - G₁ z').1 + t₂ • (G₁ z - G₁ z').2)) +
      ((G₁ z - G₁ z').1 - ((z - z').1 + t₁ • (z - z').2)) +
      t₂ • ((G₁ z - G₁ z').2 - (z - z').2) := by
    simp only [Prod.fst_sub, add_smul, smul_sub]; abel
  have hsplit2 : (G₂ (G₁ z) - G₂ (G₁ z')).2 - (z - z').2 =
      ((G₂ (G₁ z) - G₂ (G₁ z')).2 - (G₁ z - G₁ z').2) + ((G₁ z - G₁ z').2 - (z - z').2) := by
    simp only [Prod.snd_sub]; abel
  simp only [Function.comp_apply]
  constructor
  · rw [hsplit]
    have e1 := norm_add_le (((G₂ (G₁ z) - G₂ (G₁ z')).1 - ((G₁ z - G₁ z').1 + t₂ • (G₁ z - G₁ z').2)) +
      ((G₁ z - G₁ z').1 - ((z - z').1 + t₁ • (z - z').2))) (t₂ • ((G₁ z - G₁ z').2 - (z - z').2))
    have e2 := norm_add_le ((G₂ (G₁ z) - G₂ (G₁ z')).1 - ((G₁ z - G₁ z').1 + t₂ • (G₁ z - G₁ z').2))
      ((G₁ z - G₁ z').1 - ((z - z').1 + t₁ • (z - z').2))
    have e3 : ‖t₂ • ((G₁ z - G₁ z').2 - (z - z').2)‖ ≤ 3 * H * (C₁ * H * ‖z - z'‖) := by
      rw [gn_smul_norm]
      exact mul_le_mul ht₂ hb₁ (norm_nonneg _) (by positivity)
    have hfin : C₂ * H ^ 2 * ((5 + C₁) * ‖z - z'‖) + C₁ * H ^ 2 * ‖z - z'‖ + 3 * H * (C₁ * H * ‖z - z'‖)
        ≤ 5 * (C₁ + C₂ * (5 + C₁)) * H ^ 2 * ‖z - z'‖ := by
      have hpos : 0 ≤ (C₁ + 4 * C₂ * (5 + C₁)) * (H ^ 2 * ‖z - z'‖) :=
        mul_nonneg (by positivity) (by positivity)
      nlinarith [hpos]
    have hsum := le_trans e1 (add_le_add (le_trans e2 (add_le_add ha₂ ha₁)) e3)
    nlinarith [hsum, hfin, t1]
  · rw [hsplit2]
    have e1 := norm_add_le ((G₂ (G₁ z) - G₂ (G₁ z')).2 - (G₁ z - G₁ z').2) ((G₁ z - G₁ z').2 - (z - z').2)
    have hfin2 : C₂ * H * ((5 + C₁) * ‖z - z'‖) + C₁ * H * ‖z - z'‖ ≤ 5 * (C₁ + C₂ * (5 + C₁)) * H * ‖z - z'‖ := by
      have hpos : 0 ≤ (C₁ + C₂ * (5 + C₁)) * (H * ‖z - z'‖) :=
        mul_nonneg (by positivity) (by positivity)
      nlinarith [hpos]
    nlinarith [e1, hb₂, hb₁, t2, hfin2]

end ChaosF.Proofs

end
