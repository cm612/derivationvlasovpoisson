module

public import RieszChaos.ProofsB.SoftReverse.SdkDiff1

/-! # `C¹` regularity and phase derivative bound of `sdyW` (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The score factor of `sdyW` as a function of the pair of marks. -/
noncomputable def sdkPsi (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (q : Phase × Phase) : Pos :=
  velocityScore g s (Φ s 0 q.1)

/-- The relative position of the pair of marks at time `s`. -/
noncomputable def sdkX (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (q : Phase × Phase) : Pos :=
  position (Φ s 0 q.1) - position (Φ s 0 q.2)

/-- The field factor of `sdyW` as a function of the pair of marks. -/
noncomputable def sdkE (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (q : Phase × Phase) : Pos :=
  regularisedRieszField 2 χ d g s (position (Φ s 0 q.1))

/-- The force factor `K(X) - E` of `sdyW` as a function of the pair of marks. -/
noncomputable def sdkQ (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (q : Phase × Phase) : Pos :=
  regularisedKernel 2 χ d (sdkX Φ s q) - sdkE χ d g Φ s q

lemma sdk_dist_fst' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (a b : α × β) : dist a.1 b.1 ≤ dist a b := by
  rw [Prod.dist_eq]; exact le_max_left _ _

lemma sdk_dist_snd' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (a b : α × β) : dist a.2 b.2 ≤ dist a b := by
  rw [Prod.dist_eq]; exact le_max_right _ _

lemma sdk_sdyW_eq (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) :
    (fun q : Phase × Phase => sdyW χ d g Φ s q.1 q.2) =
      fun q => ⟪sdkPsi g Φ s q, sdkQ χ d g Φ s q⟫_ℝ := rfl

/-- Pieces of `sdkQ`, `sdkPsi` are `C¹` and have Lipschitz bounds. -/
lemma sdk_pieces {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    ContDiff ℝ 1 (sdkPsi g Φ s) ∧ ContDiff ℝ 1 (sdkX Φ s) ∧ ContDiff ℝ 1 (sdkE χ d g Φ s) ∧
      ContDiff ℝ 1 (sdkQ χ d g Φ s) := by
  have hflow := sdk_flow_contDiff hD hs
  have hPc : ContDiff ℝ 1 (fun z : Phase => position (Φ s 0 z)) := contDiff_fst.comp hflow
  have hΨc : ContDiff ℝ 1 (sdkPsi g Φ s) :=
    (sdk_score_contDiff hD hs).comp (hflow.comp contDiff_fst)
  have hXc : ContDiff ℝ 1 (sdkX Φ s) := (hPc.comp contDiff_fst).sub (hPc.comp contDiff_snd)
  have hEc : ContDiff ℝ 1 (sdkE χ d g Φ s) :=
    (sdk_field_contDiff hD hs).comp (hPc.comp contDiff_fst)
  have hKc : ContDiff ℝ 1 (fun q => regularisedKernel 2 χ d (sdkX Φ s q)) :=
    (rk_regKernel_contDiff (by norm_num) hD.cutoff hD.d_pos).comp hXc
  exact ⟨hΨc, hXc, hEc, hKc.sub hEc⟩

/-- Lipschitz bounds of the pieces. -/
lemma sdk_lip_pieces {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    (∀ a b : Phase × Phase, dist (sdkPsi g Φ s a) (sdkPsi g Φ s b) ≤ (C * C) * dist a b) ∧
    (∀ a b : Phase × Phase, dist (sdkX Φ s a) (sdkX Φ s b) ≤ (2 * C) * dist a b) ∧
    (∀ a b : Phase × Phase, dist (sdkE χ d g Φ s a) (sdkE χ d g Φ s b) ≤ (C * C) * dist a b) := by
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [dist_eq_norm]
    have h1 := hD.score_lip s hs (Φ s 0 a.1) (Φ s 0 b.1)
    have h2 := sdk_flow_lip hD hs a.1 b.1
    have h3 := sdk_dist_fst' a b
    calc ‖velocityScore g s (Φ s 0 a.1) - velocityScore g s (Φ s 0 b.1)‖
        ≤ C * dist (Φ s 0 a.1) (Φ s 0 b.1) := h1
      _ ≤ C * (C * dist a.1 b.1) := mul_le_mul_of_nonneg_left h2 hC
      _ ≤ C * (C * dist a b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC) hC
      _ = (C * C) * dist a b := by ring
  · rw [dist_eq_norm]
    have e : (position (Φ s 0 a.1) - position (Φ s 0 a.2)) -
        (position (Φ s 0 b.1) - position (Φ s 0 b.2)) =
        (position (Φ s 0 a.1) - position (Φ s 0 b.1)) -
          (position (Φ s 0 a.2) - position (Φ s 0 b.2)) := by abel
    have hP : ∀ u v : Phase, dist (position (Φ s 0 u)) (position (Φ s 0 v)) ≤ C * dist u v :=
      fun u v => le_trans (sdk_dist_fst' (Φ s 0 u) (Φ s 0 v)) (sdk_flow_lip hD hs u v)
    change ‖sdkX Φ s a - sdkX Φ s b‖ ≤ _
    unfold sdkX
    rw [e]
    calc ‖(position (Φ s 0 a.1) - position (Φ s 0 b.1)) -
          (position (Φ s 0 a.2) - position (Φ s 0 b.2))‖
        ≤ ‖position (Φ s 0 a.1) - position (Φ s 0 b.1)‖ +
            ‖position (Φ s 0 a.2) - position (Φ s 0 b.2)‖ := norm_sub_le _ _
      _ = dist (position (Φ s 0 a.1)) (position (Φ s 0 b.1)) +
            dist (position (Φ s 0 a.2)) (position (Φ s 0 b.2)) := by
          rw [dist_eq_norm, dist_eq_norm]
      _ ≤ C * dist a.1 b.1 + C * dist a.2 b.2 :=
          add_le_add (hP a.1 b.1) (hP a.2 b.2)
      _ ≤ C * dist a b + C * dist a b :=
          add_le_add (mul_le_mul_of_nonneg_left (sdk_dist_fst' a b) hC)
            (mul_le_mul_of_nonneg_left (sdk_dist_snd' a b) hC)
      _ = (2 * C) * dist a b := by ring
  · rw [dist_eq_norm]
    have h1 := hD.field_lip s hs (position (Φ s 0 a.1)) (position (Φ s 0 b.1))
    have h2 := sdk_flow_lip hD hs a.1 b.1
    have h3 := sdk_dist_fst' (Φ s 0 a.1) (Φ s 0 b.1)
    have h4 : ‖position (Φ s 0 a.1) - position (Φ s 0 b.1)‖ ≤ C * dist a b := by
      rw [← dist_eq_norm]
      exact le_trans h3 (le_trans h2 (mul_le_mul_of_nonneg_left (sdk_dist_fst' a b) hC))
    unfold sdkE
    calc ‖regularisedRieszField 2 χ d g s (position (Φ s 0 a.1)) -
          regularisedRieszField 2 χ d g s (position (Φ s 0 b.1))‖
        ≤ C * ‖position (Φ s 0 a.1) - position (Φ s 0 b.1)‖ := h1
      _ ≤ C * (C * dist a b) := mul_le_mul_of_nonneg_left h4 hC
      _ = (C * C) * dist a b := by ring

end RieszChaos.ProofsB
