module

public import RieszChaos.ProofsB.SoftReverse.Sde5Phys
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.SdkWk1

/-! # Bounds and measurability of the physical force and linearised kernels (prefix `sde5_`)

`L z w = regularisedForceKernel 2 χ d g s z w = K^d(x_z - x_w) - E_s(x_z)` and
`T z w = regularisedLinearisedKernel 2 χ d g s z w = ⟪ψ_s(z), L z w⟫`, uniformly in the data. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The force kernel is bounded: `‖L z w‖ ≤ C d⁻² + C`. -/
lemma sde5_L_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z w : Phase) :
    ‖regularisedForceKernel 2 χ d g s z w‖ ≤ C * (1 / d ^ 2) + C := by
  have hd := hD.d_pos
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hK : ‖regularisedKernel 2 χ d (position z - position w)‖ ≤ C * (1 / d ^ 2) :=
    (hD.ker _).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd _) hC0)
  have hE : ‖regularisedRieszField 2 χ d g s (position z)‖ ≤ C := hD.field s hs _
  unfold regularisedForceKernel
  calc ‖regularisedKernel 2 χ d (position z - position w) - regularisedRieszField 2 χ d g s (position z)‖
      ≤ ‖regularisedKernel 2 χ d (position z - position w)‖
          + ‖regularisedRieszField 2 χ d g s (position z)‖ := norm_sub_le _ _
    _ ≤ C * (1 / d ^ 2) + C := add_le_add hK hE

/-- The velocity score is bounded by `C`. -/
lemma sde5_score_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    ‖velocityScore g s z‖ ≤ C :=
  hD.score s hs z

/-- The linearised kernel is bounded: `‖T z w‖ ≤ C (C d⁻² + C)`. -/
lemma sde5_regLin_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z w : Phase) :
    ‖regularisedLinearisedKernel 2 χ d g s z w‖ ≤ C * (C * (1 / d ^ 2) + C) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  unfold regularisedLinearisedKernel
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul (sde5_score_bound hD hs z) (sde5_L_bound hD hs z w) (norm_nonneg _) hC0

/-- Continuity of the field `E_s` in the position (from the Lipschitz bound). -/
lemma sde5_field_continuous {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun x : Pos => regularisedRieszField 2 χ d g s x) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  refine LipschitzWith.continuous (K := ⟨C, hC0⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  exact hD.field_lip s hs x y

/-- The force kernel is jointly measurable on phase pairs. -/
lemma sde5_L_measurable {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Measurable (fun p : Phase × Phase => regularisedForceKernel 2 χ d g s p.1 p.2) := by
  have hGm : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hD.cutoff hD.d_pos
  have hK : Measurable (fun p : Phase × Phase => regularisedKernel 2 χ d (position p.1 - position p.2)) := by
    have h1 : Measurable (fun p : Phase × Phase => position p.1 - position p.2) :=
      (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
    exact hGm.comp h1
  have hE : Measurable (fun p : Phase × Phase => regularisedRieszField 2 χ d g s (position p.1)) :=
    (sde5_field_continuous hD hs).measurable.comp (measurable_fst.comp measurable_fst)
  exact hK.sub hE

/-- The linearised kernel is jointly measurable on phase pairs. -/
lemma sde5_regLin_measurable {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Measurable (fun p : Phase × Phase => regularisedLinearisedKernel 2 χ d g s p.1 p.2) := by
  have hS : Measurable (fun z : Phase => velocityScore g s z) :=
    (sdk_score_contDiff hD hs).continuous.measurable
  have hS' : Measurable (fun p : Phase × Phase => velocityScore g s p.1) :=
    hS.comp measurable_fst
  exact hS'.inner (sde5_L_measurable hD hs)

end RieszChaos.ProofsB
