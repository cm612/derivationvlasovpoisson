module

public import RieszChaos.ProofsB.SoftReverse.SdoMain
public import RieszChaos.ProofsB.SoftReverse.SdkWk2
public import RieszChaos.ProofsB.SoftReverse.SdkRow3
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.Sdk2BT
public import RieszChaos.ProofsB.SoftReverse.SdkCen1
public import RieszChaos.Proofs.BeOpenPos

/-! # The kernel record `SdoKer` and the operator record for `sdyW` (prefix `sdk2_`, items (C), (D)) -/

@[expose] public section

open MeasureTheory Set
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- (C): one constant `C'` for all the properties of `sdyW` required by `SdoKer`. -/
theorem sdk2_ker (C : ℝ) : ∃ C' : ℝ, 1 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → SdoKer C' d T (vlasovMeasure g 0) (sdyW χ d g Φ) := by
  obtain ⟨CW, hCW0, hW⟩ := sdk_W_bound C
  obtain ⟨CR, hCR0, hR⟩ := sdk_rowcol C
  obtain ⟨CT, hCT0, hT⟩ := sdk_B_time C
  have hM : max CW CR ≤ max (max CW CR) (max CT 1) := le_max_left _ _
  have hMT : max CT 1 ≤ max (max CW CR) (max CT 1) := le_max_right _ _
  have hCWm : CW ≤ max (max CW CR) (max CT 1) := le_trans (le_max_left CW CR) hM
  have hCRm : CR ≤ max (max CW CR) (max CT 1) := le_trans (le_max_right CW CR) hM
  have hCTm : CT ≤ max (max CW CR) (max CT 1) := le_trans (le_max_left CT 1) hMT
  refine ⟨max (max CW CR) (max CT 1), le_trans (le_max_right CT 1) hMT, ?_⟩
  intro d T χ g Φ hD
  have hd := hD.d_pos
  refine
    { C'_one := le_trans (le_max_right CT 1) hMT
      d_pos := hd
      d_le := hD.d_le
      T_pos := hD.T_pos
      T_le := by nlinarith [hD.C_one, hD.T_pos, hD.T_small]
      wk := sdk_WKernel hD
      sup := fun s hs z z' => (hW d T χ g Φ hD s hs z z').2.trans
        (div_le_div_of_nonneg_right hCWm (sq_nonneg d))
      row := fun s hs z => ((hR d T χ g Φ hD s hs).1 z).trans hCRm
      col := fun s hs z' => ((hR d T χ g Φ hD s hs).2.1 z').trans hCRm
      time := fun s hs t ht z z' =>
        (((hT d T χ g Φ hD s hs t ht z z').1).trans (div_le_div_of_nonneg_right hCTm hd.le)) }

/-- (D): the operator record for `sdyW`, with a constant depending only on `C`. -/
theorem sdk2_ops (C : ℝ) : ∃ C'' : ℝ, ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
      Nonempty (SdyOps C'' d T (vlasovMeasure g 0) (sdyW χ d g Φ)) := by
  obtain ⟨C', hC'1, hker⟩ := sdk2_ker C
  obtain ⟨C'', hops⟩ := sdo_ops C'
  refine ⟨C'', fun d T χ g Φ hD => ?_⟩
  have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  haveI : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont hD h0).measurable (hD.pos 0 h0)
  exact hops d T (vlasovMeasure g 0) (sdyW χ d g Φ) (hker d T χ g Φ hD)

end RieszChaos.ProofsB
