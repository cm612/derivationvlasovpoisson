module

public import RieszChaos.ProofsB.SoftReverse.SdeXi
public import RieszChaos.ProofsB.SoftReverse.SdkBound

/-! # Flow bounds and continuity of the Vlasov coordinates (prefix `sde3_`, steps T1 and T5)

* `sde3_flow_fderiv_le`: the spatial derivative of `Φ_{0,s}` is bounded by `C` (Lipschitz flow);
* `sde3_sdeK_norm_le`, `sde3_sdeE_norm_le`: bounds of the kernels `sdeK`, `sdeE`;
* `sde3_xi_zero`: `ξ_0(Z) = Z`;
* `sde3_xi_continuousOn`: `s ↦ ξ_s(Z)` is continuous on the closed interval `[0,T]`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The spatial derivative of the backward flow at an interior time is bounded by `C`. -/
lemma sde3_flow_fderiv_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (y : Phase) :
    ‖fderiv ℝ (fun z : Phase => Φ 0 s z) y‖ ≤ C := by
  have hsI : s ∈ softTimeInterval T := Ioo_subset_Icc_self hs
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hG : HasFDerivAt (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2) (s, y)) (s, y) :=
    ((hD.frame.contDiffOn_backward.contDiffAt (sde_mem_nhds_Ioo hs y)).differentiableAt
      (by simp)).hasFDerivAt
  have hF : HasFDerivAt (fun z : Phase => Φ 0 s z)
      ((fderiv ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) y :=
    HasFDerivAt.comp y hG (hasFDerivAt_prodMk_right s y)
  have hlip : ∀ᶠ z in 𝓝 y, ‖Φ 0 s z - Φ 0 s y‖ ≤ C * ‖z - y‖ :=
    Eventually.of_forall fun z => by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hD.flow_lip 0 h0 s hsI z y
  rw [hF.fderiv]
  exact hF.le_of_lip' hC0 hlip

/-- Bound of the kernel `sdeK` at interior times. -/
lemma sde3_sdeK_norm_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (z w : Phase) :
    ‖sdeK χ d g Φ s z w‖ ≤ C * (C * (1 / d ^ 2) + C) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hsI : s ∈ softTimeInterval T := Ioo_subset_Icc_self hs
  have hd := hD.d_pos
  unfold sdeK
  have hL := sde3_flow_fderiv_le hD hs (Φ s 0 z)
  have hK : ‖regularisedKernel 2 χ d (sdyX Φ s z w)‖ ≤ C * (1 / d ^ 2) :=
    (hD.ker _).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd _) hC0)
  have hE : ‖regularisedRieszField 2 χ d g s (position (Φ s 0 z))‖ ≤ C := hD.field s hsI _
  have hv : ‖((0 : Pos), regularisedKernel 2 χ d (sdyX Φ s z w)
      - regularisedRieszField 2 χ d g s (position (Φ s 0 z)))‖ ≤ C * (1 / d ^ 2) + C := by
    rw [Prod.norm_def]
    simp only [norm_zero]
    refine (max_le (by positivity) ?_)
    exact (norm_sub_le _ _).trans (add_le_add hK hE)
  calc ‖(fderiv ℝ (fun y => Φ 0 s y) (Φ s 0 z))
        ((0 : Pos), regularisedKernel 2 χ d (sdyX Φ s z w)
          - regularisedRieszField 2 χ d g s (position (Φ s 0 z)))‖
      ≤ ‖fderiv ℝ (fun y => Φ 0 s y) (Φ s 0 z)‖ * ‖((0 : Pos), regularisedKernel 2 χ d (sdyX Φ s z w)
          - regularisedRieszField 2 χ d g s (position (Φ s 0 z)))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (C * (1 / d ^ 2) + C) := mul_le_mul hL hv (norm_nonneg _) hC0

/-- Bound of the field `sdeE` at interior times. -/
lemma sde3_sdeE_norm_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (z : Phase) :
    ‖sdeE χ d g Φ s z‖ ≤ C * C := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hsI : s ∈ softTimeInterval T := Ioo_subset_Icc_self hs
  unfold sdeE
  have hL := sde3_flow_fderiv_le hD hs (Φ s 0 z)
  have hE : ‖regularisedRieszField 2 χ d g s (position (Φ s 0 z))‖ ≤ C := hD.field s hsI _
  have hv : ‖((0 : Pos), regularisedRieszField 2 χ d g s (position (Φ s 0 z)))‖ ≤ C := by
    rw [Prod.norm_def]
    simp only [norm_zero]
    exact max_le hC0 hE
  calc ‖(fderiv ℝ (fun y => Φ 0 s y) (Φ s 0 z))
        ((0 : Pos), regularisedRieszField 2 χ d g s (position (Φ s 0 z)))‖
      ≤ ‖fderiv ℝ (fun y => Φ 0 s y) (Φ s 0 z)‖ *
          ‖((0 : Pos), regularisedRieszField 2 χ d g s (position (Φ s 0 z)))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * C := mul_le_mul hL hv (norm_nonneg _) hC0

/-- The Vlasov coordinates at time `0` are the configuration itself. -/
lemma sde3_xi_zero {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} (hD : SdyData C d T χ g Φ)
    (hS : IsRegularisedParticleFlow χ d S) (Z : Config N) : sdeξ Φ S 0 Z = Z := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  funext i
  unfold sdeξ
  rw [hS.zero Z, hD.frame.identity 0 h0]

/-- Continuity of the Vlasov coordinates on the closed interval `[0,T]`. -/
lemma sde3_xi_continuousOn {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} (hD : SdyData C d T χ g Φ)
    (hS : IsRegularisedParticleFlow χ d S) (Z : Config N) :
    ContinuousOn (fun s => sdeξ Φ S s Z) (softTimeInterval T) := by
  refine continuousOn_pi.2 fun i => ?_
  have hSc : Continuous (fun s : ℝ => S s Z i) :=
    (continuous_apply i).comp (continuous_iff_continuousAt.2 fun s => (hS.deriv s Z).continuousAt)
  have hmap : ContinuousOn (fun s : ℝ => (s, S s Z i)) (softTimeInterval T) :=
    (continuous_id.prodMk hSc).continuousOn
  exact hD.frame.contDiffOn_backward.continuousOn.comp hmap (fun s hs => ⟨hs, mem_univ _⟩)

end RieszChaos.ProofsB
