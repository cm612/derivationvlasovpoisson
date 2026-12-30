module

public import RieszChaos.ProofsB.SoftReverse.SdeDefs
public import RieszChaos.ProofsB.SoftReverse.SdkDiff1
public import RieszChaos.Proofs.BeApplyCent

/-! # Physical coordinates at time `s` (prefix `sde5_`, item P1)

Pointwise identities: with `ξ = Φ 0 s z` and `Qs z w = Q (Φ 0 s z) (Φ 0 s w)`,
`D₁Q(ξ_i,ξ_j)(sdeK s ξ_i ξ_k) = ⟪γ(z_i,z_j), L(z_i,z_k)⟫` and the same for `sdeE`, where
`γ = beG Qs` and `L = regularisedForceKernel 2 χ d g s`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The kernel `Q` transported to physical coordinates at time `s`. -/
noncomputable def sde5Qs (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Q : Phase → Phase → ℝ) :
    Phase → Phase → ℝ :=
  fun z w => Q (Φ 0 s z) (Φ 0 s w)

/-- Inverse flow identity `Φ 0 s (Φ s 0 z) = z`. -/
lemma sde5_back_forth {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    Φ 0 s (Φ s 0 z) = z := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  rw [hD.frame.composition 0 h0 s hs 0 h0 z, hD.frame.identity 0 h0 z]

/-- Inverse flow identity `Φ s 0 (Φ 0 s z) = z`. -/
lemma sde5_forth_back {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    Φ s 0 (Φ 0 s z) = z := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  rw [hD.frame.composition s hs 0 h0 s hs z, hD.frame.identity s hs z]

/-- The backward flow `z ↦ Φ 0 s z` is `C¹`. -/
lemma sde5_backward_contDiff {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) : ContDiff ℝ 1 (fun z : Phase => Φ 0 s z) := by
  have hmap : ContDiff ℝ 1 (fun z : Phase => (s, z)) := contDiff_const.prodMk contDiff_id
  have hc : ContDiffOn ℝ 1 (fun z : Phase => Φ 0 s z) univ :=
    hD.frame.contDiffOn_backward.comp hmap.contDiffOn (fun z _ => ⟨hs, mem_univ _⟩)
  exact contDiffOn_univ.mp hc

/-- The velocity gradient is the derivative along the velocity directions:
`D_z Q(·,w)(z)(0,u) = ⟪∇_v Q(z,w), u⟫`. -/
lemma sde5_fderiv_vel (P : Phase → Phase → ℝ)
    (hP : ContDiff ℝ 1 (fun p : Phase × Phase => P p.1 p.2)) (w z : Phase) (u : Pos) :
    fderiv ℝ (fun a : Phase => P a w) z (0, u) = ⟪beG P z w, u⟫_ℝ := by
  have hF : Differentiable ℝ (fun a : Phase => P a w) :=
    (hP.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hσ : HasFDerivAt (fun v : Pos => ((z.1, v) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have key := (hF (z.1, z.2)).hasFDerivAt.comp z.2 hσ
  have hd : fderiv ℝ (fun v : Pos => P (z.1, v) w) z.2 u
      = fderiv ℝ (fun a : Phase => P a w) z (0, u) := by
    change fderiv ℝ ((fun a : Phase => P a w) ∘ Prod.mk z.1) z.2 u = _
    rw [key.fderiv]
    rfl
  unfold beG gradient
  rw [InnerProductSpace.toDual_symm_apply]
  exact hd.symm

/-- The transported kernel is `C¹` on phase pairs. -/
lemma sde5_Qs_contDiff {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    ContDiff ℝ 1 (fun p : Phase × Phase => sde5Qs Φ s Q p.1 p.2) := by
  have hB := sde5_backward_contDiff hD hs
  have hm : ContDiff ℝ 1 (fun p : Phase × Phase => (Φ 0 s p.1, Φ 0 s p.2)) :=
    (hB.comp contDiff_fst).prodMk (hB.comp contDiff_snd)
  exact hQ.comp hm

/-- Chain rule in the first mark: `D_z[Qs(·,w)](z) v = D_a[Q(·,Φ 0 s w)](Φ 0 s z) (D Φ 0 s z v)`. -/
lemma sde5_chain_first {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (w z v : Phase) :
    fderiv ℝ (fun a : Phase => sde5Qs Φ s Q a w) z v
      = fderiv ℝ (fun a : Phase => Q a (Φ 0 s w)) (Φ 0 s z)
          (fderiv ℝ (fun y : Phase => Φ 0 s y) z v) := by
  have hB := sde5_backward_contDiff hD hs
  have hQa : Differentiable ℝ (fun a : Phase => Q a (Φ 0 s w)) :=
    (hQ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hBd : DifferentiableAt ℝ (fun y : Phase => Φ 0 s y) z :=
    (hB.differentiable (by norm_num)) z
  have key := (hQa (Φ 0 s z)).hasFDerivAt.comp z hBd.hasFDerivAt
  have hsub : (fun a : Phase => sde5Qs Φ s Q a w)
      = (fun a : Phase => Q a (Φ 0 s w)) ∘ (fun y : Phase => Φ 0 s y) := rfl
  rw [hsub, key.fderiv]
  rfl

/-- The force kernel identity for `sdeK` in physical coordinates. -/
lemma sde5_sdeK_eq {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z w : Phase) :
    sdeK χ d g Φ s (Φ 0 s z) (Φ 0 s w)
      = fderiv ℝ (fun y : Phase => Φ 0 s y) z
          (0, regularisedForceKernel 2 χ d g s z w) := by
  unfold sdeK sdyX regularisedForceKernel
  rw [sde5_forth_back hD hs z, sde5_forth_back hD hs w]

/-- The field identity for `sdeE` in physical coordinates. -/
lemma sde5_sdeE_eq {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    sdeE χ d g Φ s (Φ 0 s z)
      = fderiv ℝ (fun y : Phase => Φ 0 s y) z (0, regularisedRieszField 2 χ d g s (position z)) := by
  unfold sdeE
  rw [sde5_forth_back hD hs z]

/-- P1 for the force kernel: `D₁Q(ξ_z, ξ_w)(sdeK s ξ_z ξ_w) = ⟪γ(z,w), L(z,w)⟫` with `ξ = Φ 0 s`. -/
theorem sde5_sdeD1_sdeK {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (z w : Phase) :
    sdeD1 Q (Φ 0 s z) (Φ 0 s w) (sdeK χ d g Φ s (Φ 0 s z) (Φ 0 s w))
      = ⟪beG (sde5Qs Φ s Q) z w, regularisedForceKernel 2 χ d g s z w⟫_ℝ := by
  rw [sde5_sdeK_eq hD hs z w]
  unfold sdeD1
  rw [← sde5_chain_first hD hs hQ w z, sde5_fderiv_vel (sde5Qs Φ s Q)
    (sde5_Qs_contDiff hD hs hQ) w z]

/-- P1 for the field: `D₁Q(ξ_z, ξ_w)(sdeE s ξ_z) = ⟪γ(z,w), E_s(x_z)⟫`. -/
theorem sde5_sdeD1_sdeE {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (z w : Phase) :
    sdeD1 Q (Φ 0 s z) (Φ 0 s w) (sdeE χ d g Φ s (Φ 0 s z))
      = ⟪beG (sde5Qs Φ s Q) z w, regularisedRieszField 2 χ d g s (position z)⟫_ℝ := by
  rw [sde5_sdeE_eq hD hs z]
  unfold sdeD1
  rw [← sde5_chain_first hD hs hQ w z, sde5_fderiv_vel (sde5Qs Φ s Q)
    (sde5_Qs_contDiff hD hs hQ) w z]

end RieszChaos.ProofsB
