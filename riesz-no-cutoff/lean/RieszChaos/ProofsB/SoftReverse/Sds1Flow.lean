module

public import RieszChaos.ProofsB.SoftReverse.Sde3Bound
public import RieszChaos.ProofsB.SoftReverse.Sde3Pdiff
public import RieszChaos.ProofsB.SoftReverse.Sdu2
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.SdkWk2
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.M2TruncatedL2Reduction

/-! # Flow and kernel continuity for the error functional `sdeErr` (prefix `sds1_`)

* `sds1_fderiv_flow_le`: the spatial derivative of `Φ_{0,s}` is bounded by `C` for every `s ∈ [0,T]`
  (Lipschitz flow, no differentiability needed);
* `sds1_kernel_cont`: the cutoff kernel `regularisedKernel 2 χ R` is continuous for `R > 0`;
* `sds1_sdeK_cont`, `sds1_sdeE_cont`: `(z,w) ↦ sdeK s z w` and `z ↦ sdeE s z` are continuous for `s ∈ [0,T)`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The flow `z ↦ Φ_{0,s} z` is Lipschitz with constant `C`, for `s ∈ [0,T]`. -/
lemma sds1_flow_lip {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    LipschitzWith C.toNNReal (fun z : Phase => Φ 0 s z) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.coe_toNNReal _ hC0]
  exact hD.flow_lip 0 h0 s hs z z'

/-- The forward flow `z ↦ Φ_{s,0} z` is Lipschitz with constant `C`, for `s ∈ [0,T]`. -/
lemma sds1_fwd_lip {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    LipschitzWith C.toNNReal (fun z : Phase => Φ s 0 z) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.coe_toNNReal _ hC0]
  exact hD.flow_lip s hs 0 h0 z z'

/-- Uniform bound on the spatial derivative of the backward flow, for every `s ∈ [0,T]`. -/
lemma sds1_fderiv_flow_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (y : Phase) :
    ‖fderiv ℝ (fun z : Phase => Φ 0 s z) y‖ ≤ C := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have h := norm_fderiv_le_of_lipschitz ℝ (sds1_flow_lip hD hs) (x₀ := y)
  rwa [Real.coe_toNNReal _ hC0] at h

/-- The cutoff kernel `K^R = (1 - χ(|x|/R)) K` is continuous for `R > 0`. -/
lemma sds1_kernel_cont {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Continuous (regularisedKernel 2 χ R) := by
  have hfun : regularisedKernel 2 χ R = fun y : Pos => (1 - χ (‖y‖ / R)) • rieszKernel 2 y := by
    funext y
    exact regularisedKernel_of_pos hR y
  rw [continuous_iff_continuousAt]
  intro x
  rw [hfun]
  by_cases hx : x = 0
  · subst hx
    have hev : (fun y : Pos => (1 - χ (‖y‖ / R)) • rieszKernel 2 y) =ᶠ[𝓝 (0 : Pos)]
        fun _ => (0 : Pos) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Pos) hR] with y hy
      have hy' : ‖y‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hy
      have h1 : χ (‖y‖ / R) = 1 := hχ.eq_one _ (by positivity) ((div_le_one hR).2 hy'.le)
      simp [h1]
    exact continuousAt_const.congr hev.symm
  · have hpos : 0 < ‖x‖ / R := div_pos (norm_pos_iff.2 hx) hR
    have hχc : ContinuousAt χ (‖x‖ / R) :=
      (hχ.contDiffOn.continuousOn).continuousAt (Ici_mem_nhds hpos)
    have h1 : ContinuousAt (fun y : Pos => χ (‖y‖ / R)) x :=
      ContinuousAt.comp (f := fun y : Pos => ‖y‖ / R) hχc
        ((continuous_norm.div_const R).continuousAt (x := x))
    have hrk : (fun y : Pos => rieszKernel 2 y) =ᶠ[𝓝 x]
        fun y : Pos => (‖y‖ ^ (-(1 + (2 : ℝ)))) • y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      have hy' : y ≠ 0 := hy
      simp [rieszKernel, hy']
    have h2 : ContinuousAt (fun y : Pos => rieszKernel 2 y) x :=
      ContinuousAt.congr
        ((ContinuousAt.rpow_const continuous_norm.continuousAt
          (Or.inl (norm_ne_zero_iff.2 hx))).smul continuousAt_id) hrk.symm
    exact (continuousAt_const.sub h1).smul h2

/-- The forward flow derivative pairing: `D_y Φ_{0,s}(y) u = D Φ_{0,·}(s,y)(0,u)`. -/
lemma sds1_fderiv_apply_eq {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (y u : Phase) :
    fderiv ℝ (fun z : Phase => Φ 0 s z) y u
      = fderiv ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2) (s, y) (0, u) := by
  have hG : HasFDerivAt (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2) (s, y)) (s, y) :=
    ((hD.frame.contDiffOn_backward.contDiffAt (sde_mem_nhds_Ioo hs y)).differentiableAt
      (by simp)).hasFDerivAt
  have hF : HasFDerivAt (fun z : Phase => Φ 0 s z)
      ((fderiv ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2) (s, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase)) y :=
    HasFDerivAt.comp y hG (hasFDerivAt_prodMk_right s y)
  rw [hF.fderiv]
  rfl

/-- Joint continuity of the derivative of the backward flow in `(s,y)` on `(0,T) × Phase`. -/
lemma sds1_fderiv_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase => Φ 0 q.1 q.2) p)
      (Ioo 0 T ×ˢ (univ : Set Phase)) :=
  (hD.frame.contDiffOn_backward.mono (Set.prod_mono Ioo_subset_Icc_self subset_rfl)).continuousOn_fderiv_of_isOpen
    (isOpen_Ioo.prod isOpen_univ) le_rfl

/-- Continuity of the forward flow and of the field in the space variable. -/
lemma sds1_field_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun x : Pos => regularisedRieszField 2 χ d g s x) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y => ?_).continuous
  rw [Real.coe_toNNReal _ hC0, dist_eq_norm, dist_eq_norm]
  exact hD.field_lip s hs x y

/-- The identity flow at time `0`: the derivative of `Φ_{0,0}` is the identity. -/
lemma sds1_fderiv_zero_apply {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (y u : Phase) :
    fderiv ℝ (fun z : Phase => Φ 0 0 z) y u = u := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hid : (fun z : Phase => Φ 0 0 z) = fun z => z := funext fun z => hD.frame.identity 0 h0 z
  rw [hid]
  simp

/-- The phase vector `(0, K^R(X_{s}(z,w)) - E_s(x_z))` of `sdeK` is continuous in `(z,w)`. -/
lemma sds1_vec_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun p : Phase × Phase => (((0 : Pos), regularisedKernel 2 χ d (sdyX Φ s p.1 p.2)
      - regularisedRieszField 2 χ d g s (position (Φ s 0 p.1))) : Phase)) := by
  have hpos : Continuous (fun z : Phase => position (Φ s 0 z)) :=
    continuous_fst.comp (sds1_fwd_lip hD hs).continuous
  have hX : Continuous (fun p : Phase × Phase => sdyX Φ s p.1 p.2) := by
    unfold sdyX
    exact (hpos.comp continuous_fst).sub (hpos.comp continuous_snd)
  have hK : Continuous (fun p : Phase × Phase => regularisedKernel 2 χ d (sdyX Φ s p.1 p.2)) :=
    (sds1_kernel_cont hD.cutoff hD.d_pos).comp hX
  have hE : Continuous (fun p : Phase × Phase =>
      regularisedRieszField 2 χ d g s (position (Φ s 0 p.1))) :=
    (sds1_field_cont hD hs).comp (hpos.comp continuous_fst)
  exact continuous_const.prodMk (hK.sub hE)

/-- The same vector with the time component `0 : ℝ` in front, as an element of `ℝ × Phase`. -/
lemma sds1_vec'_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun p : Phase × Phase => ((0 : ℝ), (((0 : Pos), regularisedKernel 2 χ d
      (sdyX Φ s p.1 p.2) - regularisedRieszField 2 χ d g s (position (Φ s 0 p.1))) : Phase))) :=
  continuous_const.prodMk (sds1_vec_cont hD hs)

/-- `sdeE` as a function of the phase variable is continuous. -/
lemma sds1_vecE_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun z : Phase => (((0 : Pos), regularisedRieszField 2 χ d g s (position (Φ s 0 z))) : Phase)) := by
  have hpos : Continuous (fun z : Phase => position (Φ s 0 z)) :=
    continuous_fst.comp (sds1_fwd_lip hD hs).continuous
  exact continuous_const.prodMk ((sds1_field_cont hD hs).comp hpos)

/-- `sdeK` is jointly continuous for `s ∈ [0,T)`. -/
lemma sds1_sdeK_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ Ico 0 T) :
    Continuous (fun p : Phase × Phase => sdeK χ d g Φ s p.1 p.2) := by
  have hsI : s ∈ softTimeInterval T := ⟨hs.1, hs.2.le⟩
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    have heq : (fun p : Phase × Phase => sdeK χ d g Φ 0 p.1 p.2) =
        fun p : Phase × Phase => ((0 : Pos), regularisedKernel 2 χ d (sdyX Φ 0 p.1 p.2)
          - regularisedRieszField 2 χ d g 0 (position (Φ 0 0 p.1))) := by
      funext p
      unfold sdeK
      rw [sds1_fderiv_zero_apply hD]
    rw [heq]
    exact sds1_vec_cont hD hsI
  · have hsO : s ∈ Ioo 0 T := ⟨hpos, hs.2⟩
    have hmap : Continuous (fun p : Phase × Phase => ((s, Φ s 0 p.1) : ℝ × Phase)) :=
      continuous_const.prodMk ((sds1_fwd_lip hD hsI).continuous.comp continuous_fst)
    have hJ : ContinuousOn (fun p : Phase × Phase =>
        fderiv ℝ (fun q : ℝ × Phase => Φ 0 q.1 q.2) (s, Φ s 0 p.1)) univ :=
      (sds1_fderiv_cont hD).comp hmap.continuousOn (fun p _ => Set.mk_mem_prod hsO (mem_univ _))
    have key := ContinuousOn.clm_apply hJ (sds1_vec'_cont hD hsI).continuousOn
    rw [continuousOn_univ] at key
    convert key using 1
    funext p
    unfold sdeK
    rw [sds1_fderiv_apply_eq hD hsO]

end RieszChaos.ProofsB
