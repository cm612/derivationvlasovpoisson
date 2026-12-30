module

public import RieszChaos.ProofsB.SoftReverse.Sds1Flow
public import RieszChaos.ProofsB.SoftReverse.Sds1Lin
public import RieszChaos.ProofsB.SoftReverse.Sde3Bound
public import RieszChaos.ProofsB.SoftReverse.Sde3Pdiff
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.SdkWk2

/-! # Continuity and boundedness of `sdeErr` in the configuration (prefix `sds1_`, step F3)

For `s ∈ [0,T)` and a `C¹` kernel `Q` (bounded, with bounded derivative), the map `ξ ↦ sdeErr s Q ξ`
is continuous on `Config N`, hence measurable, and it is bounded by a constant depending on `N`, `d`, `Q`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- `(z, v) ↦ sdeD1 Q z w v` is jointly continuous for a `C¹` kernel. -/
lemma sds1_sdeD1_apply_cont {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Continuous (fun x : Phase × Phase × Phase => sdeD1 Q x.1 x.2.1 x.2.2) := by
  have hdiff : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) := hQ.differentiable one_ne_zero
  have hfd : Continuous (fun p : Phase × Phase => fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv one_ne_zero
  have heq : (fun x : Phase × Phase × Phase => sdeD1 Q x.1 x.2.1 x.2.2)
      = fun x => fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (x.1, x.2.1) ((x.2.2, 0) : Phase × Phase) := by
    funext x
    exact (sde3_fderiv_inl Q hdiff x.1 x.2.1 x.2.2).symm
  rw [heq]
  exact (hfd.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
    ((continuous_snd.comp continuous_snd).prodMk continuous_const)

/-- `sdeE` is continuous in the phase variable for `s ∈ [0,T)`. -/
lemma sds1_sdeE_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ Ico 0 T) :
    Continuous (fun z : Phase => sdeE χ d g Φ s z) := by
  have hsI : s ∈ softTimeInterval T := ⟨hs.1, hs.2.le⟩
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    have heq : (fun z : Phase => sdeE χ d g Φ 0 z) = fun z : Phase =>
        (((0 : Pos), regularisedRieszField 2 χ d g 0 (position (Φ 0 0 z))) : Phase) := by
      funext z
      unfold sdeE
      rw [sds1_fderiv_zero_apply hD]
    rw [heq]
    exact sds1_vecE_cont hD hsI
  · have hsO : s ∈ Ioo 0 T := ⟨hpos, hs.2⟩
    have hmap : Continuous (fun z : Phase => ((s, Φ s 0 z) : ℝ × Phase)) :=
      continuous_const.prodMk (sds1_fwd_lip hD hsI).continuous
    have hJ : ContinuousOn (fun z : Phase =>
        fderiv ℝ (fun q : ℝ × Phase => Φ 0 q.1 q.2) (s, Φ s 0 z)) univ :=
      (sds1_fderiv_cont hD).comp hmap.continuousOn (fun z _ => Set.mk_mem_prod hsO (mem_univ _))
    have hv : ContinuousOn (fun z : Phase => (((0 : ℝ), (((0 : Pos),
        regularisedRieszField 2 χ d g s (position (Φ s 0 z))) : Phase)) : ℝ × Phase)) univ :=
      (continuous_const.prodMk (sds1_vecE_cont hD hsI)).continuousOn
    have key := ContinuousOn.clm_apply hJ hv
    rw [continuousOn_univ] at key
    convert key using 1
    funext z
    unfold sdeE
    rw [sds1_fderiv_apply_eq hD hsO]

/-- Operator bound of the derivative of the backward flow, for every `s ∈ [0,T]`. -/
lemma sds1_sdeK_norm_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z w : Phase) :
    ‖sdeK χ d g Φ s z w‖ ≤ C * (C * (1 / d ^ 2) + C) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hd := hD.d_pos
  unfold sdeK
  have hL := sds1_fderiv_flow_le hD hs (Φ s 0 z)
  have hK : ‖regularisedKernel 2 χ d (sdyX Φ s z w)‖ ≤ C * (1 / d ^ 2) :=
    (hD.ker _).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd _) hC0)
  have hE : ‖regularisedRieszField 2 χ d g s (position (Φ s 0 z))‖ ≤ C := hD.field s hs _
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

/-- Operator bound of the field term `sdeE`, for every `s ∈ [0,T]`. -/
lemma sds1_sdeE_norm_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    ‖sdeE χ d g Φ s z‖ ≤ C * C := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  unfold sdeE
  have hL := sds1_fderiv_flow_le hD hs (Φ s 0 z)
  have hE : ‖regularisedRieszField 2 χ d g s (position (Φ s 0 z))‖ ≤ C := hD.field s hs _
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

/-- The symmetrised kernel `sdeTQ` is jointly continuous in `(z,z')`. -/
lemma sds1_TQ_cont {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ}
    {s B : ℝ} (hWc : Continuous (fun p : Phase × Phase => W s p.1 p.2))
    (hWB : ∀ a b, |W s a b| ≤ B) {Q : Phase → Phase → ℝ}
    (hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2)) {M : ℝ} (hQB : ∀ a b, |Q a b| ≤ M) :
    Continuous (fun p : Phase × Phase => sdeTQ μ W s Q p.1 p.2) := by
  have h1 : Continuous (fun q : (Phase × Phase) × Phase => W s q.2 q.1.1) :=
    hWc.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun q : (Phase × Phase) × Phase => Q q.2 q.1.2) :=
    hQc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have h3 : Continuous (fun q : (Phase × Phase) × Phase => Q q.1.1 q.2) :=
    hQc.comp (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)
  have h4 : Continuous (fun q : (Phase × Phase) × Phase => W s q.2 q.1.2) :=
    hWc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hF : Continuous (fun q : (Phase × Phase) × Phase =>
      W s q.2 q.1.1 * Q q.2 q.1.2 + Q q.1.1 q.2 * W s q.2 q.1.2) :=
    (h1.mul h2).add (h3.mul h4)
  have hb : ∀ x ∈ (univ : Set (Phase × Phase)), ∀ w : Phase,
      |W s w x.1 * Q w x.2 + Q x.1 w * W s w x.2| ≤ B * M + M * B := by
    intro x _ w
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (sds1_abs_mul_le (hWB w x.1) (hQB w x.2))
      (sds1_abs_mul_le (hQB x.1 w) (hWB w x.2))
  have hc := sde3_continuousOn_integral (X := Phase × Phase) univ μ
    (F := fun x w => W s w x.1 * Q w x.2 + Q x.1 w * W s w x.2) (M := B * M + M * B)
    (hF.continuousOn) hb
  rw [continuousOn_univ] at hc
  unfold sdeTQ
  exact hc

/-- The pair statistic of a jointly continuous kernel is continuous in the configuration. -/
lemma sds1_pKA_cont_xi {N : ℕ} {G : Phase → Phase → ℝ}
    (hG : Continuous (fun p : Phase × Phase => G p.1 p.2)) :
    Continuous (fun ξ : Config N => pairKernelAverage G ξ) := by
  unfold pairKernelAverage
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact hG.comp (Continuous.prodMk (continuous_apply i) (continuous_apply j) :
      Continuous fun ξ : Config N => (ξ i, ξ j))
  · simp only [hij, ite_false]
    exact continuous_const

/-- **F3.** `ξ ↦ sdeErr s Q ξ` is continuous for `s ∈ [0,T)` and `Q` of class `C¹`. -/
lemma sds1_sdeErr_cont_xi {N : ℕ} {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ Ico 0 T)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ} {B : ℝ}
    (hWc : Continuous (fun p : Phase × Phase => W s p.1 p.2))
    (hWB : ∀ a b, |W s a b| ≤ B) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {M : ℝ} (hQB : ∀ a b, |Q a b| ≤ M) :
    Continuous (fun ξ : Config N => sdeErr χ d g Φ μ W s Q ξ) := by
  unfold sdeErr
  have hK := sds1_sdeK_cont hD hs
  have hE := sds1_sdeE_cont hD hs
  have hd := sds1_sdeD1_apply_cont hQ
  have t1 : Continuous (fun ξ : Config N => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ Finset.univ.erase i, sdeD1 Q (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k))) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ?_
    have hm : Continuous fun ξ : Config N => ((ξ i, ξ j, sdeK χ d g Φ s (ξ i) (ξ k)) : Phase × Phase × Phase) :=
      (continuous_apply i).prodMk ((continuous_apply j).prodMk
        (hK.comp (Continuous.prodMk (continuous_apply i) (continuous_apply k) :
          Continuous fun ξ : Config N => (ξ i, ξ k))))
    exact hd.comp hm
  have t2 : Continuous (fun ξ : Config N => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      sdeD1 Q (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i))) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hm : Continuous fun ξ : Config N => ((ξ i, ξ j, sdeE χ d g Φ s (ξ i)) : Phase × Phase × Phase) :=
      (continuous_apply i).prodMk ((continuous_apply j).prodMk
        (hE.comp (continuous_apply i)))
    exact hd.comp hm
  have t3 := sds1_pKA_cont_xi (N := N) (G := sdeTQ μ W s Q) (sds1_TQ_cont hWc hWB hQ.continuous hQB)
  exact (((continuous_const.mul t1).sub (continuous_const.mul t2)).add t3).add continuous_const

end RieszChaos.ProofsB
