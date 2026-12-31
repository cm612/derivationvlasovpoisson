module

public import RieszChaos.ProofsB.MaxwellLayer.MxrF4

/-! # The Riesz field of a rapidly decaying density family is a jet

For a family `g` with `MxrDecay T j g`, the Riesz field `x ↦ rieszField 2 (g s) x` is smooth in
position, jointly continuous in time and position, and its derivatives are bounded by a constant
times `s^j`. Composition with the position projection gives `MxrField`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- The Riesz convolution of a family is jointly continuous in time and position. -/
theorem mxr_fam_field_cont {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j) (m : ℕ) :
    ContinuousOn (fun p : ℝ × Pos => ∫ z : Pos,
        (iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)).smulRight (rieszKernel 2 z))
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  refine continuousOn_of_locally_continuousOn (fun q _ => ⟨univ ×ˢ Metric.ball q.2 1,
    isOpen_univ.prod Metric.isOpen_ball, ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, ?_⟩)
  exact (mxr_fam_field_ball_cont hT hg hCi0 hCi m q.2).mono (fun r hr => ⟨hr.1.1, hr.2.2⟩)

/-- The Riesz field of a family density is smooth in position for each admissible time. -/
theorem mxr_fam_phi_contDiff {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => ∫ w : Pos, spatialDensity g s (x - w) • rieszKernel 2 w) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hIv0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) :=
    integral_nonneg fun v => by positivity
  exact mxr_field_contDiff hα (mxr_fam_density_contDiff hg hCi0 hCi hs)
    (fun i => Ci i * s ^ j * ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
    (fun i => mul_nonneg (mul_nonneg (hCi0 i) (pow_nonneg hs.1 j)) hIv0)
    (fun i x => mxr_fam_density_decay hg hCi0 hCi hs i x)

/-- The derivatives of the Riesz field of a family are jointly continuous in time and position. -/
theorem mxr_fam_phi_cont {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j) (n : ℕ) :
    ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ n
        (fun z : Phase => (fun x : Pos => ∫ w : Pos, spatialDensity g p.1 (x - w) • rieszKernel 2 w)
          z.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hIv0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) :=
    integral_nonneg fun v => by positivity
  have hc := (mxr_fam_field_cont hT hg hCi0 hCi n).comp
    (f := fun p : ℝ × Phase => ((p.1, p.2.1) : ℝ × Pos))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    (fun (p : ℝ × Phase) (hp : p ∈ profileTimeInterval T ×ˢ (univ : Set Phase)) =>
      (⟨hp.1, mem_univ _⟩ : (p.1, p.2.1) ∈ profileTimeInterval T ×ˢ (univ : Set Pos)))
  have hc' : ContinuousOn (fun p : ℝ × Phase =>
      iteratedFDeriv ℝ n (fun x : Pos => ∫ w : Pos, spatialDensity g p.1 (x - w) • rieszKernel 2 w)
        p.2.1) (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    refine hc.congr (fun (p : ℝ × Phase) (hp : p ∈ profileTimeInterval T ×ˢ (univ : Set Phase)) => ?_)
    exact mxr_field_iteratedFDeriv_eq hα (mxr_fam_density_contDiff hg hCi0 hCi hp.1)
      (fun i => Ci i * p.1 ^ j * ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
      (fun i => mul_nonneg (mul_nonneg (hCi0 i) (pow_nonneg hp.1.1 j)) hIv0)
      (fun i x => mxr_fam_density_decay hg hCi0 hCi hp.1 i x) n p.2.1
  have hL := (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n => ContinuousLinearMap.fst ℝ Pos Pos)).continuous.comp_continuousOn hc'
  refine hL.congr (fun (p : ℝ × Phase) (hp : p ∈ profileTimeInterval T ×ˢ (univ : Set Phase)) => ?_)
  exact ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ Pos Pos)
    (mxr_fam_phi_contDiff hg hCi0 hCi hp.1) p.2 (by exact_mod_cast le_top)

/-- The derivative bound of the Riesz field of a family, with the `s^j` factor. -/
theorem mxr_fam_phi_bound {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ}
    (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (n : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ n
        (fun z' : Phase => (fun x : Pos => ∫ w : Pos, spatialDensity g s (x - w) • rieszKernel 2 w)
          z'.1) z‖ ≤
      Ci n * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
        ((∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-(2 : ℝ))) +
          ∫ z : Pos, (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ))) * s ^ j := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hIv0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) :=
    integral_nonneg fun v => by positivity
  have e := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ Pos Pos)
    (mxr_fam_phi_contDiff hg hCi0 hCi hs) (i := n) z (by exact_mod_cast le_top)
  have hb := mxr_field_iteratedFDeriv_bound hα (mxr_fam_density_contDiff hg hCi0 hCi hs)
    (fun i => Ci i * s ^ j * ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
    (fun i => mul_nonneg (mul_nonneg (hCi0 i) (pow_nonneg hs.1 j)) hIv0)
    (fun i x => mxr_fam_density_decay hg hCi0 hCi hs i x) n z.1
  have hcomp := mxr_norm_comp_fst_le (iteratedFDeriv ℝ n
    (fun x : Pos => ∫ w : Pos, spatialDensity g s (x - w) • rieszKernel 2 w) z.1)
  refine (le_of_eq (congrArg norm e)).trans (hcomp.trans (hb.trans (le_of_eq ?_)))
  ring

/-- The Riesz field of a family of densities, as a function of phase, is a jet of order `j`. -/
theorem mxr_field_jet {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hg : MxrDecay T j g) :
    MxrJet T j (fun s z => rieszField 2 g s (position z)) := by
  obtain ⟨Ci, hCi0, hCi⟩ := mxr_fam_bounds hg
  have hG : (fun s z => rieszField 2 g s (position z)) =
      fun s z => (fun x : Pos => ∫ w : Pos, spatialDensity g s (x - w) • rieszKernel 2 w) z.1 := by
    funext s z
    rw [rieszField_eq_conv]
    rfl
  rw [hG]
  have hK0 : 0 ≤ (∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-(2 : ℝ))) +
      ∫ z : Pos, (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ)) :=
    add_nonneg (setIntegral_nonneg measurableSet_ball
      fun z _ => Real.rpow_nonneg (norm_nonneg _) _) (integral_nonneg fun z => by positivity)
  have hIv0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) :=
    integral_nonneg fun v => by positivity
  refine ⟨fun s hs => (mxr_fam_phi_contDiff hg hCi0 hCi hs).comp contDiff_fst,
    fun n => mxr_fam_phi_cont hT hg hCi0 hCi n, fun n => ?_⟩
  refine ⟨0, Ci n * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
      ((∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-(2 : ℝ))) +
        ∫ z : Pos, (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ))),
      mul_nonneg (mul_nonneg (hCi0 n) hIv0) hK0, fun s hs z => ?_⟩
  dsimp only
  rw [pow_zero, mul_one]
  have hb := mxr_fam_phi_bound hg hCi0 hCi hs n z
  linarith [hb]

/-- The Riesz field of a rapidly decaying density family, with the `s^j` factor kept. -/
theorem mxr_field : MxrField := by
  intro T j g hT hg
  exact mxr_field_jet hT hg

end RieszChaos.ProofsB.Mxw
