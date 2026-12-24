module

public import RieszChaos.Proofs.KernelP2

/-!
# Global kernels and their Lp sections
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

/-- A kernel defined for all real times, with the regularity of `SmoothKernelFamily`. -/
structure GlobalKernel (μ : Measure Phase) (Kx : ℝ → Phase → Phase → ℝ) : Prop where
  cont : Continuous (fun p : ℝ × (Phase × Phase) => Kx p.1 p.2.1 p.2.2)
  bd : ∃ C, 0 ≤ C ∧ ∀ r z w, |Kx r z w| ≤ C
  diff : ∀ r, ContDiff ℝ 1 (fun q : Phase × Phase => Kx r q.1 q.2)
  dcont : Continuous
    (fun p : ℝ × (Phase × Phase) => fderiv ℝ (fun q : Phase × Phase => Kx p.1 q.1 q.2) p.2)
  dbd : ∃ C, 0 ≤ C ∧ ∀ r (p : Phase × Phase),
    ‖fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) p‖ ≤ C
  centred : ∀ r, IsSeparatelyCentredKernel μ (Kx r)

/-- The clamped kernel `r ↦ K (kpProj a b r)` is a global kernel. -/
lemma kp_global_of_smooth {μ : Measure Phase} {a b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    (hab : a ≤ b) (hK : SmoothKernelFamily μ (Icc a b) K) :
    GlobalKernel μ (fun r => K (kpProj a b r)) := by
  have hmem : ∀ r, kpProj a b r ∈ Icc a b := fun r => kpProj_mem hab r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × (Phase × Phase) => (kpProj a b p.1, p.2)) :=
      ((kpProj_continuous a b).comp continuous_fst).prodMk continuous_snd
    exact hK.cont.comp_continuous hc (fun p => ⟨hmem p.1, mem_univ _⟩)
  · obtain ⟨C, hC0, hC⟩ := hK.bdd
    exact ⟨C, hC0, fun r z w => hC _ (hmem r) z w⟩
  · intro r
    exact hK.diff _ (hmem r)
  · have hc : Continuous (fun p : ℝ × (Phase × Phase) => (kpProj a b p.1, p.2)) :=
      ((kpProj_continuous a b).comp continuous_fst).prodMk continuous_snd
    exact hK.dcont.comp_continuous hc (fun p => ⟨hmem p.1, mem_univ _⟩)
  · obtain ⟨C, hC0, hC⟩ := hK.dbdd
    exact ⟨C, hC0, fun r p => hC _ (hmem r) p⟩
  · intro r
    exact hK.centred _ (hmem r)

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

lemma kp_cont_slice (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) :
    Continuous (fun w : Phase => Kx r z w) :=
  hK.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma kp_cont_sliceL (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) :
    Continuous (fun w : Phase => Kx r w z) :=
  hK.cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

lemma kp_memLp (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) :
    MemLp (fun w => Kx r z w) 2 μ := by
  obtain ⟨C, _, hC⟩ := hK.bd
  exact MemLp.of_bound (kp_cont_slice hK r z).aestronglyMeasurable C
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hC r z w)

lemma kp_memLpL (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) :
    MemLp (fun w => Kx r w z) 2 μ := by
  obtain ⟨C, _, hC⟩ := hK.bd
  exact MemLp.of_bound (kp_cont_sliceL hK r z).aestronglyMeasurable C
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hC r w z)

/-- The section `w ↦ K r z w` as an element of `L²(μ)`. -/
noncomputable def kpSec (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) : Lp ℝ 2 μ :=
  MemLp.toLp (fun w => Kx r z w) (kp_memLp hK r z)

/-- The left section `w ↦ K r w z` as an element of `L²(μ)`. -/
noncomputable def kpSecL (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) : Lp ℝ 2 μ :=
  MemLp.toLp (fun w => Kx r w z) (kp_memLpL hK r z)

lemma kpSec_ae (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) :
    (kpSec hK r z : Phase → ℝ) =ᵐ[μ] fun w => Kx r z w :=
  MemLp.coeFn_toLp _

lemma kpSecL_ae (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) :
    (kpSecL hK r z : Phase → ℝ) =ᵐ[μ] fun w => Kx r w z :=
  MemLp.coeFn_toLp _

lemma kpSec_norm_le (hK : GlobalKernel μ Kx) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r z w, |Kx r z w| ≤ C) (r : ℝ) (z : Phase) : ‖kpSec hK r z‖ ≤ C := by
  have h := Lp.norm_le_of_ae_bound hC0 ((kpSec_ae hK r z).mono fun w hw => by
    rw [hw]; simpa [Real.norm_eq_abs] using hC r z w)
  have h1 : ((measureUnivNNReal μ : NNReal) : ℝ) = 1 := by simp [measureUnivNNReal]
  simpa [h1] using h

lemma kpSecL_norm_le (hK : GlobalKernel μ Kx) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r z w, |Kx r z w| ≤ C) (r : ℝ) (z : Phase) : ‖kpSecL hK r z‖ ≤ C := by
  have h := Lp.norm_le_of_ae_bound hC0 ((kpSecL_ae hK r z).mono fun w hw => by
    rw [hw]; simpa [Real.norm_eq_abs] using hC r w z)
  have h1 : ((measureUnivNNReal μ : NNReal) : ℝ) = 1 := by simp [measureUnivNNReal]
  simpa [h1] using h

/-- Continuity of Lp-valued maps from a uniform bound and pointwise continuity. -/
lemma kp_Lp_cont {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {G : Y → Phase → ℝ} (hG : Continuous (fun p : Y × Phase => G p.1 p.2))
    {C : ℝ} (hC : ∀ y w, |G y w| ≤ C) {F : Y → Lp ℝ 2 μ}
    (hF : ∀ y, (F y : Phase → ℝ) =ᵐ[μ] G y) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  show Tendsto F (𝓝 y0) (𝓝 (F y0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ y, ‖F y - F y0‖ ^ 2 = ∫ w, (G y w - G y0 w) ^ 2 ∂μ := by
    intro y
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F y) (F y0), hF y, hF y0] with w h1 h2 h3
    rw [h1]
    simp only [Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial]
    ring
  have hc : ∀ y, Continuous fun w => G y w := fun y =>
    hG.comp (continuous_const.prodMk continuous_id)
  have hlim : Tendsto (fun y => ∫ w, (G y w - G y0 w) ^ 2 ∂μ) (𝓝 y0) (𝓝 0) := by
    have hmeas : ∀ᶠ y in 𝓝 y0, AEStronglyMeasurable (fun w => (G y w - G y0 w) ^ 2) μ :=
      Eventually.of_forall fun y => (((hc y).sub (hc y0)).pow 2).aestronglyMeasurable
    have hbd : ∀ᶠ y in 𝓝 y0, ∀ᵐ w ∂μ, ‖(G y w - G y0 w) ^ 2‖ ≤ (2 * C) ^ 2 :=
      Eventually.of_forall fun y => ae_of_all _ fun w => by
        have h1 := abs_le.1 (hC y w)
        have h2 := abs_le.1 (hC y0 w)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * C - (G y w - G y0 w))
          (by linarith : (0:ℝ) ≤ 2 * C + (G y w - G y0 w))]
    have hlim' : ∀ᵐ w ∂μ, Tendsto (fun y => (G y w - G y0 w) ^ 2) (𝓝 y0) (𝓝 ((0 : ℝ))) := by
      refine ae_of_all _ fun w => ?_
      have hw : Tendsto (fun y => G y w) (𝓝 y0) (𝓝 (G y0 w)) :=
        ((hG.comp (continuous_id.prodMk continuous_const)).continuousAt).tendsto
      have : Tendsto (fun y => (G y w - G y0 w) ^ 2) (𝓝 y0) (𝓝 ((G y0 w - G y0 w) ^ 2)) :=
        ((hw.sub_const (G y0 w))).pow 2
      simpa using this
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 y0)
      (F := fun y w => (G y w - G y0 w) ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (2 * C) ^ 2) hmeas hbd (integrable_const _) hlim'
    simpa using this
  have h2 : Tendsto (fun y => Real.sqrt (∫ w, (G y w - G y0 w) ^ 2 ∂μ)) (𝓝 y0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hlim
    rw [Real.sqrt_zero] at this
    exact this
  refine Tendsto.congr' (Eventually.of_forall fun y => ?_) h2
  rw [← hsq y, Real.sqrt_sq (norm_nonneg _)]

lemma kp_sec_cont (hK : GlobalKernel μ Kx) :
    Continuous (fun p : ℝ × Phase => kpSec hK p.1 p.2) := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  refine kp_Lp_cont (G := fun p w => Kx p.1 p.2 w)
    (hK.cont.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) (C := C)
    (fun p w => hC _ _ _) (fun p => kpSec_ae hK p.1 p.2)

lemma kpSecL_cont (hK : GlobalKernel μ Kx) :
    Continuous (fun p : ℝ × Phase => kpSecL hK p.1 p.2) := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  refine kp_Lp_cont (G := fun p w => Kx p.1 w p.2)
    (hK.cont.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) (C := C)
    (fun p w => hC _ _ _) (fun p => kpSecL_ae hK p.1 p.2)

end RieszChaos.Proofs
