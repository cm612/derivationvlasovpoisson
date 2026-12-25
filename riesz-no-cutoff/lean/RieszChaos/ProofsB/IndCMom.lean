module

public import RieszChaos.ProofsB.IndCVar
public import RieszChaos.ProofsB.IndCDefs
public import RieszChaos.ProofsB.MicGraph
public import RieszChaos.ProofsB.MicShellP
public import RieszChaos.ProofsB.MshKernelFub
public import RieszChaos.ProofsB.ShlM1Sup
public import RieszChaos.ProofsB.MshSSC

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace
open CoulombCutoff

namespace RieszChaos.ProofsB

/-- The clamped time of `s ∈ [0, T]` is `s`. -/
lemma indc_micClamp_of_mem {T s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) : micClamp T s = s := by
  unfold micClamp
  rw [min_eq_left (by linarith [hs.2]), max_eq_right hs.1]

/-- Measurability of the triangular kernel at a fixed time, from joint continuity. -/
lemma indc_micTri_continuous {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) {rr : ℝ} (hrr : 0 < rr)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Continuous (fun p : Phase × Phase =>
      micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ s p.1 p.2) := by
  have hc := msh_micTri_clamp_continuous (α := α) (T := T) (h := h) (f := f) (Φ := Φ)
    hbase.hT hframe (msh_shell_continuousOn hα hbase hχ hrr)
  have hmap : Continuous (fun p : Phase × Phase => ((s, p) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk continuous_id
  have hcomp := hc.comp hmap
  have hsub : s ∈ profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hfun : (fun p : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ
      (micClamp T s) p.1 p.2) =
      (fun p : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ s p.1 p.2) := by
    rw [indc_micClamp_of_mem hs]
  have hcomp' : Continuous (fun p : Phase × Phase => micTriKernel T h
      (shellSymmetrisedKernel α χ rr f) Φ (micClamp T s) p.1 p.2) := hcomp
  rw [hfun] at hcomp'
  exact hcomp'

set_option maxHeartbeats 400000 in
/-- **Step 2 (IndCMom).** Moments of the shell correction: for every `l ≥ 1`,
`‖P‖_{2l} ≤ C_l (√h r^d + N^{-1} r^{-1+d})` uniformly in `N ≥ 1`, `s ∈ [0,T]`, `r ≤ h ≤ h₀`. -/
theorem indc_mom_thm (hM1 : indcM1L2) {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {d : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α) (hd : d < 1 / 2)
    (hχ : SmoothCutoff χ) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ r h s : ℝ,
      0 < r → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
      eLpNorm (fun Z : Config N =>
          pairKernelAverage (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s) Z)
        (ENNReal.ofReal (2 * (l : ℝ))) (productLaw f s N) ≤
        ENNReal.ofReal (C * (Real.sqrt h * r ^ d + (N : ℝ)⁻¹ * r ^ (-1 + d))) := by
  obtain ⟨h₁, hh₁, C1, hC1_0, hM1'⟩ := hM1 hα1 hα2 hd0 hdα hd hχ hbase hframe
  obtain ⟨h₂, hh₂, C2, hC2_0, hS'⟩ := shl_M1_sup_thm hα1 hα2 hd0 hdα hd hχ hbase hframe
  obtain ⟨Cl, hCl, hmg⟩ := mic_graph_moment_pairKernel l hl
  refine ⟨min (min h₁ h₂) 1, lt_min (lt_min hh₁ hh₂) one_pos, min_le_right _ _, Cl * (C1 + C2),
    mul_nonneg hCl.le (add_nonneg hC1_0 hC2_0), ?_⟩
  intro N hN r h s hr hrh hhh hs
  have hh0 : 0 < h := lt_of_lt_of_le hr hrh
  have hhh₁ : h ≤ h₁ := hhh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhh₂ : h ≤ h₂ := hhh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsub : s ∈ profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hR : IsRieszExponent α := ⟨hα1, by linarith⟩
  have hprob : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure f t) :=
    fun t ht => msh_mass hbase hframe ht
  have : IsProbabilityMeasure (vlasovMeasure f s) := hprob s hsub
  have hmeas : Measurable (Function.uncurry
      (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s)) :=
    (indc_micTri_continuous hR hbase hframe hχ hr hs).measurable
  have hsym : ∀ z z' : Phase, micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s z z' =
      micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s z' z :=
    mic_tri_symmetric (fun t z z' => mic_shell_symmetric α χ r f t z z') s
  have hcentre : ∀ z : Phase, ∫ z', micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s z z'
      ∂(vlasovMeasure f s) = 0 :=
    fun z => mic_tri_centre_first hbase.hT hframe hh0 hprob
      (fun t ht w => msh_shell_differentiableAt hR hbase hχ hr ht w)
      (fun t ht => msh_shell_separatelyCentred hR hbase hχ hr ht) hsub
      (fun z' => msh_shell_hfub hR hbase hframe hχ hr hh0 hsub z') z
  have hrow : rowNorm (vlasovMeasure f s) (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s)
      ≤ ENNReal.ofReal (C1 * (Real.sqrt h * r ^ d)) := by
    unfold rowNorm
    refine iSup_le (fun z => ?_)
    have hM := (hM1' r h s hr hrh (hhh₁) hs).1 z
    have hsq : (C1 * (Real.sqrt h * r ^ d)) ^ 2 = C1 ^ 2 * h * r ^ (2 * d) := by
      have hrd : (r ^ d) ^ 2 = r ^ (2 * d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        ring_nf
      rw [mul_pow, mul_pow, Real.sq_sqrt hh0.le, hrd]
      ring
    refine indc_eLpNorm_two_le (vlasovMeasure f s) _ (mul_nonneg hC1_0 (by positivity))
      (hmeas.comp (measurable_prodMk_left (x := z))).aestronglyMeasurable ?_
    rw [hsq]
    exact hM
  have hsup : supNorm (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s)
      ≤ ENNReal.ofReal (C2 * r ^ (-1 + d)) := by
    unfold supNorm
    refine iSup₂_le (fun z z' => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hS' r h s hr hrh hhh₂ hs z z')
  have hgraph := hmg f s N hN _ hmeas hsym hcentre
  have hn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have hX : 0 ≤ Real.sqrt h * r ^ d := by positivity
  have hY : 0 ≤ r ^ (-1 + d) := by positivity
  calc _ ≤ ENNReal.ofReal Cl * (rowNorm (vlasovMeasure f s)
            (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s) +
            ENNReal.ofReal (N : ℝ)⁻¹ * supNorm
              (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s)) := hgraph
    _ ≤ ENNReal.ofReal Cl * (ENNReal.ofReal (C1 * (Real.sqrt h * r ^ d)) +
            ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (C2 * r ^ (-1 + d))) := by
          gcongr
    _ = ENNReal.ofReal (Cl * (C1 * (Real.sqrt h * r ^ d) + (N : ℝ)⁻¹ * (C2 * r ^ (-1 + d)))) := by
          rw [ENNReal.ofReal_mul hCl.le,
            ENNReal.ofReal_add (mul_nonneg hC1_0 hX) (mul_nonneg hn (mul_nonneg hC2_0 hY)),
            ENNReal.ofReal_mul hn]
    _ ≤ ENNReal.ofReal (Cl * (C1 + C2) * (Real.sqrt h * r ^ d + (N : ℝ)⁻¹ * r ^ (-1 + d))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg (mul_nonneg hCl.le hC1_0) (mul_nonneg hn hY),
            mul_nonneg (mul_nonneg hCl.le hC2_0) hX]

end RieszChaos.ProofsB
