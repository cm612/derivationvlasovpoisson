module

public import RieszChaos.ProofsB.Cut.OuterAnnulusL2
public import RieszChaos.ProofsB.Cut.OuterAnnulusSup
public import RieszChaos.ProofsB.Cut.OuterAnnulusRegular
public import RieszChaos.ProofsB.IndCMom

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Topology CoulombCutoff
open scoped ENNReal InnerProductSpace

lemma cut_outer_annulus_primitive_continuous {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) {a rr : ℝ} (ha : 0 < a) (har : a ≤ rr)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Continuous (fun p : Phase × Phase =>
      micTriKernel T h (bKernel (cut_annulus_pair α χ a rr f)) Φ s p.1 p.2) := by
  have hc := msh_micTri_clamp_continuous (α := α) (T := T) (h := h) (f := f) (Φ := Φ)
    hbase.hT hframe (cut_outer_annulus_continuousOn hα hbase hχ ha har)
  have hmap : Continuous (fun p : Phase × Phase => ((s, p) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk continuous_id
  have hcomp := hc.comp hmap
  have hsub : s ∈ profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hfun : (fun p : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a rr f)) Φ
      (micClamp T s) p.1 p.2) =
      (fun p : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a rr f)) Φ s p.1 p.2) := by
    rw [indc_micClamp_of_mem hs]
  have hcomp' : Continuous (fun p : Phase × Phase => micTriKernel T h
      (bKernel (cut_annulus_pair α χ a rr f)) Φ (micClamp T s) p.1 p.2) := hcomp
  rw [hfun] at hcomp'
  exact hcomp'

set_option maxHeartbeats 680000 in
/-- Higher moments of the exact triangular correction, uniform in the annulus ratio. -/
theorem cut_outer_annulus_moment {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {d : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α) (hd : d < 1 / 2)
    (hχ : SmoothCutoff χ) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ a r h s : ℝ,
      0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
      eLpNorm (fun Z : Config N =>
          pairKernelAverage (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s) Z)
        (ENNReal.ofReal (2 * (l : ℝ))) (productLaw f s N) ≤
        ENNReal.ofReal (C * (Real.sqrt h * r ^ d + (N : ℝ)⁻¹ * r ^ (-1 + d))) := by
  have hR : IsRieszExponent α := ⟨hα1,by linarith⟩
  obtain ⟨h₁, hh₁, C1, hC1_0, hM1'⟩ := cut_outer_annulus_l2 hR hα2 hbase hχ hframe hd0 hdα
  obtain ⟨K,hK,HK⟩ := cut_outer_annulus_point hR hα2 hbase hχ
  obtain ⟨h₂, hh₂, C2, hC2_0, hS'⟩ := cut_outer_annulus_sup hα1 hα2 hd0 hdα hd hχ hbase hframe
  obtain ⟨Cl, hCl, hmg⟩ := mic_graph_moment_pairKernel l hl
  refine ⟨min (min h₁ h₂) 1, lt_min (lt_min hh₁ hh₂) one_pos, min_le_right _ _, Cl * (C1 + C2),
    mul_nonneg hCl.le (add_nonneg hC1_0 hC2_0), ?_⟩
  intro N hN a r h s ha har hra hrh hhh hs
  have hr : 0 < r := ha.trans_le har
  have hh0 : 0 < h := lt_of_lt_of_le hr hrh
  have hhh₁ : h ≤ h₁ := hhh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhh₂ : h ≤ h₂ := hhh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsub : s ∈ profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hprob : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure f t) :=
    fun t ht => msh_mass hbase hframe ht
  have : IsProbabilityMeasure (vlasovMeasure f s) := hprob s hsub
  have hmeas : Measurable (Function.uncurry
      (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s)) :=
    (cut_outer_annulus_primitive_continuous hR hbase hframe hχ ha har hs).measurable
  have hsym : ∀ z z' : Phase, micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s z z' =
      micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s z' z :=
    mic_tri_symmetric
      (fun t z z' => (add_comm (cut_annulus_pair α χ a r f t z z')
        (cut_annulus_pair α χ a r f t z' z))) s
  have hcentre : ∀ z : Phase, ∫ z', micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s z z'
      ∂(vlasovMeasure f s) = 0 :=
    fun z => mic_tri_centre_first hbase.hT hframe hh0 hprob
      (fun t ht w => (cut_outer_annulus_hasFDerivAt hR hbase hχ ha har ht w).differentiableAt)
      (fun t ht => cut_outer_annulus_centred hR hbase hχ ha har ht) hsub
      (fun z' => msh_fubini_integrable hbase.hT hframe hh0
        (cut_outer_annulus_continuousOn hR hbase hχ ha har)
        (Cβ := K*r^(-α)+K*r^(3-α)) (fun t ht x y => by
          rw [← Real.norm_eq_abs]
          refine (HK a r ha har hra t ht x y).1.trans ?_
          split_ifs <;> simp [mul_nonneg hK (Real.rpow_nonneg hr.le (-α))]) hsub z') z
  have hrow : rowNorm (vlasovMeasure f s) (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s)
      ≤ ENNReal.ofReal (C1 * (Real.sqrt h * r ^ d)) := by
    unfold rowNorm
    refine iSup_le (fun z => ?_)
    have hW (u : ℝ) (hu : u ∈ Ioc 0 h) : |1-u/h| ≤ 1 := by
      have h₀ := div_nonneg hu.1.le hh0.le
      have h₁ := (div_le_one hh0).2 hu.2
      rw [abs_le]
      constructor <;> linarith
    have hM := hM1' a r h s ha har hra hrh hhh₁ hs (fun u => 1-u/h) hW z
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
  have hsup : supNorm (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s)
      ≤ ENNReal.ofReal (C2 * r ^ (-1 + d)) := by
    unfold supNorm
    refine iSup₂_le (fun z z' => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hS' a r h s ha har hra hrh hhh₂ hs z z')
  have hgraph := hmg f s N hN _ hmeas hsym hcentre
  have hn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have hX : 0 ≤ Real.sqrt h * r ^ d := by positivity
  have hY : 0 ≤ r ^ (-1 + d) := by positivity
  calc _ ≤ ENNReal.ofReal Cl * (rowNorm (vlasovMeasure f s)
            (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s) +
            ENNReal.ofReal (N : ℝ)⁻¹ * supNorm
              (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s)) := hgraph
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
