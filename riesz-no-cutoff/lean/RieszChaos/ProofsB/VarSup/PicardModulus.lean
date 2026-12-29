module

public import RieszChaos.ProofsB.VarSup.PicardCertificate
public import RieszChaos.ProofsB.VarSup.UniformRates

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open MeasureTheory Set

variable {α κ : ℝ} {f : Profile} {S : Flow}

/-- Every time slice in the certified interval is a measurable positive probability density. -/
theorem Certificate.density (h : Certificate α κ f S) {t : ℝ} (ht : t ∈ Icc 0 (κ + 1)) :
    IsPositiveProbabilityDensity (f t) ∧ Measurable (f t) :=
  ⟨⟨h.positive t ht, h.classical.integrable t ht, h.mass t ht⟩,
    (h.smooth t ht).continuous.measurable⟩

/-- Mixing with a time-independent positive density preserves the density properties. -/
theorem Certificate.mixed (h : Certificate α κ f S)
    {W : Phase → ℝ} (hw : IsPositiveProbabilityDensity W) (hm : Measurable W)
    {δ : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc 0 (κ + 1)) :
    IsPositiveProbabilityDensity (fun z => (1 - δ) * f t z + δ * W z) ∧
      Measurable (fun z => (1 - δ) * f t z + δ * W z) := by
  obtain ⟨hf, hfm⟩ := h.density ht
  have hfI := hf.integrable.const_mul (1 - δ)
  have hwI := hw.integrable.const_mul δ
  refine ⟨⟨?_, hfI.add hwI, ?_⟩, (measurable_const.mul hfm).add (measurable_const.mul hm)⟩
  · intro z
    rcases hd.1.eq_or_lt with hzero | hp
    · simpa [← hzero] using hf.positive z
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hd.2) (hf.positive z).le)
        (mul_pos hp (hw.positive z))
  · rw [integral_add hfI hwI, integral_const_mul, integral_const_mul,
      hf.integral_eq_one, hw.integral_eq_one]
    ring

/-- The affinity is uniformly Hölder continuous in time for all mixture weights. -/
theorem Certificate.modulus (h : Certificate α κ f S) (hα : 2 < α ∧ α < 3)
    {W : Phase → ℝ} (hw : IsPositiveProbabilityDensity W) (hm : Measurable W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ δ ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc 0 (κ + 1), ∀ s ∈ Icc 0 (κ + 1),
      let q := fun t z => (1 - δ) * f t z + δ * W z
      |(measureAffinity (particleLaw (S N) (f 0) t) (initialProductLaw (q t) N)).toReal -
        (measureAffinity (particleLaw (S N) (f 0) s) (initialProductLaw (q s) N)).toReal| ≤
        K * Real.sqrt (N * |t - s|) := by
  have hzero : (0 : ℝ) ∈ Icc 0 (κ + 1) := ⟨le_rfl, h.hT.le⟩
  have hf := (h.density hzero).1
  have hd : ContDiff ℝ 1 (f 0) := (h.smooth 0 hzero).of_le (by simp)
  obtain ⟨C, D, hC, hD, hb⟩ :=
    varSup_uniform_rates hα hf hd (fun _ => f) rfl h.hT
      (fun _ _ => h.classical.contDiffOn)
      (fun _ _ t ht z => h.classical.equation t ht z)
      (fun _ _ _ ht => h.density ht)
      (fun j k => by
        obtain ⟨A, hA, hdec⟩ := h.rapid j k
        exact ⟨A, hA, fun _ _ => hdec⟩)
  refine ⟨Real.sqrt D + Real.sqrt C, by positivity, ?_⟩
  intro N hN δ hδ t ht s hs
  obtain ⟨hqt, hqtm⟩ := h.mixed hw hm hδ ht
  obtain ⟨hqs, hqsm⟩ := h.mixed hw hm hδ hs
  refine varSup_affinity_modulus (h.flow N hN) hf hd hqt hqs hqtm hqsm
    hC hD (hb N hN).1 t s ?_
  refine (integral_mono (hqt.integrable.sub hqs.integrable).abs
    (((h.density ht).1.integrable.sub (h.density hs).1.integrable).abs) ?_).trans
      ((hb N hN).2 t ht s hs)
  intro z
  change |((1 - δ) * f t z + δ * W z) - ((1 - δ) * f s z + δ * W z)| ≤ |f t z - f s z|
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hδ.1)

end RieszChaos.ProofsB.VarSupPicard
