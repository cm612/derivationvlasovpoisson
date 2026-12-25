module

public import RieszChaos.ProofsB.SoftCrossBound

/-!
# Fubini identity for the square of an interval integral
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}

/-- Interval Fubini for a bounded jointly measurable function. -/
lemma integral_swap_interval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (g : ℝ → X → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hg : AEStronglyMeasurable (fun q : ℝ × X => g q.1 q.2)
      ((volume.restrict (Set.uIoc a b)).prod μ))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.uIcc a b, ∀ x, |g r x| ≤ M) :
    ∫ x, (∫ r in a..b, g r x) ∂μ = ∫ r in a..b, (∫ x, g r x ∂μ) := by
  obtain ⟨M, hM0, hM⟩ := hb
  have hIoc : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab
  have hg' : AEStronglyMeasurable (fun q : ℝ × X => g q.1 q.2)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by rwa [← hIoc]
  have hae_mem : ∀ᵐ q ∂((volume.restrict (Set.Ioc a b)).prod μ),
      q.1 ∈ Set.Ioc a b :=
    (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict (Set.Ioc a b)) (ν := μ)).ae
      (ae_restrict_mem measurableSet_Ioc)
  have hInt : Integrable (fun q : ℝ × X => g q.1 q.2)
      (((volume.restrict (Set.Ioc a b)).prod μ)) := by
    refine Integrable.of_bound hg' M ?_
    filter_upwards [hae_mem] with q hq
    have hq' : q.1 ∈ Set.uIcc a b := by
      rw [Set.mem_uIcc]; exact Or.inl ⟨le_of_lt hq.1, hq.2⟩
    rw [Real.norm_eq_abs]
    exact hM q.1 hq' q.2
  have hInt' : Integrable (fun p : X × ℝ => g p.2 p.1)
      (μ.prod (volume.restrict (Set.Ioc a b))) := by
    have hmeas' : AEStronglyMeasurable (fun p : X × ℝ => g p.2 p.1)
        (μ.prod (volume.restrict (Set.Ioc a b))) := by
      have h := hInt.1.comp_measurePreserving (Measure.measurePreserving_swap
        (μ := μ) (ν := volume.restrict (Set.Ioc a b)))
      simpa [Function.comp_def] using h
    have hae : ∀ᵐ p ∂(μ.prod (volume.restrict (Set.Ioc a b))), p.2 ∈ Set.Ioc a b :=
      (Measure.quasiMeasurePreserving_snd
        (μ := μ) (ν := volume.restrict (Set.Ioc a b))).ae
        (ae_restrict_mem measurableSet_Ioc)
    refine Integrable.of_bound hmeas' M ?_
    filter_upwards [hae] with p hp
    have hp' : p.2 ∈ Set.uIcc a b := by
      rw [Set.mem_uIcc]; exact Or.inl ⟨le_of_lt hp.1, hp.2⟩
    rw [Real.norm_eq_abs]
    exact hM p.2 hp' p.1
  have h1 := integral_integral_swap (f := fun (x : X) (r : ℝ) => g r x) hInt'
  have h2 : ∫ x, (∫ r in a..b, g r x) ∂μ =
      ∫ x, (∫ r, g r x ∂(volume.restrict (Set.Ioc a b))) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact intervalIntegral.integral_of_le hab
  have h3 : ∫ r in a..b, (∫ x, g r x ∂μ) =
      ∫ r, (∫ x, g r x ∂μ) ∂(volume.restrict (Set.Ioc a b)) :=
    intervalIntegral.integral_of_le hab
  rw [h2, h3]
  exact h1

/-- The square of an interval integral as a double interval integral. -/
lemma integral_sq_intervalIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (g : ℝ → X → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hsec : ∀ r ∈ Set.uIcc a b, Measurable (fun x : X => g r x))
    (hmeasAE : AEStronglyMeasurable (fun q : ℝ × X => g q.1 q.2)
      ((volume.restrict (Set.uIoc a b)).prod μ))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.uIcc a b, ∀ x, |g r x| ≤ M) :
    ∫ x, ((∫ r in a..b, g r x) ^ 2) ∂μ
      = ∫ r in a..b, (∫ r' in a..b, (∫ x, g r x * g r' x ∂μ) ∂volume) ∂volume := by
  obtain ⟨M, hM0, hM⟩ := hb
  have hIoc : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab
  have hvol : volume (Set.Ioc a b) ≠ ⊤ := by rw [Real.volume_Ioc]; simp
  haveI hνfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := isFiniteMeasure_restrict.2 hvol
  have hxx : ∀ x : X, (∫ r in a..b, g r x) ^ 2 =
      ∫ r in a..b, g r x * (∫ r' in a..b, g r' x) := by
    intro x
    rw [sq, ← intervalIntegral.integral_mul_const]
  have hint_bnd : ∀ x : X, |∫ r' in a..b, g r' x| ≤ M * |b - a| := by
    intro x
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := M) (f := fun r => g r x) ?_
    · rw [← Real.norm_eq_abs]
      simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h
    · intro r hr
      have hsub : Set.uIoc a b ⊆ Set.uIcc a b := by
        intro y hy
        rcases le_total a b with h | h
        · rw [Set.uIoc_of_le h] at hy
          rw [Set.mem_uIcc]; exact Or.inl ⟨le_of_lt hy.1, hy.2⟩
        · have h1 : Set.uIoc a b = Set.Ioc b a := by
            ext z
            simp only [Set.uIoc, Set.mem_Ioc, min_eq_right h, max_eq_left h]
          rw [h1] at hy
          rw [Set.mem_uIcc]; exact Or.inr ⟨le_of_lt hy.1, hy.2⟩
      rw [Real.norm_eq_abs]
      exact hM r (hsub hr) x
  -- measurability
  have hgIoc : AEStronglyMeasurable (fun q : ℝ × X => g q.1 q.2)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    rwa [hIoc] at hmeasAE
  have hgswap : AEStronglyMeasurable (fun q : X × ℝ => g q.2 q.1)
      (μ.prod (volume.restrict (Set.Ioc a b))) := by
    have h := hgIoc.comp_measurePreserving (Measure.measurePreserving_swap
      (μ := μ) (ν := volume.restrict (Set.Ioc a b)))
    simpa [Function.comp_def] using h
  have hinner_meas : AEStronglyMeasurable (fun x : X => ∫ r' in a..b, g r' x) μ := by
    have h := hgswap.integral_prod_right'
    simpa [intervalIntegral.integral_of_le hab] using h
  have hinner_meas' : AEStronglyMeasurable (fun p : ℝ × X => ∫ r' in a..b, g r' p.2)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    hinner_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × X =>
      g p.1 p.2 * (∫ r' in a..b, g r' p.2)) ((volume.restrict (Set.Ioc a b)).prod μ) :=
    hgIoc.mul hinner_meas'
  have hbnd1 : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ r ∈ Set.uIcc a b, ∀ x,
      |g r x * (∫ r' in a..b, g r' x)| ≤ M1 := by
    refine ⟨M * (M * |b - a|), mul_nonneg hM0 (mul_nonneg hM0 (abs_nonneg _)), fun r hr x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hM r hr x) (hint_bnd x) (abs_nonneg _) hM0
  have hswap1 : ∫ x, (∫ r in a..b, g r x * (∫ r' in a..b, g r' x)) ∂μ
      = ∫ r in a..b, ∫ x, g r x * (∫ r' in a..b, g r' x) ∂μ := by
    refine integral_swap_interval (μ := μ) (fun r x => g r x * (∫ r' in a..b, g r' x)) hab ?_ hbnd1
    simpa [hIoc] using hprod_meas
  have hswap2 : ∀ r ∈ Set.uIcc a b, ∫ x, g r x * (∫ r' in a..b, g r' x) ∂μ
      = ∫ r' in a..b, ∫ x, g r x * g r' x ∂μ := by
    intro r hr
    have hsecr : Measurable (fun x : X => g r x) := hsec r hr
    have hxeq : ∀ x : X, g r x * (∫ r' in a..b, g r' x) =
        ∫ r' in a..b, g r x * g r' x := by
      intro x
      rw [intervalIntegral.integral_const_mul]
    have heq : (fun x : X => g r x * (∫ r' in a..b, g r' x)) =
        fun x => ∫ r' in a..b, g r x * g r' x := funext hxeq
    rw [heq]
    have hmeas2 : AEStronglyMeasurable (fun q : ℝ × X => g r q.2 * g q.1 q.2)
        ((volume.restrict (Set.Ioc a b)).prod μ) :=
      ((hsecr.comp measurable_snd).aestronglyMeasurable).mul hgIoc
    have hbnd2 : ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ r' ∈ Set.uIcc a b, ∀ x,
        |g r x * g r' x| ≤ M2 := by
      refine ⟨M * M, mul_nonneg hM0 hM0, fun r' hr' x => ?_⟩
      rw [abs_mul]
      exact mul_le_mul (hM r hr x) (hM r' hr' x) (abs_nonneg _) hM0
    have hswap := integral_swap_interval (μ := μ) (fun r' x => g r x * g r' x) hab
      (by rwa [hIoc]) hbnd2
    simpa [intervalIntegral.integral_of_le hab] using hswap
  calc ∫ x, ((∫ r in a..b, g r x) ^ 2) ∂μ
      = ∫ x, (∫ r in a..b, g r x * (∫ r' in a..b, g r' x)) ∂μ := by
          exact integral_congr_ae (Eventually.of_forall hxx)
    _ = ∫ r in a..b, ∫ x, g r x * (∫ r' in a..b, g r' x) ∂μ := hswap1
    _ = ∫ r in a..b, ∫ r' in a..b, ∫ x, g r x * g r' x ∂μ :=
          intervalIntegral.integral_congr fun r hr => hswap2 r hr


/-- Pointwise-in-`r` bound for `∫_a^b 1/(d+|r-r'|) dr'`. -/
lemma interval_integral_inv_add_abs_le {d : ℝ} (hd : 0 < d) {a b r : ℝ}
    (hr : r ∈ Set.Icc a b) (hab : a ≤ b) :
    ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) ∂volume
      ≤ 2 * Real.log ((d + (b - a)) / d) := by
  have hcont : Continuous (fun r' : ℝ => (1 : ℝ) / (d + |r - r'|)) := by
    refine continuous_const.div ?_ (fun r' => by
      have := abs_nonneg (r - r'); positivity)
    exact continuous_const.add (continuous_abs.comp (continuous_const.sub continuous_id))
  have hpos : ∀ s : ℝ, 0 < d + s → s ≠ -d := by intro s hs; linarith
  -- splitting
  have hsplit : ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) ∂volume
      = (∫ r' in a..r, (1 : ℝ) / (d + |r - r'|) ∂volume) +
        (∫ r' in r..b, (1 : ℝ) / (d + |r - r'|) ∂volume) := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) a r) (hcont.intervalIntegrable (μ := volume) r b)
    exact this.symm
  -- first part
  have h1 : ∫ r' in a..r, (1 : ℝ) / (d + |r - r'|) ∂volume
      ≤ Real.log ((d + (r - a)) / d) := by
    have hcongr : ∫ r' in a..r, (1 : ℝ) / (d + |r - r'|) ∂volume
        = ∫ r' in a..r, (1 : ℝ) / (d + (r - r')) ∂volume := by
      refine intervalIntegral.integral_congr fun r' hr' => ?_
      rw [Set.mem_uIcc] at hr'
      have hle : r' ≤ r := by
        rcases hr' with h | h
        · exact h.2
        · linarith [hr.1]
      rw [abs_of_nonneg (by linarith : 0 ≤ r - r')]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ => (1 : ℝ) / (d + s)) (a := a) (b := r) r
    rw [hsub, show r - r = 0 by ring]
    have hderiv : ∀ s ∈ Set.uIcc 0 (r - a),
        HasDerivAt (fun s : ℝ => Real.log (d + s)) (1 / (d + s)) s := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith [hr.1] : (0 : ℝ) ≤ r - a)] at hs
      have hspos : 0 < d + s := by linarith [hs.1]
      have hC : HasDerivAt (fun s : ℝ => Real.log (d + s)) ((d + s)⁻¹ * 1) s :=
        (Real.hasDerivAt_log (x := d + s) hspos.ne').comp s
          ((hasDerivAt_id s).const_add d)
      rw [mul_one] at hC
      simpa [one_div] using hC
    have hint : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / (d + s)) volume 0 (r - a) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [hr.1] : (0 : ℝ) ≤ r - a)] at hs
      linarith [hs.1]
    have hanti := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hanti]
    have hT : 0 ≤ r - a := by linarith [hr.1]
    rw [show d + 0 = d by ring, ← Real.log_div (ne_of_gt (by linarith [hd, hr.1] : 0 < d + (r - a))) hd.ne']
  -- second part
  have h2 : ∫ r' in r..b, (1 : ℝ) / (d + |r - r'|) ∂volume
      ≤ Real.log ((d + (b - r)) / d) := by
    have hcongr : ∫ r' in r..b, (1 : ℝ) / (d + |r - r'|) ∂volume
        = ∫ r' in r..b, (1 : ℝ) / (d + (r' - r)) ∂volume := by
      refine intervalIntegral.integral_congr fun r' hr' => ?_
      rw [Set.mem_uIcc] at hr'
      have hle : r ≤ r' := by
        rcases hr' with h | h
        · exact h.1
        · linarith [hr.2, h.1]
      rw [show |r - r'| = r' - r from by
        rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ r' - r)]]
    rw [hcongr]
    have hadd : (fun r' : ℝ => (1 : ℝ) / (d + (r' - r))) =
        fun r' : ℝ => (1 : ℝ) / (d + (r' + (-r))) := by
      funext r'; simp only [sub_eq_add_neg]
    rw [hadd]
    have hsub := intervalIntegral.integral_comp_add_right
      (f := fun s : ℝ => (1 : ℝ) / (d + s)) (a := r) (b := b) (-r)
    rw [hsub, show r + (-r) = 0 by ring, show b + (-r) = b - r by ring]
    have hderiv : ∀ s ∈ Set.uIcc 0 (b - r),
        HasDerivAt (fun s : ℝ => Real.log (d + s)) (1 / (d + s)) s := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith [hr.2] : (0 : ℝ) ≤ b - r)] at hs
      have hspos : 0 < d + s := by linarith [hs.1]
      have hC : HasDerivAt (fun s : ℝ => Real.log (d + s)) ((d + s)⁻¹ * 1) s :=
        (Real.hasDerivAt_log (x := d + s) hspos.ne').comp s
          ((hasDerivAt_id s).const_add d)
      rw [mul_one] at hC
      simpa [one_div] using hC
    have hint : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / (d + s)) volume 0 (b - r) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [hr.2] : (0 : ℝ) ≤ b - r)] at hs
      linarith [hs.1]
    have hanti := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hanti]
    rw [show d + 0 = d by ring, ← Real.log_div (ne_of_gt (by linarith [hd, hr.2] : 0 < d + (b - r))) hd.ne']
  -- conclude
  rw [hsplit]
  have hra : (0 : ℝ) ≤ r - a := by linarith [hr.1]
  have hrb : (0 : ℝ) ≤ b - r := by linarith [hr.2]
  have hba : (0 : ℝ) ≤ b - a := by linarith [hab]
  have hmono1 : Real.log ((d + (r - a)) / d) ≤ Real.log ((d + (b - a)) / d) := by
    apply Real.log_le_log (div_pos (by linarith) hd)
    apply div_le_div_of_nonneg_right _ hd.le
    linarith [hr.2]
  have hmono2 : Real.log ((d + (b - r)) / d) ≤ Real.log ((d + (b - a)) / d) := by
    apply Real.log_le_log (div_pos (by linarith) hd)
    apply div_le_div_of_nonneg_right _ hd.le
    linarith [hr.1]
  linarith

/-- Double integral bound `∫_a^b∫_a^b (d+|r-r'|)^{-1} ≤ 2(b-a)log((d+(b-a))/d)`. -/
lemma interval_integral_linear_bound {d : ℝ} (hd : 0 < d) {a b : ℝ} (hab : a ≤ b) :
    ∫ r in a..b, (∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) ∂volume) ∂volume
      ≤ 2 * (b - a) * Real.log ((d + (b - a)) / d) := by
  have hcont : Continuous (fun r : ℝ => ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) ∂volume) := by
    have hjoint : Continuous (fun p : ℝ × ℝ => (1 : ℝ) / (d + |p.1 - p.2|)) := by
      refine continuous_const.div ?_ (fun p => by have := abs_nonneg (p.1 - p.2); positivity)
      exact continuous_const.add (continuous_abs.comp (continuous_fst.sub continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r r' => (1 : ℝ) / (d + |r - r'|)) hjoint a b
  have hmono : ∫ r in a..b, (∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) ∂volume) ∂volume
      ≤ ∫ r in a..b, (2 * Real.log ((d + (b - a)) / d)) ∂volume := by
    refine intervalIntegral.integral_mono_on hab
      (hcont.intervalIntegrable (μ := volume) a b) intervalIntegrable_const ?_
    intro r hr
    exact interval_integral_inv_add_abs_le hd hr hab
  calc ∫ r in a..b, (∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) ∂volume) ∂volume
      ≤ ∫ r in a..b, (2 * Real.log ((d + (b - a)) / d)) ∂volume := hmono
    _ = 2 * (b - a) * Real.log ((d + (b - a)) / d) := by
        rw [intervalIntegral.integral_const]
        ring


set_option maxHeartbeats 600000 in
/-- Joint continuity of the attraction part of the regularised pulled-back kernel. -/
lemma regRaw_continuousOn_joint (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) =>
        regRawPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hΦcont : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
    exact hc.comp (continuous_fst.continuousOn.prodMk
      (continuous_fst.comp continuous_snd).continuousOn) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hΦcont' : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
    exact hc.comp (continuous_fst.continuousOn.prodMk
      (continuous_snd.comp continuous_snd).continuousOn) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hS : ContinuousOn (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (soft_velocityScore_continuousOn hf hT0).comp
      (continuous_fst.continuousOn.prodMk hΦcont) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hpos1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.1))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    continuous_fst.comp_continuousOn hΦcont
  have hpos2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.2))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    continuous_fst.comp_continuousOn hΦcont'
  have hK : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      regularisedKernel 2 χ R (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hpos1.sub hpos2)
  exact hS.inner hK

set_option maxHeartbeats 600000 in
/-- Continuity in time of the centring kernel (fixed phase pair). -/
lemma regCentring_continuousOn_time (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (z z' : Phase) :
    ContinuousOn (fun r => regCentringPulledBackKernel χ R f Φ r z z')
      (softTimeInterval T0) := by
  have hΦz : ContinuousOn (fun r : ℝ => Φ r 0 z) (softTimeInterval T0) :=
    m14_flow_time_continuousOn hΦ z
  have hposz : ContinuousOn (fun r : ℝ => position (Φ r 0 z)) (softTimeInterval T0) :=
    continuous_fst.comp_continuousOn hΦz
  have hS : ContinuousOn (fun r : ℝ => velocityScore f r (Φ r 0 z)) (softTimeInterval T0) :=
    (soft_velocityScore_continuousOn hf hT0).comp
      (continuousOn_id.prodMk hΦz) (fun r hr => ⟨hr, mem_univ _⟩)
  have hE : ContinuousOn (fun r : ℝ => regularisedRieszField 2 χ R f r (position (Φ r 0 z)))
      (softTimeInterval T0) :=
    (m14_regField_continuousOn hf hT0 hχ hR).comp
      (continuousOn_id.prodMk hposz) (fun r hr => ⟨hr, mem_univ _⟩)
  exact (hS.inner hE).neg

set_option maxHeartbeats 600000 in
/-- The regularised kernel is continuous in time for fixed phase pair. -/
lemma regPulled_continuousOn_time_soft (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (z z' : Phase) :
    ContinuousOn (fun r => regularisedPulledBackKernel 2 χ R f Φ r z z')
      (softTimeInterval T0) :=
  m14_regPulled_continuousOn_time hf hΦ hT0 hχ hR z z'

set_option maxHeartbeats 600000 in
/-- `kernelHSSq` as a product-measure integral, with only a.e. strong measurability. -/
lemma kernelHSSq_eq_integral_prod_ae {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ}
    (hP_meas : AEStronglyMeasurable (Function.uncurry P) (μ.prod μ))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    kernelHSSq μ P = ∫ p : Phase × Phase, (P p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  obtain ⟨C, hC0, hC⟩ := hP_bdd
  have hsq_meas : AEStronglyMeasurable (fun p : Phase × Phase => (P p.1 p.2) ^ 2) (μ.prod μ) :=
    Continuous.comp_aestronglyMeasurable (continuous_pow 2) hP_meas
  have hsq_int : Integrable (fun p : Phase × Phase => (P p.1 p.2) ^ 2) (μ.prod μ) := by
    refine Integrable.of_bound hsq_meas (C ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (P p.1 p.2) ^ 2 = |P p.1 p.2| ^ 2 := (sq_abs _).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hC p.1 p.2) 2
  have h := integral_prod (μ := μ) (ν := μ)
    (f := fun p : Phase × Phase => (P p.1 p.2) ^ 2) hsq_int
  simpa [kernelHSSq] using h.symm

end RieszChaos.ProofsB
