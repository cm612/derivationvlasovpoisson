module

public import RieszChaos.ProofsB.E3.RowBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma intervalIntegral_partition_eq_sum
    {g : ℝ → ℝ} {a b h0 : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hn : 0 < Nat.ceil ((b - a) / h0)) :
    let n := Nat.ceil ((b - a) / h0)
    (∫ v in a..b, g v) =
      ∑ k ∈ Finset.range n,
        ∫ v in (a + (k : ℝ) * ((b - a) / n))..(a + ((k + 1 : ℕ) : ℝ) * ((b - a) / n)), g v := by
  intro n
  set Δ := b - a with hΔdef
  set δ := Δ / n with hδdef
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hδn : δ * (n : ℝ) = Δ := by
    rw [hδdef]
    field_simp [hn0]
  have hδn' : (n : ℝ) * δ = Δ := by rw [mul_comm, hδn]
  let p : ℕ → ℝ := fun k => a + (k : ℝ) * δ
  have hp0 : p 0 = a := by simp [p]
  have hpn : p n = b := by
    dsimp [p]
    rw [show (n : ℝ) * δ = Δ by rw [mul_comm, hδn], hΔdef]
    ring
  have hδ0 : 0 ≤ δ := by
    have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hab
    rw [hδdef]
    positivity
  have hint : ∀ k < n, IntervalIntegrable g volume (p k) (p (k + 1)) := by
    intro k hk
    have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt hk)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpk_ge : a ≤ p k := by
      dsimp [p]
      nlinarith [mul_nonneg hk0 hδ0]
    have hpk_le : p (k + 1) ≤ b := by
      dsimp [p]
      have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
      have hmul : ((k + 1 : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hkn hδ0
      rw [hδn'] at hmul
      linarith
    have hpk_next : p k ≤ p (k + 1) := by
      dsimp [p]
      have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hm : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hk1 hδ0
      linarith
    have hsub : Set.Icc (p k) (p (k+1)) ⊆ Set.Icc a b := by
      intro x hx; exact ⟨le_trans hpk_ge hx.1, le_trans hx.2 hpk_le⟩
    have hcont_u : ContinuousOn g (Set.uIcc (p k) (p (k+1))) := by
      rw [Set.uIcc_of_le hpk_next]
      exact hg.mono hsub
    exact hcont_u.intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := g) (μ := volume) (a := p) (n := n) hint
  rw [hp0, hpn] at hsum
  exact hsum.symm


lemma log_one_add_div_le {d T0 Δ : ℝ} (hd : 0 < d) (hd1 : d < 1) (hT0 : 0 < T0)
    (hΔ0 : 0 ≤ Δ) (hΔT : Δ ≤ T0) :
    1 + Real.log ((d + Δ) / d) ≤
      (1 + Real.log (1 + T0)) * (1 + Real.log (1 / d)) := by
  have h1 : (d + Δ) / d = 1 + Δ / d := by field_simp [hd.ne']
  rw [h1]
  have h2 : 1 + Δ / d ≤ (1 + T0) / d := by
    have e : 1 + Δ / d = (d + Δ) / d := by field_simp [hd.ne']
    rw [e, div_le_div_iff_of_pos_right hd]
    linarith
  have hpos1 : 0 < 1 + Δ / d := by positivity
  have hlelog : Real.log (1 + Δ / d) ≤ Real.log ((1 + T0) / d) :=
    Real.log_le_log hpos1 h2
  have hsplit : Real.log ((1 + T0) / d) = Real.log (1 + T0) + Real.log (1 / d) := by
    have e : (1 + T0) / d = (1 + T0) * (1 / d) := by field_simp [hd.ne']
    rw [e, Real.log_mul (by positivity) (by positivity)]
  have hlogT0 : 0 ≤ Real.log (1 + T0) := Real.log_nonneg (by linarith)
  have hlogd : 0 ≤ Real.log (1 / d) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hd]
    linarith
  have hprod : 0 ≤ Real.log (1 + T0) * Real.log (1 / d) := mul_nonneg hlogT0 hlogd
  nlinarith [hlelog, hsplit, hlogT0, hlogd, hprod]

lemma rowL2_bSource_sqrt_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T0) (z : Phase),
        rowL2 (vlasovMeasure f 0)
          (fun z z' => ∫ v in a..b, bSourceKernel χ d f Φ v z z') z ≤
          C * Real.sqrt ((b - a) * (1 + Real.log (1 / d))) := by
  obtain ⟨Cs, hCs0, hCs⟩ := rowL2_b_source_short_le (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ L hL0 hTaylor
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  set CT : ℝ := 1 + Real.log (1 + T0) with hCTdef
  have hCT1 : 1 ≤ CT := by
    have : 0 ≤ Real.log (1 + T0) := Real.log_nonneg (by linarith)
    dsimp [CT]; linarith
  have hCT0 : 0 ≤ CT := by linarith
  set h0 : ℝ := 1 / (1 + Real.sqrt L) with hh0def
  have hsqrtL0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hh0pos : 0 < h0 := by
    dsimp [h0]; positivity
  have hh0le1 : h0 ≤ 1 := by
    dsimp [h0]
    rw [div_le_one (by positivity)]
    linarith
  have hLh0 : L * h0 ^ 2 ≤ 1 := by
    dsimp [h0]
    have hdenpos : 0 < (1 + Real.sqrt L) ^ 2 := by positivity
    have hEq : L * (1 / (1 + Real.sqrt L)) ^ 2 = L / (1 + Real.sqrt L) ^ 2 := by
      field_simp
    rw [hEq, div_le_one hdenpos]
    have hsq : L = (Real.sqrt L) ^ 2 := (Real.sq_sqrt hL0).symm
    nlinarith [hsqrtL0, sq_nonneg (Real.sqrt L)]
  set Kfac : ℝ := CT * max 1 (2 * T0 / h0) with hKfacdef
  have hKfac0 : 0 ≤ Kfac := by
    dsimp [Kfac]
    exact mul_nonneg hCT0 (le_trans zero_le_one (le_max_left _ _))
  refine ⟨Cs * Real.sqrt Kfac, by positivity, ?_⟩
  intro d hd hd1
  obtain ⟨Cker, hCker0, hCker⟩ :=
    regPulled_pointwise_bound_const (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hd1
  intro a b ha hab hbT z
  set Δ := b - a with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hab
  have hΔT : Δ ≤ T0 := by linarith
  set B : ℝ := Real.log (1 / d) with hBdef
  have hB0 : 0 ≤ B := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hd]; linarith
  have hlog_bound : ∀ δ : ℝ, 0 ≤ δ → δ ≤ T0 →
      1 + Real.log ((d + δ) / d) ≤ CT * (1 + B) := by
    intro δ hδ0 hδT
    exact log_one_add_div_le hd hd1 hT0 hδ0 hδT
  have hsqrt_log_bound : ∀ δ : ℝ, 0 ≤ δ → δ ≤ T0 →
      Real.sqrt (δ * (1 + Real.log ((d + δ) / d))) ≤
        Real.sqrt CT * Real.sqrt (δ * (1 + B)) := by
    intro δ hδ0 hδT
    have hlog := hlog_bound δ hδ0 hδT
    have hA : 0 ≤ 1 + Real.log ((d + δ) / d) := by
      have hratio : 1 ≤ (d + δ) / d := by
        rw [le_div_iff₀ hd]; linarith
      have := Real.log_nonneg hratio
      linarith
    have hprod : 0 ≤ δ * (1 + Real.log ((d + δ) / d)) := mul_nonneg hδ0 hA
    have hmulδ : δ * (1 + Real.log ((d + δ) / d)) ≤ δ * (CT * (1 + B)) :=
      mul_le_mul_of_nonneg_left hlog hδ0
    have hrewrite : δ * (CT * (1 + B)) = CT * (δ * (1 + B)) := by ring
    have hle := Real.sqrt_le_sqrt (hrewrite ▸ hmulδ)
    calc Real.sqrt (δ * (1 + Real.log ((d + δ) / d)))
        ≤ Real.sqrt (CT * (δ * (1 + B))) := hle
      _ = Real.sqrt CT * Real.sqrt (δ * (1 + B)) := Real.sqrt_mul hCT0 _
  by_cases hsmall : Δ ≤ h0
  · -- short interval
    have hshort : L * Δ ^ 2 ≤ 1 := by
      have hsq : Δ ^ 2 ≤ h0 ^ 2 := pow_le_pow_left₀ hΔ0 hsmall 2
      exact le_trans (mul_le_mul_of_nonneg_left hsq hL0) hLh0
    have hdirect := hCs d hd hd1 a b ha hab hbT hshort z
    refine hdirect.trans ?_
    have hsqrt_le := hsqrt_log_bound Δ hΔ0 hΔT
    calc Cs * Real.sqrt (Δ * (1 + Real.log ((d + Δ) / d)))
        ≤ Cs * (Real.sqrt CT * Real.sqrt (Δ * (1 + B))) :=
          mul_le_mul_of_nonneg_left hsqrt_le hCs0
      _ = Cs * Real.sqrt CT * Real.sqrt (Δ * (1 + B)) := by ring
      _ ≤ Cs * Real.sqrt Kfac * Real.sqrt (Δ * (1 + B)) := by
          have hCTleK : Real.sqrt CT ≤ Real.sqrt Kfac := by
            refine Real.sqrt_le_sqrt ?_
            dsimp [Kfac]
            have hmax1 : 1 ≤ max 1 (2 * T0 / h0) := le_max_left _ _
            nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCTleK hCs0) (Real.sqrt_nonneg _)
  · -- long interval: partition
    have hbig : h0 < Δ := lt_of_not_ge hsmall
    have hΔpos : 0 < Δ := lt_of_le_of_lt (le_of_lt hh0pos) hbig
    set n : ℕ := Nat.ceil (Δ / h0) with hndef
    have hnpos : 0 < n := by
      rw [hndef, Nat.ceil_pos]
      exact div_pos hΔpos hh0pos
    have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hΔle : Δ ≤ (n : ℝ) * h0 := by
      have h := Nat.le_ceil (Δ / h0)
      rw [div_le_iff₀ hh0pos] at h
      simpa [mul_comm] using h
    have hnle : (n : ℝ) * h0 ≤ 2 * Δ := by
      have hlt := Nat.ceil_lt_add_one (R := ℝ) (le_of_lt (div_pos hΔpos hh0pos))
      rw [← hndef] at hlt
      have hratio : 1 < Δ / h0 := (one_lt_div hh0pos).mpr hbig
      have hlt2 : (n : ℝ) < 2 * (Δ / h0) := by linarith
      have hmul := mul_lt_mul_of_pos_right hlt2 hh0pos
      have heq : (2 * (Δ / h0)) * h0 = 2 * Δ := by field_simp [hh0pos.ne']
      rw [heq] at hmul
      linarith
    set δ : ℝ := Δ / (n : ℝ) with hδdef
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    have hδpos : 0 < δ := div_pos hΔpos hnRpos
    have hδ0 : 0 ≤ δ := hδpos.le
    have hnδ : (n : ℝ) * δ = Δ := by
      rw [hδdef]
      field_simp [hnRpos.ne']
    have hδle : δ ≤ h0 := by
      rw [hδdef, div_le_iff₀ hnRpos]
      simpa [mul_comm] using hΔle
    have hδleΔ : δ ≤ Δ := by
      rw [hδdef, div_le_iff₀ hnRpos]
      nlinarith [hΔpos, hn1]
    have hδT : δ ≤ T0 := le_trans hδleΔ hΔT
    have hshort_δ : L * δ ^ 2 ≤ 1 := by
      have hsq : δ ^ 2 ≤ h0 ^ 2 := pow_le_pow_left₀ hδ0 hδle 2
      exact le_trans (mul_le_mul_of_nonneg_left hsq hL0) hLh0
    let p : ℕ → ℝ := fun k => a + (k : ℝ) * δ
    have hp0 : p 0 = a := by simp [p]
    have hpn : p n = b := by
      dsimp [p]
      rw [hnδ, hΔdef]
      ring
    have hdiff : ∀ k : ℕ, p (k + 1) - p k = δ := by
      intro k
      dsimp [p]
      push_cast
      ring
    -- continuity in time of the symmetrised kernel at fixed z, z'
    have hcont_global := bSource_continuousOn_joint_fixed_z (T0 := T0) (f := f) (Φ := Φ)
      hbase hframe hT0 hχ hd z
    have hSsub : Set.Icc a b ⊆ softTimeInterval T0 := fun v hv =>
      ⟨le_trans ha hv.1, le_trans hv.2 hbT⟩
    have hcont_v : ∀ z' : Phase,
        ContinuousOn (fun v => bSourceKernel χ d f Φ v z z') (Set.Icc a b) := by
      intro z'
      have hmap : Set.MapsTo (fun v : ℝ => ((v, z') : ℝ × Phase)) (Set.Icc a b)
          (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
        fun v hv => ⟨hSsub hv, mem_univ z'⟩
      have hc := hcont_global.comp
        ((continuous_id (X := ℝ)).prodMk (continuous_const (y := z'))).continuousOn hmap
      simpa [Function.comp_def] using hc
    have hmeas_big : AEStronglyMeasurable
        (fun q : ℝ × Phase => bSourceKernel χ d f Φ q.1 z q.2)
        ((volume.restrict (Set.uIoc a b)).prod (vlasovMeasure f 0)) :=
      aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
        hcont_global ha hbT hab
    -- pointwise properties of the partition points
    have hpk_ge : ∀ k < n, a ≤ p k := by
      intro k hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [p]
      nlinarith [mul_nonneg hk0 hδ0]
    have hpk_next : ∀ k < n, p k ≤ p (k + 1) := by
      intro k hk
      have h := hdiff k
      linarith [hδ0]
    have hpk_le : ∀ k < n, p (k + 1) ≤ b := by
      intro k hk
      have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
      have hmul : ((k + 1 : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hkn hδ0
      rw [hnδ] at hmul
      dsimp [p]
      linarith [hmul, hΔdef]
    have hpkT : ∀ k < n, p (k + 1) ≤ T0 := by
      intro k hk
      exact le_trans (hpk_le k hk) hbT
    have hpk_nonneg : ∀ k < n, 0 ≤ p k := by
      intro k hk
      exact le_trans ha (hpk_ge k hk)
    -- the piecewise kernels
    let Q : ℕ → Phase → Phase → ℝ := fun k z z' =>
      ∫ v in p k..p (k + 1), bSourceKernel χ d f Φ v z z'
    -- short bound for each piece
    set Mpiece : ℝ := Cs * (Real.sqrt CT * Real.sqrt (δ * (1 + B))) with hMpiece
    have hpiece_le : ∀ k < n, ∀ z : Phase,
        rowL2 (vlasovMeasure f 0) (Q k) z ≤ Mpiece := by
      intro k hk z
      have hshort_k : L * (p (k + 1) - p k) ^ 2 ≤ 1 := by
        rw [hdiff k]; exact hshort_δ
      have hkbound := hCs d hd hd1 (p k) (p (k + 1)) (hpk_nonneg k hk) (hpk_next k hk) (hpkT k hk)
        hshort_k z
      have hdiff' : p (k + 1) - p k = δ := hdiff k
      have hkbound' : rowL2 (vlasovMeasure f 0) (Q k) z ≤
          Cs * Real.sqrt (δ * (1 + Real.log ((d + δ) / d))) := by
        have hfun : (fun z z' => ∫ v in p k..p (k+1),
            (regularisedPulledBackKernel 2 χ d f Φ v z z' +
              regularisedPulledBackKernel 2 χ d f Φ v z' z)) =
            Q k := by
          funext z z'; rfl
        rw [← hfun]
        simpa [hdiff', bSourceKernel] using hkbound
      refine hkbound'.trans ?_
      have hslog := hsqrt_log_bound δ hδ0 hδT
      calc Cs * Real.sqrt (δ * (1 + Real.log ((d + δ) / d)))
          ≤ Cs * (Real.sqrt CT * Real.sqrt (δ * (1 + B))) :=
            mul_le_mul_of_nonneg_left hslog hCs0
        _ = Mpiece := by rw [hMpiece]
    -- measurability and integrability of each piece
    have hQ_meas : ∀ k ∈ Finset.range n,
        AEMeasurable (fun z' => Q k z z') (vlasovMeasure f 0) := by
      intro k hk
      have hklt : k < n := Finset.mem_range.mp hk
      have huIoc_sub : Set.uIoc (p k) (p (k + 1)) ⊆ Set.uIoc a b := by
        intro v hv
        rw [Set.uIoc_of_le (hpk_next k hklt)] at hv
        rw [Set.uIoc_of_le hab]
        exact ⟨lt_of_le_of_lt (hpk_ge k hklt) hv.1, le_trans hv.2 (hpk_le k hklt)⟩
      have hmeas_sub : AEStronglyMeasurable
          (fun q : ℝ × Phase => bSourceKernel χ d f Φ q.1 z q.2)
          ((volume.restrict (Set.uIoc (p k) (p (k + 1)))).prod (vlasovMeasure f 0)) :=
        hmeas_big.mono_measure (Measure.prod_mono
          (Measure.restrict_mono huIoc_sub le_rfl) le_rfl)
      have hmeas_sw : AEStronglyMeasurable
          (fun q : Phase × ℝ => bSourceKernel χ d f Φ q.2 z q.1)
          ((vlasovMeasure f 0).prod (volume.restrict (Set.uIoc (p k) (p (k + 1))))) := by
        have hmp := Measure.measurePreserving_swap
          (μ := vlasovMeasure f 0) (ν := volume.restrict (Set.uIoc (p k) (p (k + 1))))
        have hcomp := hmeas_sub.comp_measurePreserving hmp
        simpa [Function.comp_def, Prod.swap] using hcomp
      have hint_meas := hmeas_sw.integral_prod_right'
      have hconv : ∀ z' : Phase,
          (∫ v : ℝ, bSourceKernel χ d f Φ v z z'
            ∂(volume.restrict (Set.uIoc (p k) (p (k + 1))))) =
            Q k z z' := by
        intro z'
        dsimp [Q]
        rw [Set.uIoc_of_le (hpk_next k hklt),
          ← intervalIntegral.integral_of_le (hpk_next k hklt)]
      refine hint_meas.aemeasurable.congr ?_
      exact Filter.Eventually.of_forall fun z' => hconv z'
    have hQ_int : ∀ k ∈ Finset.range n,
        Integrable (fun z' => (Q k z z') ^ 2) (vlasovMeasure f 0) := by
      intro k hk
      have hklt : k < n := Finset.mem_range.mp hk
      have hmk := hQ_meas k hk
      have hQb : ∀ z' : Phase, |Q k z z'| ≤ 2 * Cker * T0 := by
        intro z'
        dsimp [Q]
        have hcont_z' := hcont_v z'
        have hint : IntervalIntegrable (fun v => bSourceKernel χ d f Φ v z z')
            volume (p k) (p (k + 1)) := by
          have hcont_u : ContinuousOn (fun v => bSourceKernel χ d f Φ v z z')
              (Set.uIcc (p k) (p (k + 1))) := by
            rw [Set.uIcc_of_le (hpk_next k hklt)]
            exact hcont_z'.mono (fun v hv =>
              ⟨le_trans (hpk_ge k hklt) hv.1, le_trans hv.2 (hpk_le k hklt)⟩)
          exact hcont_u.intervalIntegrable
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := p k) (b := p (k + 1)) (C := 2 * Cker)
          (f := fun v => bSourceKernel χ d f Φ v z z')
          (fun v hv => by
            rw [Set.uIoc_of_le (hpk_next k hklt)] at hv
            have hvI : v ∈ softTimeInterval T0 :=
              hSsub ⟨le_trans (hpk_ge k hklt) (le_of_lt hv.1), le_trans hv.2 (hpk_le k hklt)⟩
            rw [Real.norm_eq_abs]
            dsimp [bSourceKernel]
            calc |regularisedPulledBackKernel 2 χ d f Φ v z z' +
                  regularisedPulledBackKernel 2 χ d f Φ v z' z|
                ≤ |regularisedPulledBackKernel 2 χ d f Φ v z z'| +
                  |regularisedPulledBackKernel 2 χ d f Φ v z' z| := abs_add_le _ _
              _ ≤ Cker + Cker := add_le_add (hCker v hvI z z') (hCker v hvI z' z)
              _ = 2 * Cker := by ring)
        rw [Real.norm_eq_abs] at hnorm
        have hlen : |p (k + 1) - p k| = δ := by
          rw [hdiff k, abs_of_nonneg hδ0]
        rw [hlen] at hnorm
        have hδT' : δ ≤ T0 := hδT
        have hC0 : 0 ≤ 2 * Cker := by positivity
        exact hnorm.trans (le_trans (mul_le_mul_of_nonneg_left hδT' hC0)
          (le_of_eq (by ring)))
      refine Integrable.of_bound (hmk.pow_const 2).aestronglyMeasurable
        ((2 * Cker * T0) ^ 2) ?_
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hQb z') 2
    -- assemble the partition
    have hpart : ∀ z' : Phase,
        (∫ v in a..b, bSourceKernel χ d f Φ v z z') =
          ∑ k ∈ Finset.range n, Q k z z' := by
      intro z'
      have h := intervalIntegral_partition_eq_sum (g := fun v => bSourceKernel χ d f Φ v z z')
        (a := a) (b := b) (h0 := h0) hab (hcont_v z') (by simpa [hndef] using hnpos)
      simpa [Q, p, hΔdef, hndef, hδdef] using h
    have hrow_sum : rowL2 (vlasovMeasure f 0)
        (fun z z' => ∫ v in a..b, bSourceKernel χ d f Φ v z z') z ≤
        ∑ k ∈ Finset.range n, rowL2 (vlasovMeasure f 0) (Q k) z := by
      have hrow_eq : rowL2 (vlasovMeasure f 0)
          (fun z z' => ∫ v in a..b, bSourceKernel χ d f Φ v z z') z =
          rowL2 (vlasovMeasure f 0)
            (fun z z' => ∑ k ∈ Finset.range n, Q k z z') z := by
        unfold rowL2
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
        dsimp only
        rw [hpart z']
      rw [hrow_eq]
      exact rowL2_finset_sum_le (Finset.range n) Q z hQ_meas hQ_int
    refine hrow_sum.trans ?_
    have hsum_piece : ∑ k ∈ Finset.range n, rowL2 (vlasovMeasure f 0) (Q k) z ≤
        ∑ k ∈ Finset.range n, Mpiece := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact hpiece_le k (Finset.mem_range.mp hk) z
    refine hsum_piece.trans ?_
    have hMpiece0 : 0 ≤ Mpiece := by
      dsimp [Mpiece]
      positivity
    have hsum_const : ∑ k ∈ Finset.range n, Mpiece = (n : ℝ) * Mpiece := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const]
    -- final arithmetic bound
    have hMpiece_eq : (n : ℝ) * Mpiece =
        Cs * Real.sqrt CT * ((n : ℝ) * Real.sqrt δ) * Real.sqrt (1 + B) := by
      dsimp [Mpiece]
      have hsqrtδB : Real.sqrt (δ * (1 + B)) = Real.sqrt δ * Real.sqrt (1 + B) :=
        Real.sqrt_mul hδ0 _
      rw [hsqrtδB]
      ring
    rw [hMpiece_eq]
    have hsqrt1B : 0 ≤ Real.sqrt (1 + B) := Real.sqrt_nonneg _
    have hsqrtCT : 0 ≤ Real.sqrt CT := Real.sqrt_nonneg _
    have hCs' : 0 ≤ Cs := hCs0
    -- bound n * sqrt δ
    have hn_sqrtδ : (n : ℝ) * Real.sqrt δ ≤ Real.sqrt (2 * T0 / h0) * Real.sqrt Δ := by
      have hsq1 : ((n : ℝ) * Real.sqrt δ) ^ 2 = (n : ℝ) * Δ := by
        rw [mul_pow, Real.sq_sqrt hδ0]
        have h : δ = Δ / (n : ℝ) := hδdef
        rw [h]
        field_simp [hnRpos.ne']
      have hsq2 : (Real.sqrt (2 * T0 / h0) * Real.sqrt Δ) ^ 2 =
          (2 * T0 / h0) * Δ := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * T0 / h0),
          Real.sq_sqrt hΔ0]
      have hleft0 : 0 ≤ (n : ℝ) * Real.sqrt δ := by positivity
      have hright0 : 0 ≤ Real.sqrt (2 * T0 / h0) * Real.sqrt Δ := by positivity
      have hsqle : ((n : ℝ) * Real.sqrt δ) ^ 2 ≤
          (Real.sqrt (2 * T0 / h0) * Real.sqrt Δ) ^ 2 := by
        rw [hsq1, hsq2]
        have hnh : (n : ℝ) ≤ 2 * T0 / h0 := by
          rw [le_div_iff₀ hh0pos]
          linarith [hnle, hΔT]
        exact mul_le_mul_of_nonneg_right hnh hΔ0
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hright0 hsqle
    have hstep : Cs * Real.sqrt CT * ((n : ℝ) * Real.sqrt δ) * Real.sqrt (1 + B) ≤
        Cs * Real.sqrt CT * (Real.sqrt (2 * T0 / h0) * Real.sqrt Δ) *
          Real.sqrt (1 + B) := by
      have h1 : Cs * Real.sqrt CT * ((n : ℝ) * Real.sqrt δ) ≤
          Cs * Real.sqrt CT * (Real.sqrt (2 * T0 / h0) * Real.sqrt Δ) :=
        mul_le_mul_of_nonneg_left hn_sqrtδ (mul_nonneg hCs' hsqrtCT)
      exact mul_le_mul_of_nonneg_right h1 hsqrt1B
    refine hstep.trans ?_
    have hfac : Cs * Real.sqrt CT * (Real.sqrt (2 * T0 / h0) * Real.sqrt Δ) *
          Real.sqrt (1 + B) =
        (Cs * (Real.sqrt CT * Real.sqrt (2 * T0 / h0))) *
          (Real.sqrt Δ * Real.sqrt (1 + B)) := by ring
    rw [hfac]
    have hprod_sqrt : Real.sqrt Δ * Real.sqrt (1 + B) = Real.sqrt (Δ * (1 + B)) :=
      (Real.sqrt_mul hΔ0 _).symm
    rw [hprod_sqrt]
    have hcoeff : Cs * (Real.sqrt CT * Real.sqrt (2 * T0 / h0)) ≤
        Cs * Real.sqrt Kfac := by
      refine mul_le_mul_of_nonneg_left ?_ hCs'
      have hle : Real.sqrt CT * Real.sqrt (2 * T0 / h0) ≤
          Real.sqrt CT * Real.sqrt (max 1 (2 * T0 / h0)) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _))
          (Real.sqrt_nonneg _)
      have hK : Real.sqrt Kfac = Real.sqrt CT * Real.sqrt (max 1 (2 * T0 / h0)) := by
        dsimp [Kfac]
        exact Real.sqrt_mul hCT0 _
      rwa [hK]
    exact mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)

end RieszChaos.ProofsB.SoftGrad
