module

public import RieszChaos.ProofsB.IndBInputs

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-!
# Pair integrability of the Riesz kernel under the product law (`IndBPair`)

* `indb_pi_pair_map`: for `i ≠ k`, the pair `(Z i, Z k)` under `Measure.pi` has law `μ ⊗ μ`.
* `indb_kernel_norm_eq`: `‖rieszKernel α u‖ = ‖u‖ ^ (-α)` for every `u` (with `1 < α`).
* `indb_loc_lintegral_lt_top`: the local majorant `1_{|u|<1} |u|^{-α}` is integrable.
-/

/-- Two-coordinate marginal of a product measure: for `i ≠ k` the pair `(Z i, Z k)` has
law `μ ⊗ μ` under `Measure.pi`. -/
lemma indb_pi_pair_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {i k : Fin N} (hik : i ≠ k) :
    Measure.map (fun Z : Fin N → Ω => (Z i, Z k)) (Measure.pi fun _ : Fin N => μ)
      = μ.prod μ := by
  have hmeas : Measurable (fun Z : Fin N → Ω => (Z i, Z k)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hpre : (fun Z : Fin N → Ω => (Z i, Z k)) ⁻¹' (s ×ˢ t)
      = Set.pi univ (fun j : Fin N => if j = i then s else if j = k then t else univ) := by
    ext Z
    simp only [mem_preimage, mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hji : j = i
      · rw [if_pos hji, hji]; exact h1
      · by_cases hjk : j = k
        · rw [if_neg hji, if_pos hjk, hjk]; exact h2
        · rw [if_neg hji, if_neg hjk]; exact mem_univ _
    · intro h
      have h1 : Z i ∈ s := by
        have := h i
        rw [if_pos rfl] at this
        exact this
      have h2 : Z k ∈ t := by
        have := h k
        rw [if_neg (Ne.symm hik), if_pos rfl] at this
        exact this
      exact ⟨h1, h2⟩
  rw [hpre, Measure.pi_pi]
  have hsplit := Finset.mul_prod_erase (Finset.univ) (fun j : Fin N =>
    μ (if j = i then s else if j = k then t else univ)) (Finset.mem_univ i)
  have hsplit2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin N)).erase i)
    (fun j : Fin N => μ (if j = i then s else if j = k then t else univ))
    (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)
  have hone : ∏ j ∈ (((Finset.univ : Finset (Fin N)).erase i).erase k),
      μ (if j = i then s else if j = k then t else univ) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj'.2).1
    have hjk : j ≠ k := hj'.1
    simp [hji, hjk]
  rw [← hsplit, ← hsplit2, hone, mul_one]
  simp [hik.symm]

/-- The Riesz kernel has norm `‖u‖ ^ (-α)` for every `u` (value `0` at `u = 0`). -/
lemma indb_kernel_norm_eq {α : ℝ} (hα : 0 < α) (u : Pos) :
    ‖rieszKernel α u‖ = ‖u‖ ^ (-α) := by
  by_cases hu : u = 0
  · subst hu
    rw [rieszKernel_zero, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hα.ne')]
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [rieszKernel_of_ne_zero α hu, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hn.le _)]
    have hexp : -α = -(1 + α) + 1 := by ring
    rw [hexp, Real.rpow_add hn, Real.rpow_one]

/-- Measurability of the norm of the Riesz kernel. -/
lemma indb_kernel_norm_measurable (α : ℝ) : Measurable (fun u : Pos => ‖u‖ ^ (-α)) :=
  measurable_norm.pow_const _

/-- The Riesz exponent is below the dimension `3`, so `|u|^(-α)` is integrable near `0`. -/
lemma indb_ball_rpow_integrableOn {α : ℝ} (hα3 : α < 3) :
    IntegrableOn (fun u : Pos => ‖u‖ ^ (-α)) (Metric.ball (0 : Pos) 1) := by
  have hfr : (Module.finrank ℝ Pos : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (by
      rw [finrank_euclideanSpace_fin]; norm_num) (by rw [hfr]; exact hα3) ?_
    (indb_kernel_norm_measurable α).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The local majorant `1_{|u|<1} |u|^(-α)` has finite lower Lebesgue integral. -/
lemma indb_loc_lintegral_lt_top {α : ℝ} (hα3 : α < 3) :
    ∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u) < ∞ := by
  have hI : Integrable ((Metric.ball (0 : Pos) 1).indicator (fun u : Pos => ‖u‖ ^ (-α)))
      (volume : Measure Pos) :=
    (indb_ball_rpow_integrableOn hα3).integrable_indicator Metric.isOpen_ball.measurableSet
  exact hI.lintegral_lt_top

/-- A uniform bound for the spatial marginal of `f t` in lower integral form: the velocity
integral of `f t (x, ·)` is bounded independently of `x`, by the Schwartz decay in `v`. -/
lemma indb_spatial_lintegral_le {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hd : (Module.finrank ℝ Pos : ℝ) < 4) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ x : Pos,
      ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v)) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hbase.schwartz.bound 0 4
  have hg : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) (volume : Measure Pos) :=
    integrable_rpow_neg_one_add_norm_sq hd
  have hrp : ∀ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    intro v
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hbound : ∀ x v : Pos, f t (x, v) ≤ C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    intro x v
    have h := hC t ht (x, v)
    rw [norm_iteratedFDeriv_zero] at h
    have hJ : japaneseBracket (x, v) ^ 4 = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      unfold japaneseBracket phaseNormSq
      have hsq : Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 = 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) :=
        Real.sq_sqrt (by positivity)
      calc Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 4
          = (Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2) ^ 2 := by ring
        _ = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by rw [hsq]
    rw [hJ] at h
    have hP : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
    have hle : (1 + ‖v‖ ^ 2) ^ 2 ≤ (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [sq_nonneg ‖x‖]
    have hfnn : 0 ≤ ‖f t (x, v)‖ := norm_nonneg _
    have hprod : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2 ≤ C := by
      have h2 : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2
          ≤ ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hle hfnn
      have h3 : ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 ≤ C := by
        rw [mul_comm]; exact h
      exact h2.trans h3
    rw [hrp v]
    have hfle : f t (x, v) ≤ ‖f t (x, v)‖ := Real.le_norm_self _
    have : ‖f t (x, v)‖ ≤ C * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hP]
      linarith [hprod]
    linarith [this, mul_comm C (((1 + ‖v‖ ^ 2) ^ 2)⁻¹)]
  refine ⟨∫⁻ v : Pos, ENNReal.ofReal (C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)), ?_, fun x => ?_⟩
  · exact (hg.const_mul C).lintegral_lt_top.ne
  · exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hbound x v)

/-- Measurability of the one-particle density `z ↦ ofReal (f s z)`. -/
lemma indb_fs_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
  ENNReal.measurable_ofReal.comp (hbase.schwartz.contDiff s hs).continuous.measurable

/-- The pointwise splitting `|u|^(-α) R ≤ M 1_{|u|<1} |u|^(-α) + R` for `R ≤ M`. -/
lemma indb_pointwise_loc {α : ℝ} (hα : 0 < α) {u : Pos} {R Mρ : ENNReal} (hR : R ≤ Mρ) :
    ENNReal.ofReal (‖u‖ ^ (-α)) * R
      ≤ Mρ * ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator (fun u : Pos => ‖u‖ ^ (-α)) u)
        + R := by
  by_cases hu : ‖u‖ < 1
  · have hmem : u ∈ Metric.ball (0 : Pos) 1 := by
      rw [mem_ball_zero_iff]; exact hu
    rw [Set.indicator_of_mem hmem]
    calc ENNReal.ofReal (‖u‖ ^ (-α)) * R ≤ ENNReal.ofReal (‖u‖ ^ (-α)) * Mρ :=
          by gcongr
      _ = Mρ * ENNReal.ofReal (‖u‖ ^ (-α)) := mul_comm _ _
      _ ≤ _ := le_self_add
  · have hu1 : 1 ≤ ‖u‖ := not_lt.mp hu
    have hmem : u ∉ Metric.ball (0 : Pos) 1 := by
      rw [mem_ball_zero_iff]; exact not_lt.mpr hu1
    rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero, mul_zero, zero_add]
    have h1 : ‖u‖ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    have h2 : ENNReal.ofReal (‖u‖ ^ (-α)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
    calc ENNReal.ofReal (‖u‖ ^ (-α)) * R ≤ 1 * R := by gcongr
      _ = R := one_mul R

/-- Inner integral against `vlasovMeasure f s` of a function of the position of the second
argument: the velocity integral gives the spatial marginal `R (x') = ∫⁻ v', f s (x', v')`. -/
lemma indb_inner_eq {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (x : Pos) :
    ∫⁻ z : Phase, ENNReal.ofReal (‖x - z.1‖ ^ (-α)) ∂(vlasovMeasure f s)
      = ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) *
          ENNReal.ofReal (‖x - x'‖ ^ (-α)) := by
  have hfm := indb_fs_measurable hbase hs
  have hgm : Measurable (fun z : Phase => ENNReal.ofReal (‖x - z.1‖ ^ (-α))) :=
    ENNReal.measurable_ofReal.comp
      ((indb_kernel_norm_measurable α).comp (measurable_const.sub measurable_fst))
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm hgm, Measure.volume_eq_prod]
  rw [lintegral_prod _ ((hfm.mul hgm).aemeasurable)]
  refine lintegral_congr fun x' => ?_
  simp only [Pi.mul_apply]
  have hae : AEMeasurable (fun v' : Pos => ENNReal.ofReal (f s (x', v'))) volume :=
    (hfm.comp measurable_prodMk_left).aemeasurable
  rw [lintegral_mul_const'' _ hae]

/-- The spatial marginal has total mass one. -/
lemma indb_R_lintegral_eq_one {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')) = 1 := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hfm := indb_fs_measurable hbase hs
  have h1 : ∫⁻ z : Phase, ENNReal.ofReal (f s z) ∂(volume : Measure Phase) = 1 := by
    have h := measure_univ (μ := vlasovMeasure f s)
    unfold vlasovMeasure at h
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h1, Measure.volume_eq_prod]
  exact (lintegral_prod _ (hfm.aemeasurable)).symm

/-- Translation-invariant bound for the inner integral: `∫⁻ R(x') 1_{ball}-majorant ≤ C`. -/
lemma indb_inner_le {α : ℝ} (hα : 0 < α) {R : Pos → ENNReal} {Mρ : ENNReal} (hMρ : Mρ ≠ ⊤)
    (hR : ∀ x' : Pos, R x' ≤ Mρ) (x : Pos) :
    ∫⁻ x' : Pos, R x' * ENNReal.ofReal (‖x - x'‖ ^ (-α))
      ≤ Mρ * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u)) + (∫⁻ x' : Pos, R x') := by
  set Loc : Pos → ℝ := (Metric.ball (0 : Pos) 1).indicator (fun u : Pos => ‖u‖ ^ (-α)) with hLoc
  have hLocm : Measurable (fun u : Pos => ENNReal.ofReal (Loc u)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (Measurable.indicator (indb_kernel_norm_measurable α) measurableSet_ball)
  have hpt : ∀ x' : Pos, R x' * ENNReal.ofReal (‖x - x'‖ ^ (-α))
      ≤ Mρ * ENNReal.ofReal (Loc (x - x')) + R x' := by
    intro x'
    rw [mul_comm]
    exact indb_pointwise_loc hα (hR x')
  have hmeas_loc : Measurable (fun x' : Pos => Mρ * ENNReal.ofReal (Loc (x - x'))) :=
    measurable_const.mul (hLocm.comp (measurable_const.sub measurable_id))
  calc (∫⁻ x' : Pos, R x' * ENNReal.ofReal (‖x - x'‖ ^ (-α)))
      ≤ ∫⁻ x' : Pos, (Mρ * ENNReal.ofReal (Loc (x - x')) + R x') :=
        lintegral_mono hpt
    _ = (∫⁻ x' : Pos, Mρ * ENNReal.ofReal (Loc (x - x'))) + (∫⁻ x' : Pos, R x') :=
        lintegral_add_left hmeas_loc _
    _ = Mρ * (∫⁻ x' : Pos, ENNReal.ofReal (Loc (x - x'))) + (∫⁻ x' : Pos, R x') :=
        congrArg (· + ∫⁻ x' : Pos, R x') (lintegral_const_mul' Mρ _ hMρ)
    _ = Mρ * (∫⁻ u : Pos, ENNReal.ofReal (Loc u)) + (∫⁻ x' : Pos, R x') :=
        congrArg (fun a => Mρ * a + ∫⁻ x' : Pos, R x')
          (((volume : Measure Pos).measurePreserving_sub_left x).lintegral_comp hLocm)

/-- The pair integral of `|x - x'|^(-α)` against `μ ⊗ μ` is finite, for `1 < α < 3`. -/
lemma indb_pair_lintegral_lt_top {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 1 < α) (hα3 : α < 3) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∫⁻ q : Phase × Phase, ENNReal.ofReal (‖q.1.1 - q.2.1‖ ^ (-α))
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) < ⊤ := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hfr4 : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨Mρ, hMρ, hR⟩ := indb_spatial_lintegral_le hbase hs hfr4
  have hA := indb_loc_lintegral_lt_top hα3
  have hα0 : 0 < α := by linarith
  have hG : Measurable (fun q : Phase × Phase => ENNReal.ofReal (‖q.1.1 - q.2.1‖ ^ (-α))) :=
    ENNReal.measurable_ofReal.comp ((indb_kernel_norm_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hC : Mρ * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hMρ hA.ne, ENNReal.one_ne_top⟩
  have hinner : ∀ z : Phase,
      (∫⁻ z' : Phase, ENNReal.ofReal (‖z.1 - z'.1‖ ^ (-α)) ∂(vlasovMeasure f s))
        ≤ Mρ * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
            (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1 := by
    intro z
    rw [indb_inner_eq hbase hs z.1]
    calc (∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) *
            ENNReal.ofReal (‖z.1 - x'‖ ^ (-α)))
        ≤ Mρ * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
            (fun u : Pos => ‖u‖ ^ (-α)) u)) + (∫⁻ x' : Pos, ∫⁻ v' : Pos,
              ENNReal.ofReal (f s (x', v'))) :=
          indb_inner_le hα0 hMρ (R := fun x' : Pos => ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')))
            (fun x' => hR x') z.1
      _ = Mρ * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
            (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1 := by
          rw [indb_R_lintegral_eq_one hbase hframe hs]
  rw [lintegral_prod _ hG.aemeasurable]
  calc (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal (‖z.1 - z'.1‖ ^ (-α))
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s))
      ≤ ∫⁻ z : Phase, (Mρ * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
            (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1) ∂(vlasovMeasure f s) := lintegral_mono hinner
    _ = (Mρ * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
            (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1) * (vlasovMeasure f s) Set.univ :=
          lintegral_const _
    _ < ⊤ := by
          rw [measure_univ, mul_one]
          exact lt_top_iff_ne_top.mpr hC

/-- **Pair integrability of the Riesz kernel** under the two-particle law `μ ⊗ μ`. -/
lemma indb_pair_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 1 < α) (hα3 : α < 3) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (fun q : Phase × Phase => ‖rieszKernel α (position q.1 - position q.2)‖)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  have hα0 : 0 < α := by linarith
  have heq : (fun q : Phase × Phase => ‖rieszKernel α (position q.1 - position q.2)‖)
      = fun q : Phase × Phase => ‖q.1.1 - q.2.1‖ ^ (-α) :=
    funext fun q => indb_kernel_norm_eq hα0 _
  have hG : Measurable (fun q : Phase × Phase => ‖q.1.1 - q.2.1‖ ^ (-α)) :=
    (indb_kernel_norm_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  rw [heq]
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  have hfin := indb_pair_lintegral_lt_top hα hα3 hbase hframe hs
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q =>
    Real.rpow_nonneg (norm_nonneg _) _)).2 hfin

/-- **Hypothesis `hKi` of `ind_int_mshPClamp`.** For `i ≠ k`, the pairwise kernel norm is
integrable under the product law at a time `s` of the time interval. -/
lemma indb_hKi {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ}
    (hα : 1 < α) (hα3 : α < 3) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (i k : Fin N) (hik : i ≠ k) :
    Integrable (fun Z : Fin N → Phase => ‖rieszKernel α (position (Z i) - position (Z k))‖)
      (productLaw f s N) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hPL : productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) := rfl
  have hφ : Measurable (fun Z : Fin N → Phase => (Z i, Z k)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have hg := indb_pair_integrable hα hα3 hbase hframe hs
  have hmap := indb_pi_pair_map (μ := vlasovMeasure f s) (N := N) hik
  rw [hPL]
  have hgm : AEStronglyMeasurable
      (fun q : Phase × Phase => ‖rieszKernel α (position q.1 - position q.2)‖)
      (Measure.map (fun Z : Fin N → Phase => (Z i, Z k))
        (Measure.pi fun _ : Fin N => vlasovMeasure f s)) := by
    rw [hmap]; exact hg.aestronglyMeasurable
  have hint : Integrable (fun q : Phase × Phase => ‖rieszKernel α (position q.1 - position q.2)‖)
      (Measure.map (fun Z : Fin N → Phase => (Z i, Z k))
        (Measure.pi fun _ : Fin N => vlasovMeasure f s)) := by
    rw [hmap]; exact hg
  exact (integrable_map_measure hgm hφ.aemeasurable).mp hint

end RieszChaos.ProofsB
