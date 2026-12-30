module

public import RieszChaos.ProofsB.S10.R1.R1Wrappers
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.ProofsB.S3.GoodInputsS2

@[expose] public section
/-!
# Bad-event control for the diagonal `k = b` sector

The `L^{4/3}` bound for the bare kernel is obtained from `bk_weight` and the
local `L^p` integrability of `|x|^{-p}` for `p < 3`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB RieszChaos.Proofs

lemma isRieszExponent_four_thirds {α : ℝ} (hα : IsRieszExponent α)
    (hα2 : α ≤ maxSubcriticalAlpha) : IsRieszExponent ((4 / 3 : ℝ) * α) := by
  constructor
  · nlinarith [hα.one_lt]
  · have hmax : maxSubcriticalAlpha < 9 / 4 := by
      rw [maxSubcriticalAlpha_eq]; norm_num
    nlinarith [hα2, hmax, hα.pos]

lemma Kforce_rpow43_eq_kernel {α : ℝ} (hα : IsRieszExponent α)
    (z z' : Phase) :
    (Kforce α z z') ^ (4 / 3 : ℝ) =
      ‖rieszKernel ((4 / 3 : ℝ) * α) (position z' - position z)‖ := by
  unfold Kforce
  rw [RieszChaos.Proofs.be_K_norm_comm α (position z) (position z')]
  by_cases h : position z' - position z = 0
  · rw [h, rieszKernel_zero α, rieszKernel_zero ((4 / 3 : ℝ) * α)]
    simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  · rw [norm_rieszKernel α h, norm_rieszKernel ((4 / 3 : ℝ) * α) h]
    have hpos : 0 ≤ ‖position z' - position z‖ := norm_nonneg _
    rw [← Real.rpow_mul hpos]
    congr 1
    ring

lemma measurable_ofReal_rpow_norm (β : ℝ) :
    Measurable (fun y : Pos => ENNReal.ofReal (‖y‖ ^ (-β))) :=
  (measurable_norm.pow_const (-β)).ennreal_ofReal

lemma measurable_ofReal_bkA :
    Measurable (fun y : Pos => ENNReal.ofReal (bkA y)) := by
  unfold bkA
  exact (((measurable_const.add measurable_norm).pow_const (-(4 : ℝ))).ennreal_ofReal)

lemma bkA_conv_rpow_uniform {β : ℝ} (hβ : IsRieszExponent β) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x : Pos,
      ∫⁻ y : Pos, ENNReal.ofReal (‖x - y‖ ^ (-β)) * ENNReal.ofReal (bkA y)
        ∂(volume : Measure Pos) ≤ M := by
  let g : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y‖ ^ (-β))
  have hg : Measurable g := measurable_ofReal_rpow_norm β
  let B1 : ℝ≥0∞ := ∫⁻ y in Metric.ball (0 : Pos) 2, g y ∂(volume : Measure Pos)
  have hB1 : B1 < ⊤ := bk_ball_integral_lt_top hβ
  let M : ℝ≥0∞ := B1 + ∫⁻ y : Pos, ENNReal.ofReal (bkA y) ∂(volume : Measure Pos)
  have hM : M ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨hB1.ne, bkA_integral_lt_top.ne⟩
  refine ⟨M, hM, ?_⟩
  intro x
  let f : Pos → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (‖x - y‖ ^ (-β)) * ENNReal.ofReal (bkA y)
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun y : Pos => ENNReal.ofReal (‖x - y‖ ^ (-β))) := by
      have hsub : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
      exact (hsub.norm.pow_const (-β)).ennreal_ofReal
    exact h1.mul measurable_ofReal_bkA
  let s : Set Pos := Metric.closedBall x 1
  have hs_meas : MeasurableSet s := measurableSet_closedBall
  have hsplit := lintegral_add_compl (μ := (volume : Measure Pos)) f hs_meas
  have hball : ∫⁻ y in s, f y ∂(volume : Measure Pos) ≤ B1 := by
    have hstep1 : ∫⁻ y in s, f y ∂(volume : Measure Pos) ≤
        ∫⁻ y in s, g (y + (-x)) ∂(volume : Measure Pos) := by
      refine setLIntegral_mono' hs_meas (fun y hy => ?_)
      have hbk : ENNReal.ofReal (bkA y) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (bkA_le_one y)
      have hle : f y ≤ ENNReal.ofReal (‖x - y‖ ^ (-β)) := by
        calc ENNReal.ofReal (‖x - y‖ ^ (-β)) * ENNReal.ofReal (bkA y)
            ≤ ENNReal.ofReal (‖x - y‖ ^ (-β)) * 1 :=
              mul_le_mul_of_nonneg_left hbk zero_le
          _ = ENNReal.ofReal (‖x - y‖ ^ (-β)) := mul_one _
      refine hle.trans_eq ?_
      have hinv : ‖x - y‖ = ‖y + (-x)‖ := by
        rw [← norm_neg (x - y)]
        congr 1
        abel
      rw [hinv]
    have hmp := measurePreserving_add_right (volume : Measure Pos) (-x)
    have hpre : (fun y : Pos => y + (-x)) ⁻¹' Metric.closedBall (0 : Pos) 1 = s := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right,
        dist_eq_norm, s]
      have h1 : y + (-x) - 0 = y - x := by abel
      rw [h1, norm_sub_rev]
    have hcomp := hmp.setLIntegral_comp_preimage (s := Metric.closedBall (0 : Pos) 1)
      (f := g) measurableSet_closedBall hg
    rw [hpre] at hcomp
    refine hstep1.trans ?_
    rw [hcomp]
    exact lintegral_mono_set (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  have hcompl : ∫⁻ y in sᶜ, f y ∂(volume : Measure Pos) ≤
      ∫⁻ y : Pos, ENNReal.ofReal (bkA y) ∂(volume : Measure Pos) := by
    have hmono : ∫⁻ y in sᶜ, f y ∂(volume : Measure Pos) ≤
        ∫⁻ y in sᶜ, ENNReal.ofReal (bkA y) ∂(volume : Measure Pos) := by
      refine setLIntegral_mono' hs_meas.compl (fun y hy => ?_)
      have hy' : 1 < ‖x - y‖ := by
        have hnot : ¬ ‖y - x‖ ≤ 1 := by
          simpa [s, Metric.mem_closedBall, dist_eq_norm] using hy
        have hgt : 1 < ‖y - x‖ := lt_of_not_ge hnot
        simpa [norm_sub_rev] using hgt
      have hpow : ‖x - y‖ ^ (-β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy'.le (by linarith [hβ.pos])
      have h1 : ENNReal.ofReal (‖x - y‖ ^ (-β)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hpow
      calc ENNReal.ofReal (‖x - y‖ ^ (-β)) * ENNReal.ofReal (bkA y)
          ≤ 1 * ENNReal.ofReal (bkA y) := mul_le_mul_of_nonneg_right h1 zero_le
        _ = ENNReal.ofReal (bkA y) := one_mul _
    refine hmono.trans ?_
    exact setLIntegral_le_lintegral (sᶜ) (fun y : Pos => ENNReal.ofReal (bkA y))
  rw [← hsplit]
  exact add_le_add hball hcompl

lemma Kforce_rpow43_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha) :
    ∃ Kr43 : ℝ, 0 ≤ Kr43 ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z' : Phase, ENNReal.ofReal ((Kforce α z z') ^ (4 / 3 : ℝ))
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr43 := by
  have hβ : IsRieszExponent ((4 / 3 : ℝ) * α) := isRieszExponent_four_thirds hα hα2
  obtain ⟨M, hMtop, hM⟩ := bkA_conv_rpow_uniform hβ
  obtain ⟨c, hctop, hc⟩ := bk_weight hbase
  have hcM : c * M ≠ ⊤ := ENNReal.mul_ne_top hctop.ne hMtop
  refine ⟨(c * M).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s hs z
  let g : Pos → ℝ≥0∞ := fun u => ENNReal.ofReal (‖u‖ ^ (-((4 / 3 : ℝ) * α)))
  have hg : Measurable g := measurable_ofReal_rpow_norm _
  have hEqfun : (fun z' : Phase => ENNReal.ofReal ((Kforce α z z') ^ (4 / 3 : ℝ))) =
      fun z' : Phase => g (position z - position z') := by
    funext z'
    rw [Kforce_rpow43_eq_kernel hα]
    unfold g
    by_cases h : position z' - position z = 0
    · have hx : position z - position z' = 0 := by
        rw [← neg_sub, h, neg_zero]
      rw [h, hx, rieszKernel_zero, norm_zero, Real.zero_rpow (by linarith [hβ.pos])]
    · rw [norm_rieszKernel _ h]
      congr 2
      rw [norm_sub_rev]
  rw [hEqfun]
  have h1 := hc s hs g hg (position z)
  have h2 : c * ∫⁻ y : Pos, g (position z - y) * ENNReal.ofReal (bkA y)
        ∂(volume : Measure Pos) ≤ c * M :=
    mul_le_mul_of_nonneg_left (hM (position z)) zero_le
  have hfin : c * ∫⁻ y : Pos, g (position z - y) * ENNReal.ofReal (bkA y)
        ∂(volume : Measure Pos) ≤ c * M := h2
  have hle : ∫⁻ w : Phase, g (position z - w.1) ∂(vlasovMeasure f s) ≤ c * M :=
    h1.trans hfin
  calc ∫⁻ z' : Phase, g (position z - position z') ∂(vlasovMeasure f s)
      = ∫⁻ w : Phase, g (position z - w.1) ∂(vlasovMeasure f s) := rfl
    _ ≤ c * M := hle
    _ = ENNReal.ofReal (c * M).toReal := (ENNReal.ofReal_toReal hcM).symm

lemma productLaw_Kforce_rpow43_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hα2 : α ≤ maxSubcriticalAlpha) {hs : s ∈ profileTimeInterval T} {a b : Fin N} (hab : a ≠ b)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    ∃ Kr43 : ℝ, 0 ≤ Kr43 ∧
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))
          ∂(productLaw f s N) ≤ ENNReal.ofReal Kr43 := by
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_rpow43_lintegral_le (f := f) hbase hα hα2
  refine ⟨Kr, hKr0, ?_⟩
  let F : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal ((Kforce α c z) ^ (4 / 3 : ℝ))
  have hFmeas : Measurable (Function.uncurry F) := by
    have hβ := isRieszExponent_four_thirds hα hα2
    have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
      have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
      have h := (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
      convert h using 1
      funext q
      rfl
    have hnorm : Measurable (fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.1 - position p.2)‖) :=
      (((RieszChaos.Proofs.pr_rieszKernel_measurable _).comp hpos).norm).ennreal_ofReal
    have hEq : Function.uncurry F =
        fun p : Phase × Phase =>
          ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.1 - position p.2)‖ := by
      funext p
      simp only [Function.uncurry, F]
      rw [Kforce_rpow43_eq_kernel hα (p.2) (p.1)]
    rw [hEq]
    exact hnorm
  have hFB : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr := by
    intro c
    exact hKr s hs c
  have hmain := productLaw_left_le (f := f) (s := s) (N := N) hab F hFmeas hFB
  exact hmain

/-- ENNReal Hölder bound on the complement of an event, with exponents `4/3` and `4`. -/
lemma holder_bad_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Set Ω} (hB : MeasurableSet B)
    {H : Ω → ℝ} (hHmeas : Measurable H) (hHnn : ∀ x, 0 ≤ H x)
    {C : ℝ} (hC : 0 ≤ C)
    (hHL43 : ∫⁻ x, ENNReal.ofReal (H x ^ (4 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    {Mp : ℝ} (hprob : μ.real B ≤ Mp) (hMp : 0 ≤ Mp) :
    ∫⁻ x in B, ENNReal.ofReal (H x) ∂μ ≤
      ENNReal.ofReal (C ^ (3 / 4 : ℝ) * Mp ^ (1 / 4 : ℝ)) := by
  let f : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (H x) ^ (4 / 3 : ℝ)
  let g : Ω → ℝ≥0∞ := B.indicator (1 : Ω → ℝ≥0∞)
  have hf_eq : f = fun x => ENNReal.ofReal (H x ^ (4 / 3 : ℝ)) := by
    funext x
    simp only [f]
    exact ENNReal.ofReal_rpow_of_nonneg (x := H x) (p := (4 / 3 : ℝ)) (hHnn x)
      (by norm_num)
  have hf_meas : Measurable f := hHmeas.ennreal_ofReal.pow_const _
  have hg_meas : Measurable g := measurable_const.indicator hB
  have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := f) (g := g)
    hf_meas.aemeasurable hg_meas.aemeasurable (p := 3 / 4) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hLHS : (fun x => f x ^ (3 / 4 : ℝ) * g x ^ (1 / 4 : ℝ)) =
      B.indicator (fun x => ENNReal.ofReal (H x)) := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hgx : g x = 1 := by simp [g, hx]
      have hgq : g x ^ (1 / 4 : ℝ) = 1 := by rw [hgx]; simp
      rw [hgq, mul_one]
      simp only [f]
      calc (ENNReal.ofReal (H x) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
          = ENNReal.ofReal (H x) ^ ((4 / 3 : ℝ) * (3 / 4 : ℝ)) := by
              rw [ENNReal.rpow_mul]
        _ = ENNReal.ofReal (H x) := by norm_num
    · rw [Set.indicator_of_notMem hx]
      have hgx : g x = 0 := by simp [g, Set.indicator_of_notMem hx]
      have hgq : g x ^ (1 / 4 : ℝ) = 0 := by
        rw [hgx]
        simp
      rw [hgq, mul_zero]
  have hint_eq : ∫⁻ x in B, ENNReal.ofReal (H x) ∂μ =
      ∫⁻ x, f x ^ (3 / 4 : ℝ) * g x ^ (1 / 4 : ℝ) ∂μ := by
    rw [hLHS, lintegral_indicator hB]
  rw [hint_eq]
  have hfint : ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal C := by
    simpa [hf_eq] using hHL43
  have hgint : ∫⁻ x, g x ∂μ ≤ ENNReal.ofReal Mp := by
    have h1 : ∫⁻ x, g x ∂μ = μ B := by
      rw [show g = B.indicator (1 : Ω → ℝ≥0∞) from rfl, lintegral_indicator_one hB]
    rw [h1]
    have hfin : μ B ≠ ⊤ := measure_ne_top μ B
    rw [measureReal_def] at hprob
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hprob
  have hpow1 : (∫⁻ x, f x ∂μ) ^ (3 / 4 : ℝ) ≤ (ENNReal.ofReal C) ^ (3 / 4 : ℝ) :=
    ENNReal.rpow_le_rpow hfint (by norm_num)
  have hpow2 : (∫⁻ x, g x ∂μ) ^ (1 / 4 : ℝ) ≤ (ENNReal.ofReal Mp) ^ (1 / 4 : ℝ) :=
    ENNReal.rpow_le_rpow hgint (by norm_num)
  have hmul := mul_le_mul hpow1 hpow2 zero_le zero_le
  refine hholder.trans (hmul.trans ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
  rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hMp (by norm_num)]

end RieszChaos.ProofsB.S10.R1
