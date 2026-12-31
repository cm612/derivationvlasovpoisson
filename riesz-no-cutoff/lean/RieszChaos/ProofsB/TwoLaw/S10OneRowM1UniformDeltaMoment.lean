module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.TwoLawAuxA
public import RieszChaos.ProofsB.S10.OneRow.M1UniformDeltaMoment
public import RieszChaos.ProofsB.TwoLaw.IndBPair
public import RieszChaos.ProofsB.TwoLaw.IndDSplit
public import RieszChaos.ProofsB.TwoLaw.S10AllRS10AllRMeas
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1DeltaPointwise
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1MomentBounds
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Wrappers
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1UniformDeltaMoment`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma indb_spatial_lintegral_le_uniform_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) (hd : (Module.finrank ℝ Pos : ℝ) < 4) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v)) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hbase.schwartz.bound 0 4
  have hg : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) (volume : Measure Pos) :=
    integrable_rpow_neg_one_add_norm_sq hd
  have hrp : ∀ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    intro v
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hbound : ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      f t (x, v) ≤ C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    intro t ht x v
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
  refine ⟨∫⁻ v : Pos, ENNReal.ofReal (C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)), ?_, ?_⟩
  · exact (hg.const_mul C).lintegral_lt_top.ne
  · intro t ht x
    exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hbound t ht x v)

theorem indd_mu_kernel_bound_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) ∂(vlasovMeasure lawD s)
        ≤ ENNReal.ofReal C := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hd : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨M, hMne, hMx⟩ := indb_spatial_lintegral_le_uniform_law hbase hd
  have hI := indb_loc_lintegral_lt_top (α := α) hα.2
  obtain ⟨MR, hMRne, hMR⟩ := indb_R_lintegral_le_gen hbase
  have hM' : M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + MR ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hMne hI.ne, hMRne⟩
  refine ⟨(M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + MR).toReal, ENNReal.toReal_nonneg, fun s hs x => ?_⟩
  rw [ENNReal.ofReal_toReal hM']
  have hkey : ∀ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) =
      ENNReal.ofReal (‖x - z.1‖ ^ (-α)) := by
    intro z
    rw [indb_kernel_norm_eq hα0]
    rfl
  simp_rw [hkey]
  rw [indb_inner_eq_gen hbase hs x]
  calc _ ≤ M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u)) +
        ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (lawD s (x', v')) :=
        indb_inner_le hα0 hMne (R := fun x' => ∫⁻ v' : Pos, ENNReal.ofReal (lawD s (x', v')))
          (fun x' => hMx s hs x') x
    _ ≤ _ := add_le_add le_rfl (hMR s hs)

theorem indd_field_bound_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f s x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := gaA_mu_kernel_bound_f_uniform hα hbase.toGPath
  refine ⟨C, hC0, fun s hs x => ?_⟩
  have hmeasK : Measurable (fun z : Phase => rieszKernel α (x - position z)) :=
    (indd_kernel_meas α).comp (measurable_const.sub measurable_fst)
  rw [indd_marginal_gen hα hbase hframe hs x]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    hmeasK.norm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC0 (hC s hs x)

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

lemma Kforce_pair_L1_le_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ a b : Fin N, a ≠ b →
        ∫⁻ Z : Config N, ENNReal.ofReal (Kforce α (Z a) (Z b))
            ∂(productLaw (lawN N) s N) ≤ ENNReal.ofReal CK := by
  obtain ⟨CK, hCK0, hCK⟩ :=
    RieszChaos.ProofsB.indd_mu_kernel_bound_uniform_gen (Φ := flow.Φ) hα hbase hframe
  refine ⟨CK, hCK0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _hN
  intro s hs a b hab
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  let F : Phase → Phase → ℝ≥0∞ := fun z c => ENNReal.ofReal (Kforce α z c)
  have hFmeas : Measurable (Function.uncurry F) := by
    have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
      have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
      exact (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
    have hnorm : Measurable (fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel α (position p.1 - position p.2)‖) :=
      (((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm).ennreal_ofReal
    have hEq : Function.uncurry F = fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel α (position p.1 - position p.2)‖ := by
      funext p
      simp only [Function.uncurry, F, Kforce]
    rw [hEq]
    exact hnorm
  have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal CK := by
    intro c
    have hEq : (fun z : Phase => F z c) =
        fun z : Phase => ENNReal.ofReal
          ‖rieszKernel α (position c - position z)‖ := by
      funext z
      simp only [F, Kforce]
      rw [RieszChaos.Proofs.be_K_norm_comm α (position z) (position c)]
    rw [hEq]
    exact (hbase.lintegral_lawN_le N hsprof
      (fun z : Phase => ENNReal.ofReal ‖rieszKernel α (position c - position z)‖)).trans
      (hCK s hsprof (position c))
  exact productLaw_left_le_gen (lawN := lawN) (s := s) (N := N) (Ne.symm hab) F hFmeas hFA

lemma allRTailDeltaMean_rpow43_lintegral_le_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
        ∫⁻ Z : Config N,
            ENNReal.ofReal
              ((allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ))
            ∂(productLaw (lawN N) s N) ≤ ENNReal.ofReal Cd := by
  classical
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_rpow43_pair_le_gen hbase hα hα2
  obtain ⟨Cfield, hCfield0, hfield_uniform⟩ :=
    RieszChaos.ProofsB.indd_field_bound_uniform_gen (Φ := flow.Φ) hα hbase hframe
  refine ⟨2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro s hs i j
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hfield : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Cfield := hfield_uniform s hsprof
  let μ := productLaw (lawN N) s N
  let I := predictionIndexSet i j
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  haveI hprob : IsProbabilityMeasure μ := by
    haveI : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) :=
      hbase.lawN_prob N _ (profileTimeInterval_subset hs)
    exact isProbabilityMeasure_productLaw (f := lawN N) (t := s) (N := N) inferInstance
  have hpair : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))
          ∂μ ≤ ENNReal.ofReal Kr := by
    intro a b hab
    exact hKr s (profileTimeInterval_subset hs) N a b hab
  have hk_bound : ∀ k : Fin N,
      ∫⁻ Z : Config N,
        ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) := by
    intro k
    exact predictionDelta_rpow43_lintegral_le_gen (T := T) (f := f) (flow := flow)
      (s := s) hbase hframe hs hN k hKr0 hCfield0 hfield hpair
  have hmeas_delta : ∀ k : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ))) := by
    intro k
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp (measurable_predictionDelta_norm_gen hbase.toGPath hs N k)).ennreal_ofReal
  have hcardI : (I.card : ℝ) ≤ (N : ℝ) := by
    have := Finset.card_le_univ I
    simpa using (Nat.cast_le.mpr this :
      (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ))
  have hpow : (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ)⁻¹ := by
    rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le (4 / 3 : ℝ),
      ← Real.rpow_add hNpos]
    norm_num
    exact Real.rpow_neg_one _
  have hmean_pow : ∀ Z : Config N,
      (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ) ≤
        (N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by
    intro Z
    have hSnn : 0 ≤ ∑ k ∈ I, ‖predictionDelta α f s N Z k‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    have h1 : (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ) =
        (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
          (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by
      unfold allRTailDeltaMean predictionRowMean
      rw [Real.mul_rpow (by positivity) hSnn]
    rw [h1]
    have h2 : (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) ≤
        (I.card : ℝ) ^ (1 / 3 : ℝ) *
          ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) :=
      rpow43_finset_sum_le I (fun k => ‖predictionDelta α f s N Z k‖)
        (fun k _ => norm_nonneg _)
    have h3 : (I.card : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcardI (by norm_num)
    have hsum_nn : 0 ≤ ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
    have h4 : (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) *
          ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) :=
      le_trans h2 (mul_le_mul_of_nonneg_right h3 hsum_nn)
    calc (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
          (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)
        ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((N : ℝ) ^ (1 / 3 : ℝ) *
              ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by ring
      _ = (N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by
          rw [hpow]
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ))) :=
    Finset.measurable_sum I fun k _ => hmeas_delta k
  have hcard_inv : (N : ℝ)⁻¹ * (I.card : ℝ) ≤ 1 := by
    have : (I.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hcardI
    simpa [div_eq_mul_inv, mul_comm] using this
  have hCd0 : 0 ≤ 2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)) := by positivity
  calc ∫⁻ Z : Config N,
        ENNReal.ofReal
          ((allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ)) ∂μ
      ≤ ∫⁻ Z : Config N, ENNReal.ofReal
          ((N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ := by
        refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
        exact hmean_pow Z
    _ = ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ Z : Config N,
          ∑ k ∈ I, ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ := by
        have hEq : (fun Z : Config N => ENNReal.ofReal
            ((N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ))) =
            fun Z => ENNReal.ofReal (N : ℝ)⁻¹ *
              ∑ k ∈ I, ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) := by
          funext Z
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg
              (fun k _ => Real.rpow_nonneg (norm_nonneg _) _)]
        rw [hEq]
        exact lintegral_const_mul _ hsum_meas
    _ = ENNReal.ofReal (N : ℝ)⁻¹ *
          ∑ k ∈ I, ∫⁻ Z : Config N,
            ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ := by
        rw [lintegral_finsetSum I (fun k _ => hmeas_delta k)]
    _ ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal
          ((I.card : ℝ) * (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc ∑ k ∈ I, ∫⁻ Z : Config N,
              ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ
            ≤ ∑ _k ∈ I, ENNReal.ofReal
                (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) :=
              Finset.sum_le_sum fun k _ => hk_bound k
          _ = ENNReal.ofReal ((I.card : ℝ) *
                (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((N : ℝ)⁻¹ * ((I.card : ℝ) *
          (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [hcard_inv, hCd0]

end RieszChaos.ProofsB.S10.M1
