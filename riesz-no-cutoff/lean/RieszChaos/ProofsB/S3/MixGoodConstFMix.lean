module

public import RieszChaos.ProofsB.S3.MixGoodRowF

/-!
# Arbitrary-multiplier bad-event probability bounds

The accepted threshold-`1` Bernstein estimates are restated with an arbitrary
fixed positive multiplier `lam` on `predictionTarget`, without changing the
exponential rate `exp(-N^predDelta)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mix_row_F_bad_prob_le_scale {lam : ℝ} (hlam : 0 < lam) {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T g}
    {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g flow.Φ F G)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (j : Fin 2) (i : Fin N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {CQ Ccap Cclose C2 : ℝ} (hCQ : 0 ≤ CQ) (hCcap : 0 ≤ Ccap)
    (hCclose : 0 ≤ Cclose) (hC2 : 0 ≤ C2)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N (predictionRadii row N j) Y W‖ ≤
        CQ * (predictionRadii row N j) ^ (-2 : ℝ))
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N (predictionRadii row N j)
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖ ≤
        Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))
    (hQ2 : ∀ w' : Phase, ∫ w : Phase,
        (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N (predictionRadii row N j)
              (position (flow.Φ (s + r) 0 w) - position (flow.Φ (s + r) 0 w'))
              (velocity (flow.Φ (s + r) 0 w) - velocity (flow.Φ (s + r) 0 w'))‖)^2
        ∂(vlasovMeasure (F N) 0) ≤ C2 * (N : ℝ) ^ predEta * signH row N)
    (hclose_g : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase, ‖predictionQ α χ row N (predictionRadii row N j)
            (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure g t) ≤
        Cclose * (predictionRadii row N j) ^ (1 + (row.d : ℝ)))
    (hbias1 : (signH row N / predictionRadii row N j) *
        (Cclose * (signH row N * (predictionRadii row N j) ^ (1 + (row.d : ℝ)))) ≤
        (lam * predictionTarget row N j) / 96)
    (hbias2 : (signH row N / predictionRadii row N j) *
        (3 * (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ)) ≤
        (lam * predictionTarget row N j) / 96)
    (hbias3 : (signH row N / predictionRadii row N j) *
        (2 * mixEta N * (CQ * (predictionRadii row N j) ^ (-2 : ℝ))) ≤
        (lam * predictionTarget row N j) / 96)
    (hdev : (signH row N / predictionRadii row N j) *
        (Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) *
            (4 * (((1 / (N : ℝ)) ^ 2) *
              (C2 * (N : ℝ) ^ predEta * signH row N))) *
            ((N : ℝ) ^ predDelta))) +
          2 / 3 * (2 * ((1 / (N : ℝ)) *
              (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) +
            (1 / (N : ℝ))) * ((N : ℝ) ^ predDelta))) ≤
        3 * (lam * predictionTarget row N j) / 32) :
    (productLaw (F N) s N).real
      {Z : Config N | (lam * predictionTarget row N j) / 8 <
        (signH row N / predictionRadii row N j) *
          ‖predictionForceProcess α T χ g row flow s N
            (predictionRadii row N j) i i i u Z‖}
      ≤ 6 * Real.exp (-(N : ℝ) ^ predDelta) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) :=
    hS.probF N hN s hsprof
  haveI hfin : IsFiniteMeasure (vlasovMeasure (F N) s) := by infer_instance
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hHpos : 0 < signH row N := signH_pos row hN
  let lval : ℝ := predictionRadii row N j
  have hl : 0 < lval := predictionRadii_pos row hN j
  have hlh : lval ≤ signH row N := predictionRadii_le_signH row hrow hN j
  let μ : Measure Phase := vlasovMeasure (F N) s
  let v : ℝ := 4 * (((1 / (N : ℝ)) ^ 2) *
    (C2 * (N : ℝ) ^ predEta * signH row N))
  have hv : 0 ≤ v := by
    dsimp [v]
    have h1 : 0 ≤ (N : ℝ) ^ predEta := Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
    positivity
  let bcoord : ℝ := 2 * ((1 / (N : ℝ)) *
    (Ccap * lval ^ (-1 + (row.d : ℝ))))
  let b : ℝ := bcoord + 1 / (N : ℝ)
  have hb : 0 < b := by
    have hbc : 0 ≤ bcoord := by
      dsimp [bcoord]
      have hp : 0 ≤ lval ^ (-1 + (row.d : ℝ)) := Real.rpow_nonneg hl.le _
      positivity
    have hinv : 0 < 1 / (N : ℝ) := by positivity
    dsimp [b]
    linarith
  let t : ℝ := (N : ℝ) ^ predDelta
  have ht : 0 ≤ t := Real.rpow_nonneg hNpos.le _
  let X : Phase → Phase → Pos := fun z z' =>
    predictionCenteredForcePair α χ row N lval flow.Φ s u μ z z'
  have hXm : Measurable (Function.uncurry X) := by
    show Measurable (fun p : Phase × Phase =>
      predictionCenteredForcePair α χ row N lval flow.Φ s u μ p.1 p.2)
    exact measurable_predictionCenteredForcePair α hχ row N lval flow s u μ
  have hbias_ub : ∀ z z' : Phase,
      ‖predictionCenteredForcePair α χ row N lval flow.Φ s u μ z z'‖ ≤ bcoord := by
    intro z z'
    exact predictionCenteredForcePair_norm_le hχ row hN hl flow hS.flat.hT hs hu hrow μ
      hCcap hcap z z'
  -- centring of the pair force
  have hcent : ∀ z (k : Fin 3), ∫ z', (X z z') k ∂μ = 0 := by
    intro z k
    let A : Phase → Pos := fun z' => predictionForcePair α χ row N lval flow.Φ s u z z'
    have hAmeas : Measurable A := by
      have hq := measurable_predictionForcePair α hχ row N lval flow s u
      simpa [A, Function.comp_def] using hq.comp
        (measurable_const.prodMk (measurable_id : Measurable fun z' : Phase => z'))
    have hAbound : ∀ z', ‖A z'‖ ≤ (1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))) := by
      intro z'
      exact predictionForcePair_norm_le hχ row hN lval flow hS.flat.hT hs hu hrow z z' (hcap z z')
    have hAint : Integrable A μ := by
      refine Integrable.of_bound hAmeas.aestronglyMeasurable
        ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ)))) ?_
      filter_upwards with z'
      exact hAbound z'
    let m : Pos := predictionForcePairMean α χ row N lval flow.Φ s u μ z
    have hmint : Integrable (fun _ : Phase => m) μ := integrable_const m
    have hXint : Integrable (fun z' : Phase => X z z') μ := by
      have hsubint := hAint.sub hmint
      refine hsubint.congr (Filter.Eventually.of_forall fun z' => ?_)
      simp [X, predictionCenteredForcePair, A, m]
    have hzero : ∫ z', X z z' ∂μ = 0 := by
      have hsub := integral_sub hAint hmint
      have hfun : (fun z' : Phase => X z z') =
          fun z' => A z' - predictionForcePairMean α χ row N lval flow.Φ s u μ z := by
        funext z'
        simp [X, predictionCenteredForcePair, A]
      rw [hfun, hsub]
      simp [A, m, predictionForcePairMean]
    have hk := (EuclideanSpace.proj k : Pos →L[ℝ] ℝ).integral_comp_comm hXint
    have hzk : EuclideanSpace.proj k (∫ z', X z z' ∂μ) = 0 := by
      rw [hzero]
      simp
    have hcoord : ∫ z', EuclideanSpace.proj k (X z z') ∂μ = 0 := by
      rw [hk, hzk]
    simpa using hcoord
  -- coordinate bound
  have hbound : ∀ z z' (k : Fin 3), |(X z z') k| ≤ b := by
    intro z z' k
    have hnorm := hbias_ub z z'
    have hcoord : |(X z z') k| ≤ ‖X z z'‖ := by
      have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 3 => ℝ) (X z z') k
      simpa [Real.norm_eq_abs] using h
    have hb_le : bcoord ≤ b := by
      dsimp [b]
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith
    linarith
  -- conditional second moment
  have hvar : ∀ z, ∫ z', ‖X z z'‖ ^ 2 ∂μ ≤ v := by
    intro z
    let C0 : ℝ := CQ + Ccap
    have hC0 : 0 ≤ C0 := by dsimp [C0]; linarith
    have hQb0 : ∀ Y W : Pos,
        ‖predictionQ α χ row N lval Y W‖ ≤ C0 * lval ^ (-2 : ℝ) := by
      intro Y W
      have hp : 0 ≤ lval ^ (-2 : ℝ) := Real.rpow_nonneg hl.le _
      calc ‖predictionQ α χ row N lval Y W‖
          ≤ CQ * lval ^ (-2 : ℝ) := by simpa [lval] using hQb Y W
        _ ≤ C0 * lval ^ (-2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hp
            dsimp [C0]
            linarith
    have hcap0 : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖ ≤
        C0 * lval ^ (-1 + (row.d : ℝ)) := by
      intro z z'
      have hp : 0 ≤ lval ^ (-1 + (row.d : ℝ)) := Real.rpow_nonneg hl.le _
      calc ∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (independentRel flow.Φ s r z z'))
              (velocity (independentRel flow.Φ s r z z'))‖
          ≤ Ccap * lval ^ (-1 + (row.d : ℝ)) := by
            simpa [lval] using hcap z z'
        _ ≤ C0 * lval ^ (-1 + (row.d : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ hp
            dsimp [C0]
            linarith
    have hv := mix_predictionCenteredForcePair_integral_norm_sq_le hS hχ
      row hrow hN hl hs hu (C_Q := C0) (C2 := C2) (η := predEta) hC0 hC2
      predEta_pos.le hQb0 hcap0 (by simpa [lval] using hQ2) z
    simpa [X, v, μ, lval] using hv
  -- apply the vector Bernstein inequality
  have hbern := row_bernstein_vector_pi (μ := μ) i X b v hb hv hXm hcent hbound hvar t ht
  -- deterministic implication from the bad set to the Bernstein event
  have hsub : {Z : Config N | (lam * predictionTarget row N j) / 8 <
        (signH row N / predictionRadii row N j) *
          ‖predictionForceProcess α T χ g row flow s N
            (predictionRadii row N j) i i i u Z‖} ⊆
      {Z : Config N | Real.sqrt 3 *
          (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) + 2 / 3 * b * t) ≤
        ‖∑ j ∈ Finset.univ.erase i, X (Z i) (Z j)‖} := by
    intro Z hZ
    -- decomposition of the full force process
    have hdecomp := mix_predictionForceProcess_eq hS.hα hS.flat hχ row flow hS.flat.hT hs hu hrow hN
      (predictionRadii row N j) i i i Z
    have homit : predictionOmitIndex (N := N) i i i = Finset.univ.erase i :=
      predictionOmitIndex_self N i
    rw [homit] at hdecomp
    let mean : Pos := predictionForcePairMean α χ row N lval flow.Φ s u μ (Z i)
    have hsumX : ∑ k ∈ Finset.univ.erase i, X (Z i) (Z k) =
        (∑ k ∈ Finset.univ.erase i,
          predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z k)) -
        (((N - 1 : ℕ) : ℝ) • mean) := by
      have hsubst : ∀ k ∈ Finset.univ.erase i, X (Z i) (Z k) =
          predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z k) - mean := by
        intro k hk
        simp [X, predictionCenteredForcePair, mean]
      rw [Finset.sum_congr rfl hsubst, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul (R := ℝ) (N - 1) mean]
    let bias : Pos := (((N - 1 : ℕ) : ℝ) • mean) -
      predictionFieldIntegral α T g flow.Φ s u (Z i)
    have hbias_eq : predictionForceProcess α T χ g row flow s N
        (predictionRadii row N j) i i i u Z =
        (∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)) + bias := by
      rw [hdecomp]
      have hpair_eq : (∑ k ∈ Finset.univ.erase i,
            predictionForcePair α χ row N (predictionRadii row N j) flow.Φ s u
              (Z i) (Z k)) =
          (∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)) +
            (((N - 1 : ℕ) : ℝ) • mean) := by
        have hsumX' : (∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)) =
            (∑ k ∈ Finset.univ.erase i,
              predictionForcePair α χ row N (predictionRadii row N j) flow.Φ s u
                (Z i) (Z k)) -
            (((N - 1 : ℕ) : ℝ) • mean) := by
          simpa [lval] using hsumX
        rw [hsumX']
        abel
      rw [hpair_eq]
      dsimp [bias]
      abel
    have hbias_bound := mix_predictionForceBias_F_norm_le hS hχ row hrow
      hN hl hs hu hCQ hCclose hCcap (by simpa [lval] using hQb)
      (by simpa [lval] using hclose_g) (by simpa [lval] using hcap) i i i (Z i)
    have hcard : (((predictionOmitIndex (N := N) i i i).card : ℕ) : ℝ) =
        ((N - 1 : ℕ) : ℝ) := by
      rw [predictionOmitIndex_self, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hbias_bound
    have hbias_norm : ‖bias‖ ≤ Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) +
        2 * mixEta N * (CQ * lval ^ (-2 : ℝ)) := by
      simpa [bias, mean, lval] using hbias_bound
    have hhlpos : 0 < signH row N / predictionRadii row N j :=
      div_pos hHpos hl
    have hbias_scaled : (signH row N / predictionRadii row N j) * ‖bias‖ ≤
        (lam * predictionTarget row N j) / 32 := by
      have hbias_norm' := mul_le_mul_of_nonneg_left hbias_norm hhlpos.le
      have hb1 : (signH row N / predictionRadii row N j) *
          (Cclose * (signH row N * lval ^ (1 + (row.d : ℝ)))) ≤
          (lam * predictionTarget row N j) / 96 := by simpa [lval] using hbias1
      have hb2 : (signH row N / predictionRadii row N j) *
          (3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ)) ≤
          (lam * predictionTarget row N j) / 96 := by simpa [lval] using hbias2
      have hb3 : (signH row N / predictionRadii row N j) *
          (2 * mixEta N * (CQ * lval ^ (-2 : ℝ))) ≤
          (lam * predictionTarget row N j) / 96 := by simpa [lval] using hbias3
      calc (signH row N / predictionRadii row N j) * ‖bias‖
          ≤ (signH row N / predictionRadii row N j) *
              (Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
                3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) +
                2 * mixEta N * (CQ * lval ^ (-2 : ℝ))) := hbias_norm'
        _ = (signH row N / predictionRadii row N j) *
              (Cclose * (signH row N * lval ^ (1 + (row.d : ℝ)))) +
            (signH row N / predictionRadii row N j) *
              (3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ)) +
            (signH row N / predictionRadii row N j) *
              (2 * mixEta N * (CQ * lval ^ (-2 : ℝ))) := by ring
        _ ≤ (lam * predictionTarget row N j) / 96 + (lam * predictionTarget row N j) / 96 +
              (lam * predictionTarget row N j) / 96 := by linarith
        _ = (lam * predictionTarget row N j) / 32 := by ring
    have hF_bound : ‖predictionForceProcess α T χ g row flow s N
        (predictionRadii row N j) i i i u Z‖ ≤
        ‖∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)‖ + ‖bias‖ := by
      rw [hbias_eq]
      exact norm_add_le _ _
    have hFgt : (lam * predictionTarget row N j) / 8 <
        (signH row N / predictionRadii row N j) *
          ‖predictionForceProcess α T χ g row flow s N
            (predictionRadii row N j) i i i u Z‖ := hZ
    have hmul_le : (signH row N / predictionRadii row N j) *
          ‖predictionForceProcess α T χ g row flow s N
            (predictionRadii row N j) i i i u Z‖ ≤
        (signH row N / predictionRadii row N j) *
          ‖∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)‖ +
        (lam * predictionTarget row N j) / 32 := by
      have h1 := mul_le_mul_of_nonneg_left hF_bound hhlpos.le
      have h2 : (signH row N / predictionRadii row N j) * (‖∑ k ∈ Finset.univ.erase i,
            X (Z i) (Z k)‖ + ‖bias‖) =
          (signH row N / predictionRadii row N j) *
            ‖∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)‖ +
          (signH row N / predictionRadii row N j) * ‖bias‖ := by ring
      rw [h2] at h1
      linarith
    have hcenter_gt : 3 * (lam * predictionTarget row N j) / 32 <
        (signH row N / predictionRadii row N j) *
          ‖∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)‖ := by linarith
    have hdev' : (signH row N / predictionRadii row N j) *
        (Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) +
          2 / 3 * b * t)) ≤ 3 * (lam * predictionTarget row N j) / 32 := by
      dsimp only [v, b, bcoord, t, lval]
      convert hdev using 2 <;> ring
    have hmul_lt : (signH row N / predictionRadii row N j) *
        (Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) +
          2 / 3 * b * t)) <
        (signH row N / predictionRadii row N j) *
          ‖∑ k ∈ Finset.univ.erase i, X (Z i) (Z k)‖ :=
      lt_of_le_of_lt hdev' hcenter_gt
    have hlt := lt_of_mul_lt_mul_left hmul_lt hhlpos.le
    exact le_of_lt hlt
  -- measure comparison
  haveI hprodPi : IsProbabilityMeasure
      (Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s)) := inferInstance
  rw [productLaw_eq_pi]
  have hfin_bern : (Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s))
      {Z : Config N | Real.sqrt 3 *
          (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) + 2 / 3 * b * t) ≤
        ‖∑ j ∈ Finset.univ.erase i, X (Z i) (Z j)‖} ≠ ⊤ :=
    measure_ne_top _ _
  have hpi := measureReal_mono hsub hfin_bern
  refine le_trans hpi ?_
  simpa [t, μ] using hbern

end RieszChaos.ProofsB
