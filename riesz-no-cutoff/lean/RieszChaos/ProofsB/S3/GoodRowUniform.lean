module

public import RieszChaos.ProofsB.S3.GoodRowMain

/-!
# Uniform one-row S3 good-event probability bound

`prediction_row_good_probability_of_inputs_uniform` is the one-row assembly
of `ProofsB/S3/GoodRowAssembly.lean` with the quantifier order

  `∀ D : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ...`

The proof shows that the eventual threshold in `N` is independent of the
scale time `s`: every eventual input (`PredictionInputsRow`, whose six
fields quantify over the time variable inside `∀ᶠ N : ℕ in atTop`, and the
arithmetic conditions `eventual_cond1`--`eventual_cond11`) is independent
of `s`, and the two probability bounds `row_H_bad_prob_le` and
`row_F_bad_prob_le` have right-hand sides independent of `s`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

theorem prediction_row_good_probability_of_inputs_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hrow : IsSignScaleRow row)
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hIn : PredictionInputsRow α T f χ flow row) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z}
        ≤ (N : ℝ) ^ (-D) := by
  intro D
  have hT : 0 < T := hbase.hT
  obtain ⟨CQin, hCQin0, hQev⟩ := hIn.q_norm
  obtain ⟨Cclose, hCclose0, hCloseEv⟩ := hIn.q_close
  obtain ⟨CMmean, hCMmean0, hMEv⟩ := hIn.M_mean predEta predEta_pos
  obtain ⟨C2, hC20, hQ2Ev⟩ := hIn.Q_time_sq predEta predEta_pos
  obtain ⟨Ccap, hCcap0, hCapForceEv⟩ := hIn.caps_force
  obtain ⟨CM, hCM0, hCapMEv⟩ := hIn.caps_M
  obtain ⟨CE, hCE0, hCEb⟩ := hbase.field_boundedLipschitz.bounded
  have hCEall : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ CE := by
    intro t ht x
    simpa [position] using hCEb t ht (x, (0 : Pos))
  filter_upwards [hQev, hCloseEv, hMEv, hQ2Ev, hCapForceEv, hCapMEv,
    eventual_cond1 CMmean hCMmean0, eventual_cond2 CM hCM0, eventual_cond3,
    eventual_cond4 hC20, eventual_cond5 Ccap hCcap0,
    eventual_cond6 Cclose hCclose0, eventual_cond7 Ccap hCcap0,
    eventual_cond8 CQin hCQin0, eventual_cond9 CE hCE0,
    eventual_cond10 Ccap hCcap0, eventual_cond11,
    eventually_exp_neg_rpow_le_rpow (D := D + 4) predDelta_pos,
    eventually_ge_atTop (52 : ℕ)] with N hQN hCloseN hMN hQ2N hCapN hCapMN
      e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 hexp hN52
  intro s hs
  have hN : 1 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hprob_prod : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI hfin_prod : IsFiniteMeasure (productLaw f s N) := by infer_instance
  let lvalOf : Fin 2 → ℝ := fun j => predictionRadii row N j
  let targetOf : Fin 2 → ℝ := fun j => predictionTarget row N j
  have hsadd : s + signH row N ∈ profileTimeInterval T :=
    s_add_mem_profileTimeInterval hs
      ⟨(signH_pos row hN).le, signH_le_one (row := row) hrow hN⟩
  have hS2_all : ∀ j : Fin 2,
      IsS2Radius row N (lvalOf j) := by
    intro j
    dsimp [lvalOf]
    exact (isS2Radius_iff_exists_fin2 row N
      (predictionRadii row N j)).mpr ⟨j, rfl⟩
  have hl_all : ∀ j : Fin 2, 0 < lvalOf j := by
    intro j
    exact predictionRadii_pos row hN j
  have hlh_all : ∀ j : Fin 2, lvalOf j ≤ signH row N := by
    intro j
    exact predictionRadii_le_signH row hrow hN j
  have hQb_all : ∀ (j : Fin 2) (Y W : Pos),
      ‖predictionQ α χ row N (lvalOf j) Y W‖ ≤
        CQin * (lvalOf j) ^ (-2 : ℝ) := by
    intro j
    exact predictionQ_norm_le_l2 hα hα2 hrow hN (hl_all j)
      (hlh_all j) hCQin0
      (fun Y W => hQN (lvalOf j) (hS2_all j) Y W)
  have hcap_all : ∀ (j : Fin 2) (z z' : Phase),
      ∫ u in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N (lvalOf j)
            (position (independentRel flow.Φ s u z z'))
            (velocity (independentRel flow.Φ s u z z'))‖ ≤
        Ccap * (lvalOf j) ^ (-1 + (row.d : ℝ)) := by
    intro j z z'
    have h := hCapN (lvalOf j) (hS2_all j) s hsprof hsadd z z'
    simpa [independentRel, position_sub_phase, velocity_sub_phase] using h
  have hclose_all : ∀ (j : Fin 2),
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase, ‖predictionQ α χ row N (lvalOf j)
            (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t) ≤
        Cclose * (lvalOf j) ^ (1 + (row.d : ℝ)) := by
    intro j t ht ξ
    exact hCloseN (lvalOf j) (hS2_all j) t ht ξ
  have hQ2_all : ∀ (j : Fin 2) (w' : Phase),
      ∫ w : Phase,
        (∫ u in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N (lvalOf j)
              (position (flow.Φ (s + u) 0 w) - position (flow.Φ (s + u) 0 w'))
              (velocity (flow.Φ (s + u) 0 w) - velocity (flow.Φ (s + u) 0 w'))‖)^2
        ∂(vlasovMeasure f 0) ≤
        C2 * (N : ℝ) ^ predEta * signH row N := by
    intro j w'
    exact hQ2N (lvalOf j) (hS2_all j) s hsprof hsadd w'
  have hM_all : ∀ (j : Fin 2),
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase, predictionM row N (lvalOf j)
            (position (ξ - z)) (velocity (ξ - z)) ∂(vlasovMeasure f t) ≤
          CMmean * (N : ℝ) ^ predEta := by
    intro j t ht ξ
    exact hMN (lvalOf j) (hS2_all j) t ht ξ
  have hcapM_all : ∀ (j : Fin 2) (z z' : Phase),
      ∫ u in (0 : ℝ)..(signH row N),
          predictionM row N (lvalOf j)
            (position (independentRel flow.Φ s u z z'))
            (velocity (independentRel flow.Φ s u z z'))
        ≤ CM * (lvalOf j) ^ (-2 + (row.d : ℝ)) := by
    intro j z z'
    have h := hCapMN (lvalOf j) (hS2_all j) s hsprof hsadd z z'
    simpa [independentRel, position_sub_phase, velocity_sub_phase] using h
  -- the two bad-event families
  let BH : Fin 2 × Fin N → Set (Config N) := fun p =>
    {Z : Config N | targetOf p.1 / 2 <
      predictionHSum row N (lvalOf p.1) flow.Φ s
        p.2 p.2 p.2 Z}
  let BF : Fin 2 × Fin N × Fin (N ^ 2 + 1) → Set (Config N) := fun p =>
    {Z : Config N | targetOf p.1 / 8 <
      (signH row N / lvalOf p.1) *
        ‖predictionForceProcess α T χ f row flow s N
          (lvalOf p.1) p.2.1 p.2.1 p.2.1
          (((p.2.2 : ℕ) : ℝ) * signH row N / ((N ^ 2 : ℕ) : ℝ)) Z‖}
  -- probability bound for the row-sum events
  have hBH_prob : ∀ p : Fin 2 × Fin N,
      (productLaw f s N).real (BH p) ≤ Real.exp (-(N : ℝ) ^ predDelta) := by
    rintro ⟨j, i⟩
    have hres := row_H_bad_prob_le hbase hframe hT row hrow hN hs
      j i hCMmean0 hCM0 (hM_all j) (hcapM_all j)
      (e1 row hrow j) (e2 row hrow j) (e3 row hrow j)
    simpa [BH, lvalOf, targetOf] using hres
  -- probability bound for the force events at mesh points
  have hBF_prob : ∀ p : Fin 2 × Fin N × Fin (N ^ 2 + 1),
      (productLaw f s N).real (BF p) ≤ 6 * Real.exp (-(N : ℝ) ^ predDelta) := by
    rintro ⟨j, i, m⟩
    have hMposNat : 0 < N ^ 2 := by
      have hN0 : 0 < N := by omega
      positivity
    let u : ℝ := ((m : ℕ) : ℝ) * signH row N / ((N ^ 2 : ℕ) : ℝ)
    have hu : u ∈ Set.Icc (0 : ℝ) (signH row N) :=
      mesh_point_mem (signH_pos row hN) hMposNat m
    have hdev := row_F_dev_bound row N j hN hC20 hCcap0
      (e4 row hrow j) (e5 row hrow j) (e11 row hrow j)
    have hres := row_F_bad_prob_le hα hbase hframe hT hχ row hrow hN hs
      j i hu hCQin0 hCcap0 hCclose0 hC20 (hQb_all j) (hcap_all j)
      (hQ2_all j) (hclose_all j) (e6 row hrow j) (e7 row hrow j) hdev
    simpa [BF, lvalOf, targetOf, u] using hres
  -- deterministic containment of the complement
  have hBad_subset : {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ⊆
      (⋃ p, BH p) ∪ (⋃ p, BF p) := by
    intro Z hZ
    by_contra hnot
    apply hZ
    intro j i j₁ j₂
    dsimp only [PredictionRowGoodAt]
    intro u hu
    have hHfull : predictionHSum row N (lvalOf j) flow.Φ s i i i Z ≤
        targetOf j / 2 := by
      by_contra hle
      apply hnot
      left
      exact Set.mem_iUnion.mpr ⟨(j, i), by
        simpa [BH, lvalOf, targetOf] using not_le.mp hle⟩
    have hFmesh : ∀ m : Fin (N ^ 2 + 1),
        (signH row N / lvalOf j) *
          ‖predictionForceProcess α T χ f row flow s N (lvalOf j)
            i i i (((m : ℕ) : ℝ) * signH row N / ((N ^ 2 : ℕ) : ℝ)) Z‖ ≤
          targetOf j / 8 := by
      intro m
      by_contra hle
      apply hnot
      right
      exact Set.mem_iUnion.mpr ⟨(j, i, m), by
        simpa [BF, lvalOf, targetOf] using not_le.mp hle⟩
    exact predictionRowGoodAt_of_bounds hα hbase hχ row hrow hN hs
      j i j₁ j₂ Z (hl_all j) (hlh_all j) hCQin0 hCcap0 hCE0 (hQb_all j)
      (hcap_all j) hCEall (e8 row hrow j)
      (e9 row hrow j) (e10 row hrow j)
      hHfull hFmesh hu
  -- union bound
  have hfin_union : (productLaw f s N)
      ((⋃ p, BH p) ∪ (⋃ p, BF p)) ≠ ⊤ := measure_ne_top _ _
  have hstep1 : (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤
      (productLaw f s N).real (⋃ p, BH p) +
        (productLaw f s N).real (⋃ p, BF p) := by
    have h1 := measureReal_mono hBad_subset hfin_union
    have h2 := measureReal_union_le (μ := productLaw f s N)
      (⋃ p, BH p) (⋃ p, BF p)
    exact le_trans h1 h2
  have hunionH : (productLaw f s N).real (⋃ p, BH p) ≤
      ∑ p : Fin 2 × Fin N, (productLaw f s N).real (BH p) :=
    measureReal_iUnion_fintype_le (μ := productLaw f s N) BH
  have hunionF : (productLaw f s N).real (⋃ p, BF p) ≤
      ∑ p : Fin 2 × Fin N × Fin (N ^ 2 + 1),
        (productLaw f s N).real (BF p) :=
    measureReal_iUnion_fintype_le (μ := productLaw f s N) BF
  have hsumH : (∑ p : Fin 2 × Fin N,
      (productLaw f s N).real (BH p)) ≤
      (2 * (N : ℝ)) * Real.exp (-(N : ℝ) ^ predDelta) := by
    have h1 : (∑ p : Fin 2 × Fin N,
        (productLaw f s N).real (BH p)) ≤
        ∑ _p : Fin 2 × Fin N, Real.exp (-(N : ℝ) ^ predDelta) :=
      Finset.sum_le_sum fun p _ => hBH_prob p
    have hcard : Fintype.card (Fin 2 × Fin N) = 2 * N := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have hsum_const : (∑ _p : Fin 2 × Fin N,
        Real.exp (-(N : ℝ) ^ predDelta)) =
        (2 * (N : ℝ)) * Real.exp (-(N : ℝ) ^ predDelta) := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp [nsmul_eq_mul]
    exact le_trans h1 (le_of_eq hsum_const)
  have hsumF : (∑ p : Fin 2 × Fin N × Fin (N ^ 2 + 1),
      (productLaw f s N).real (BF p)) ≤
      (2 * (N : ℝ) * ((N : ℝ) ^ 2 + 1)) *
        (6 * Real.exp (-(N : ℝ) ^ predDelta)) := by
    have h1 : (∑ p : Fin 2 × Fin N × Fin (N ^ 2 + 1),
        (productLaw f s N).real (BF p)) ≤
        ∑ _p : Fin 2 × Fin N × Fin (N ^ 2 + 1),
          6 * Real.exp (-(N : ℝ) ^ predDelta) :=
      Finset.sum_le_sum fun p _ => hBF_prob p
    have hcard : Fintype.card (Fin 2 × Fin N × Fin (N ^ 2 + 1)) =
        2 * N * (N ^ 2 + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
      ring
    have hsum_const : (∑ _p : Fin 2 × Fin N × Fin (N ^ 2 + 1),
        6 * Real.exp (-(N : ℝ) ^ predDelta)) =
        (2 * (N : ℝ) * ((N : ℝ) ^ 2 + 1)) *
          (6 * Real.exp (-(N : ℝ) ^ predDelta)) := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp [nsmul_eq_mul]
    exact le_trans h1 (le_of_eq hsum_const)
  have htotal : (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤
      (52 * (N : ℝ) ^ 3) * Real.exp (-(N : ℝ) ^ predDelta) := by
    have hstep2 := le_trans hstep1 (add_le_add hunionH hunionF)
    have hstep3 := le_trans hstep2 (add_le_add hsumH hsumF)
    have hexp_nonneg : 0 ≤ Real.exp (-(N : ℝ) ^ predDelta) := (Real.exp_pos _).le
    have hcoef : 2 * (N : ℝ) + 2 * (N : ℝ) * ((N : ℝ) ^ 2 + 1) * 6 ≤
        52 * (N : ℝ) ^ 3 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ (N : ℝ))
        nlinarith
      nlinarith
    calc (productLaw f s N).real
          {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z}
        ≤ (2 * (N : ℝ) + 2 * (N : ℝ) * ((N : ℝ) ^ 2 + 1) * 6) *
            Real.exp (-(N : ℝ) ^ predDelta) := by
          have hcomb : (2 * (N : ℝ)) * Real.exp (-(N : ℝ) ^ predDelta) +
              (2 * (N : ℝ) * ((N : ℝ) ^ 2 + 1)) *
                (6 * Real.exp (-(N : ℝ) ^ predDelta)) =
              (2 * (N : ℝ) + 2 * (N : ℝ) * ((N : ℝ) ^ 2 + 1) * 6) *
                Real.exp (-(N : ℝ) ^ predDelta) := by ring
          rw [← hcomb]
          exact hstep3
      _ ≤ (52 * (N : ℝ) ^ 3) * Real.exp (-(N : ℝ) ^ predDelta) := by
          exact mul_le_mul_of_nonneg_right hcoef hexp_nonneg
  -- final polynomial absorption
  have hexp_le : Real.exp (-(N : ℝ) ^ predDelta) ≤ (N : ℝ) ^ (-(D + 4)) :=
    hexp
  have hN3r : (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
  have hpow_comb : (N : ℝ) ^ 3 * (N : ℝ) ^ (-(D + 4)) = (N : ℝ) ^ (-(D + 1)) := by
    rw [hN3r, ← Real.rpow_add hNpos]
    congr 1
    ring
  have h52le : (52 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN52
  have hpow_le : (52 : ℝ) * (N : ℝ) ^ (-(D + 1)) ≤
      (N : ℝ) * (N : ℝ) ^ (-(D + 1)) :=
    mul_le_mul_of_nonneg_right h52le (Real.rpow_nonneg hNpos.le _)
  have hfinal_comb : (N : ℝ) * (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (-D) := by
    calc (N : ℝ) * (N : ℝ) ^ (-(D + 1))
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(D + 1)) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + (-(D + 1))) :=
          (Real.rpow_add hNpos (1 : ℝ) (-(D + 1))).symm
      _ = (N : ℝ) ^ (-D) := by
          congr 1
          ring
  have hdecay : (52 * (N : ℝ) ^ 3) * Real.exp (-(N : ℝ) ^ predDelta) ≤
      (N : ℝ) ^ (-D) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 52 * (N : ℝ) ^ 3)
    calc (52 * (N : ℝ) ^ 3) * Real.exp (-(N : ℝ) ^ predDelta)
        ≤ (52 * (N : ℝ) ^ 3) * (N : ℝ) ^ (-(D + 4)) := h1
      _ = 52 * ((N : ℝ) ^ 3 * (N : ℝ) ^ (-(D + 4))) := by ring
      _ = 52 * (N : ℝ) ^ (-(D + 1)) := by rw [hpow_comb]
      _ ≤ (N : ℝ) * (N : ℝ) ^ (-(D + 1)) := hpow_le
      _ = (N : ℝ) ^ (-D) := hfinal_comb
  exact le_trans htotal hdecay

/-- **Uniform one-row S3 good-event bound**: for one fixed sign row with
`(row.d : ℝ) ≤ 2 - α`, the eventual-in-`N` threshold is independent of the
time parameter `s ∈ [0,T]`.  The one-row S1/S2 input structure
`PredictionInputsRow` is itself uniform in time (all six fields quantify the
time variable inside `∀ᶠ N : ℕ in atTop`), and the assembly's two
concentration bounds have `s`-independent right-hand sides. -/
theorem prediction_good_probability_row_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z}
        ≤ (N : ℝ) ^ (-D) := by
  have hα2 : α ≤ 2 := row_alpha_le_two_of_d_le hrow hd
  exact prediction_row_good_probability_of_inputs_uniform hα hα2 hrow hbase hframe hχ
    (predictionInputsRow_of_S1_S2 hα hrow hd hbase hframe hχ)

end RieszChaos
