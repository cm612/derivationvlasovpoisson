module

public import RieszChaos.ProofsB.S3.GoodAssemblyAux

/-!
# S3: the good-event probability bound `eq:good`

The conditional theorem `prediction_good_probability_of_inputs` proves the high-probability
lower bound of `eq:good`: for every `D`, outside a set of probability at
most `N^{-D}` the event `PredictionGood 1` holds for both scale rows, both
prediction radii, all centres and after omitting up to two other labels.
The inputs S1 and S2 enter through the explicit structure
`PredictionInputs`; the proof combines the row Bernstein inequalities of
`GoodRowBounds`, the bias bound of `GoodBias` and the polynomial mesh of
size `N^2`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

/-- `eq:good`: with probability `1 - O_D(N^{-D})` for every `D`, the
predicted-path good event `PredictionGood 1` holds for both scale rows,
both prediction radii, all centres and after omitting up to two other
labels.  The only inputs are the explicit S1/S2 statements collected in
`PredictionInputs`. -/
theorem prediction_good_probability_of_inputs {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hIn : PredictionInputs α T f χ flow) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z}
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
  have hN : 1 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hprob_prod : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI hfin_prod : IsFiniteMeasure (productLaw f s N) := by infer_instance
  let rowOf : Fin 2 → ScalesRow := fun r => signRowOf r
  let lvalOf : Fin 2 → Fin 2 → ℝ := fun r j => predictionRadii (rowOf r) N j
  let targetOf : Fin 2 → Fin 2 → ℝ := fun r j => predictionTarget (rowOf r) N j
  have hsadd : ∀ row, IsSignScaleRow row →
      s + signH row N ∈ profileTimeInterval T := by
    intro row hrow
    exact s_add_mem_profileTimeInterval hs
      ⟨(signH_pos row hN).le, signH_le_one (row := row) hrow hN⟩
  have hrow_all : ∀ r : Fin 2, IsSignScaleRow (rowOf r) := by
    intro r
    dsimp [rowOf]
    exact isSignScaleRow_iff_exists.mpr ⟨r, rfl⟩
  have hS2_all : ∀ (r : Fin 2) (j : Fin 2),
      IsS2Radius (rowOf r) N (lvalOf r j) := by
    intro r j
    dsimp [lvalOf]
    exact (isS2Radius_iff_exists_fin2 (rowOf r) N
      (predictionRadii (rowOf r) N j)).mpr ⟨j, rfl⟩
  have hl_all : ∀ (r : Fin 2) (j : Fin 2), 0 < lvalOf r j := by
    intro r j
    exact predictionRadii_pos (rowOf r) hN j
  have hlh_all : ∀ (r : Fin 2) (j : Fin 2),
      lvalOf r j ≤ signH (rowOf r) N := by
    intro r j
    exact predictionRadii_le_signH (rowOf r) (hrow_all r) hN j
  have hQb_all : ∀ (r : Fin 2) (j : Fin 2) (Y W : Pos),
      ‖predictionQ α χ (rowOf r) N (lvalOf r j) Y W‖ ≤
        CQin * (lvalOf r j) ^ (-2 : ℝ) := by
    intro r j
    exact predictionQ_norm_le_l2 hα hα2 (hrow_all r) hN (hl_all r j)
      (hlh_all r j) hCQin0
      (fun Y W => hQN (rowOf r) (hrow_all r) (lvalOf r j) (hS2_all r j) Y W)
  have hcap_all : ∀ (r : Fin 2) (j : Fin 2) (z z' : Phase),
      ∫ u in (0 : ℝ)..(signH (rowOf r) N),
          ‖predictionQ α χ (rowOf r) N (lvalOf r j)
            (position (independentRel flow.Φ s u z z'))
            (velocity (independentRel flow.Φ s u z z'))‖ ≤
        Ccap * (lvalOf r j) ^ (-1 + ((rowOf r).d : ℝ)) := by
    intro r j z z'
    have h := hCapN (rowOf r) (hrow_all r) (lvalOf r j) (hS2_all r j)
      s hsprof (hsadd (rowOf r) (hrow_all r)) z z'
    simpa [independentRel, position_sub_phase, velocity_sub_phase] using h
  have hclose_all : ∀ (r : Fin 2) (j : Fin 2),
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase, ‖predictionQ α χ (rowOf r) N (lvalOf r j)
            (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t) ≤
        Cclose * (lvalOf r j) ^ (1 + ((rowOf r).d : ℝ)) := by
    intro r j t ht ξ
    exact hCloseN (rowOf r) (hrow_all r) (lvalOf r j) (hS2_all r j) t ht ξ
  have hQ2_all : ∀ (r : Fin 2) (j : Fin 2) (w' : Phase),
      ∫ w : Phase,
        (∫ u in (0 : ℝ)..(signH (rowOf r) N),
            ‖predictionQ α χ (rowOf r) N (lvalOf r j)
              (position (flow.Φ (s + u) 0 w) - position (flow.Φ (s + u) 0 w'))
              (velocity (flow.Φ (s + u) 0 w) - velocity (flow.Φ (s + u) 0 w'))‖)^2
        ∂(vlasovMeasure f 0) ≤
        C2 * (N : ℝ) ^ predEta * signH (rowOf r) N := by
    intro r j w'
    exact hQ2N (rowOf r) (hrow_all r) (lvalOf r j) (hS2_all r j)
      s hsprof (hsadd (rowOf r) (hrow_all r)) w'
  have hM_all : ∀ (r : Fin 2) (j : Fin 2),
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase, predictionM (rowOf r) N (lvalOf r j)
            (position (ξ - z)) (velocity (ξ - z)) ∂(vlasovMeasure f t) ≤
          CMmean * (N : ℝ) ^ predEta := by
    intro r j t ht ξ
    exact hMN (rowOf r) (hrow_all r) (lvalOf r j) (hS2_all r j) t ht ξ
  have hcapM_all : ∀ (r : Fin 2) (j : Fin 2) (z z' : Phase),
      ∫ u in (0 : ℝ)..(signH (rowOf r) N),
          predictionM (rowOf r) N (lvalOf r j)
            (position (independentRel flow.Φ s u z z'))
            (velocity (independentRel flow.Φ s u z z'))
        ≤ CM * (lvalOf r j) ^ (-2 + ((rowOf r).d : ℝ)) := by
    intro r j z z'
    have h := hCapMN (rowOf r) (hrow_all r) (lvalOf r j) (hS2_all r j)
      s hsprof (hsadd (rowOf r) (hrow_all r)) z z'
    simpa [independentRel, position_sub_phase, velocity_sub_phase] using h
  -- the two bad-event families
  let BH : Fin 2 × Fin 2 × Fin N → Set (Config N) := fun p =>
    {Z : Config N | targetOf p.1 p.2.1 / 2 <
      predictionHSum (rowOf p.1) N (lvalOf p.1 p.2.1) flow.Φ s
        p.2.2 p.2.2 p.2.2 Z}
  let BF : Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1) → Set (Config N) := fun p =>
    {Z : Config N | targetOf p.1 p.2.1 / 8 <
      (signH (rowOf p.1) N / lvalOf p.1 p.2.1) *
        ‖predictionForceProcess α T χ f (rowOf p.1) flow s N
          (lvalOf p.1 p.2.1) p.2.2.1 p.2.2.1 p.2.2.1
          (((p.2.2.2 : ℕ) : ℝ) * signH (rowOf p.1) N / ((N ^ 2 : ℕ) : ℝ)) Z‖}
  -- probability bound for the row-sum events
  have hBH_prob : ∀ p : Fin 2 × Fin 2 × Fin N,
      (productLaw f s N).real (BH p) ≤ Real.exp (-(N : ℝ) ^ predDelta) := by
    rintro ⟨r, j, i⟩
    have hres := row_H_bad_prob_le hbase hframe hT (rowOf r) (hrow_all r) hN hs
      j i hCMmean0 hCM0 (hM_all r j) (hcapM_all r j)
      (e1 (rowOf r) (hrow_all r) j) (e2 (rowOf r) (hrow_all r) j)
      (e3 (rowOf r) (hrow_all r) j)
    simpa [BH, rowOf, lvalOf, targetOf] using hres
  have hBH_prob' : ∀ p : Fin 2 × Fin 2 × Fin N,
      (productLaw f s N).real (BH p) ≤ Real.exp (-(N : ℝ) ^ predDelta) := hBH_prob
  -- probability bound for the force events at mesh points
  have hBF_prob : ∀ p : Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1),
      (productLaw f s N).real (BF p) ≤ 6 * Real.exp (-(N : ℝ) ^ predDelta) := by
    rintro ⟨r, j, i, m⟩
    have hMposNat : 0 < N ^ 2 := by
      have hN0 : 0 < N := by omega
      positivity
    let u : ℝ := ((m : ℕ) : ℝ) * signH (rowOf r) N / ((N ^ 2 : ℕ) : ℝ)
    have hu : u ∈ Set.Icc (0 : ℝ) (signH (rowOf r) N) :=
      mesh_point_mem (signH_pos (rowOf r) hN) hMposNat m
    have hdev := row_F_dev_bound (rowOf r) N j hN hC20 hCcap0
      (e4 (rowOf r) (hrow_all r) j) (e5 (rowOf r) (hrow_all r) j)
      (e11 (rowOf r) (hrow_all r) j)
    have hres := row_F_bad_prob_le hα hbase hframe hT hχ (rowOf r) (hrow_all r) hN hs
      j i hu hCQin0 hCcap0 hCclose0 hC20 (hQb_all r j) (hcap_all r j)
      (hQ2_all r j) (hclose_all r j) (e6 (rowOf r) (hrow_all r) j)
      (e7 (rowOf r) (hrow_all r) j) hdev
    simpa [BF, rowOf, lvalOf, targetOf, u] using hres
  -- deterministic containment of the complement
  have hBad_subset : {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ⊆
      (⋃ p, BH p) ∪ (⋃ p, BF p) := by
    intro Z hZ
    by_contra hnot
    apply hZ
    dsimp only [PredictionGood]
    intro r j i j₁ j₂
    dsimp only [PredictionRowGoodAt]
    intro u hu
    have hHfull : predictionHSum (rowOf r) N (lvalOf r j) flow.Φ s i i i Z ≤
        targetOf r j / 2 := by
      by_contra hle
      apply hnot
      left
      exact Set.mem_iUnion.mpr ⟨(r, j, i), by
        simpa [BH, rowOf, lvalOf, targetOf] using not_le.mp hle⟩
    have hFmesh : ∀ m : Fin (N ^ 2 + 1),
        (signH (rowOf r) N / lvalOf r j) *
          ‖predictionForceProcess α T χ f (rowOf r) flow s N (lvalOf r j)
            i i i (((m : ℕ) : ℝ) * signH (rowOf r) N / ((N ^ 2 : ℕ) : ℝ)) Z‖ ≤
          targetOf r j / 8 := by
      intro m
      by_contra hle
      apply hnot
      right
      exact Set.mem_iUnion.mpr ⟨(r, j, i, m), by
        simpa [BF, rowOf, lvalOf, targetOf] using not_le.mp hle⟩
    exact predictionRowGoodAt_of_bounds hα hbase hχ (rowOf r) (hrow_all r) hN hs
      j i j₁ j₂ Z (hl_all r j) (hlh_all r j) hCQin0 hCcap0 hCE0 (hQb_all r j)
      (hcap_all r j) hCEall (e8 (rowOf r) (hrow_all r) j)
      (e9 (rowOf r) (hrow_all r) j) (e10 (rowOf r) (hrow_all r) j)
      hHfull hFmesh hu
  -- union bound
  have hfin_union : (productLaw f s N)
      ((⋃ p, BH p) ∪ (⋃ p, BF p)) ≠ ⊤ := measure_ne_top _ _
  have hstep1 : (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ≤
      (productLaw f s N).real (⋃ p, BH p) +
        (productLaw f s N).real (⋃ p, BF p) := by
    have h1 := measureReal_mono hBad_subset hfin_union
    have h2 := measureReal_union_le (μ := productLaw f s N)
      (⋃ p, BH p) (⋃ p, BF p)
    exact le_trans h1 h2
  have hunionH : (productLaw f s N).real (⋃ p, BH p) ≤
      ∑ p : Fin 2 × Fin 2 × Fin N, (productLaw f s N).real (BH p) :=
    measureReal_iUnion_fintype_le (μ := productLaw f s N) BH
  have hunionF : (productLaw f s N).real (⋃ p, BF p) ≤
      ∑ p : Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1),
        (productLaw f s N).real (BF p) :=
    measureReal_iUnion_fintype_le (μ := productLaw f s N) BF
  have hsumH : (∑ p : Fin 2 × Fin 2 × Fin N,
      (productLaw f s N).real (BH p)) ≤
      (4 * (N : ℝ)) * Real.exp (-(N : ℝ) ^ predDelta) := by
    have h1 : (∑ p : Fin 2 × Fin 2 × Fin N,
        (productLaw f s N).real (BH p)) ≤
        ∑ _p : Fin 2 × Fin 2 × Fin N, Real.exp (-(N : ℝ) ^ predDelta) :=
      Finset.sum_le_sum fun p _ => hBH_prob p
    have hcard : Fintype.card (Fin 2 × Fin 2 × Fin N) = 4 * N := by
      simp [Fintype.card_prod, Fintype.card_fin]
      ring
    have hsum_const : (∑ _p : Fin 2 × Fin 2 × Fin N,
        Real.exp (-(N : ℝ) ^ predDelta)) =
        (4 * (N : ℝ)) * Real.exp (-(N : ℝ) ^ predDelta) := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp [nsmul_eq_mul]
    exact le_trans h1 (le_of_eq hsum_const)
  have hsumF : (∑ p : Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1),
      (productLaw f s N).real (BF p)) ≤
      (4 * (N : ℝ) * ((N : ℝ) ^ 2 + 1)) *
        (6 * Real.exp (-(N : ℝ) ^ predDelta)) := by
    have h1 : (∑ p : Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1),
        (productLaw f s N).real (BF p)) ≤
        ∑ _p : Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1),
          6 * Real.exp (-(N : ℝ) ^ predDelta) :=
      Finset.sum_le_sum fun p _ => hBF_prob p
    have hcard : Fintype.card (Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1)) =
        4 * N * (N ^ 2 + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
      ring
    have hsum_const : (∑ _p : Fin 2 × Fin 2 × Fin N × Fin (N ^ 2 + 1),
        6 * Real.exp (-(N : ℝ) ^ predDelta)) =
        (4 * (N : ℝ) * ((N : ℝ) ^ 2 + 1)) *
          (6 * Real.exp (-(N : ℝ) ^ predDelta)) := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp [nsmul_eq_mul]
    exact le_trans h1 (le_of_eq hsum_const)
  have htotal : (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ≤
      (52 * (N : ℝ) ^ 3) * Real.exp (-(N : ℝ) ^ predDelta) := by
    have hstep2 := le_trans hstep1 (add_le_add hunionH hunionF)
    have hstep3 := le_trans hstep2 (add_le_add hsumH hsumF)
    have hexp_nonneg : 0 ≤ Real.exp (-(N : ℝ) ^ predDelta) := (Real.exp_pos _).le
    have hcoef : 4 * (N : ℝ) + 4 * (N : ℝ) * ((N : ℝ) ^ 2 + 1) * 6 ≤
        52 * (N : ℝ) ^ 3 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ (N : ℝ))
        nlinarith
      nlinarith
    calc (productLaw f s N).real
          {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z}
        ≤ (4 * (N : ℝ) + 4 * (N : ℝ) * ((N : ℝ) ^ 2 + 1) * 6) *
            Real.exp (-(N : ℝ) ^ predDelta) := by
          have hcomb : (4 * (N : ℝ)) * Real.exp (-(N : ℝ) ^ predDelta) +
              (4 * (N : ℝ) * ((N : ℝ) ^ 2 + 1)) *
                (6 * Real.exp (-(N : ℝ) ^ predDelta)) =
              (4 * (N : ℝ) + 4 * (N : ℝ) * ((N : ℝ) ^ 2 + 1) * 6) *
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

/-- Existential-constant form of `prediction_good_probability_of_inputs`. -/
theorem prediction_good_probability_of_inputs_exists {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hIn : PredictionInputs α T f χ flow) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood C α T f χ flow s N Z}
        ≤ (N : ℝ) ^ (-D) :=
  ⟨1, by norm_num, prediction_good_probability_of_inputs hα hα2 hbase hframe hχ hIn hs⟩

end RieszChaos
