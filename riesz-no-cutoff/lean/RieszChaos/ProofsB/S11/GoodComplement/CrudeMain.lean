module

public import RieszChaos.ProofsB.S11.GoodComplement.CrudePoly

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

noncomputable def flowLipConst
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) : ℝ :=
  Classical.choose (characteristic_shifted_lipschitz hbase hΦ hs)

lemma flowLipConst_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) : 0 ≤ flowLipConst hbase hΦ hs :=
  (Classical.choose_spec (characteristic_shifted_lipschitz hbase hΦ hs)).1

lemma flowLipConst_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r s z) (Φ r s z') ≤ flowLipConst hbase hΦ hs * dist z z' :=
  (Classical.choose_spec (characteristic_shifted_lipschitz hbase hΦ hs)).2

lemma inv_signW_poly {row : ScalesRow} :
    PolyBounded (fun N : ℕ => (signW row N)⁻¹) := by
  refine PolyBounded.of_bound (PolyBounded.rpow (row.w : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow_nn : 0 ≤ (N : ℝ) ^ (row.w : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [inv_signW_eq hN, abs_of_nonneg hpow_nn]

lemma signA_power_poly (row : ScalesRow) (d : ℝ) :
    PolyBounded (fun N : ℕ => (signA row N) ^ (-d)) := by
  refine PolyBounded.of_bound (PolyBounded.rpow ((row.a : ℝ) * d)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow_nn : 0 ≤ (N : ℝ) ^ ((row.a : ℝ) * d) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [signA_rpow_neg hN d, abs_of_nonneg hpow_nn]

lemma PolyBounded.max_two {A B : ℕ → ℝ} (hA : PolyBounded A) (hB : PolyBounded B)
    (hA0 : ∀ᶠ N : ℕ in atTop, 0 ≤ A N) (hB0 : ∀ᶠ N : ℕ in atTop, 0 ≤ B N) :
    PolyBounded (fun N => max (A N) (B N)) := by
  have hsum := hA.add hB
  refine PolyBounded.of_bound hsum ?_
  filter_upwards [hA0, hB0] with N hAN hBN
  have hsum0 : 0 ≤ A N + B N := add_nonneg hAN hBN
  rw [abs_of_nonneg (le_trans hAN (le_max_left _ _)),
    abs_of_nonneg hsum0]
  exact max_le (le_add_of_nonneg_right hBN) (le_add_of_nonneg_left hAN)

set_option maxHeartbeats 500000 in
theorem eventually_predictionLT_crude_poly
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N),
        ∀ Z : Config N,
          |predictionLT α T f χ row flow n s N i j u Z| ≤
            C * (N : ℝ) ^ K * crudeH α Z := by
  obtain ⟨Cψ, hCψ0, hψb⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨Lψ, hLψ0, hψL⟩ := hbase.score_boundedLipschitz.lipschitz
  obtain ⟨Cχ, hCχ0, hCχ⟩ := RieszChaos.N2.smoothCutoff_exists_deriv_bound hχ
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα.pos, hCχ0]
  let CcutN : ℕ → ℝ := fun N =>
    2 * (2 * Cψ * CC + 8 * Lψ) + (2 * (8 * Cψ * Cχ)) * (signW row N)⁻¹
  have hCcutpoly : PolyBounded CcutN := by
    have h := (PolyBounded.const (2 * (2 * Cψ * CC + 8 * Lψ))).add
      ((inv_signW_poly (row := row)).const_mul (2 * (8 * Cψ * Cχ)))
    simpa [CcutN] using h
  let M : ℝ := flowLipConst hbase flow.characteristic hs
  have hM0 : 0 ≤ M := flowLipConst_nonneg hbase flow.characteristic hs
  have hM : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (flow.Φ r s z) (flow.Φ r s z') ≤ M * dist z z' :=
    flowLipConst_bound hbase flow.characteristic hs
  let Bseq : ℕ → ℝ := fun N => bgLip (qLipConst α row χ hχ N) M n
  have hBpoly : PolyBounded Bseq := PolyBounded.bgLip_seq α (row := row) hχ M hM0 n
  let Tseq : ℕ → ℝ := fun N =>
    bgAdj (qLipConst α row χ hχ N) (Bseq N) M n
  have hTpoly : PolyBounded Tseq := PolyBounded.bgAdj_seq α (row := row) hχ M hM0 n
  let CmaxSeq : ℕ → ℝ := fun N =>
    max (profileFieldBound hbase) (qValBound α hα hχ row N)
  have hCmaxpoly : PolyBounded CmaxSeq := by
    have hqv := qValBound_poly α hα hχ (row := row)
    exact PolyBounded.max_two (PolyBounded.const (profileFieldBound hbase)) hqv
      (Eventually.of_forall fun N => profileFieldBound_nonneg hbase)
      (Eventually.of_forall fun N => qValBound_nonneg α hα hχ row N)
  let Cseq : ℕ → ℝ := fun N =>
    CcutN N * (signA row N) ^ (-(3 - (row.d : ℝ))) *
      (2 * Tseq N + 2 + 2 * CmaxSeq N)
  have hCseqpoly : PolyBounded Cseq := by
    have hA := signA_power_poly row (3 - (row.d : ℝ))
    have hrest : PolyBounded (fun N => 2 * Tseq N + 2 + 2 * CmaxSeq N) :=
      ((hTpoly.const_mul 2).add (PolyBounded.const 2)).add (hCmaxpoly.const_mul 2)
    have h := (hCcutpoly.mul hA).mul hrest
    simpa [Cseq] using h
  obtain ⟨C, K, hC0, hCbound⟩ := hCseqpoly
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_scale_small row hrow,
    eventually_signRstar_le_signW row hrow, hCbound] with N hN2 hscale hRw hCboundN
  have hN : 1 ≤ N := by omega
  let Lq : ℝ := qLipConst α row χ hχ N
  have hLqSpec := predictionQ_lipschitz_lval_const (α := α) (χ := χ) (row := row)
    hα hχ hrow hN
  have hLq0 : 0 ≤ Lq := hLqSpec.1
  have hLq : ∀ (lval : ℝ), (lval = signB row N ∨ lval = signBPrime row N) →
      ∀ p q : Phase,
        ‖(fun p : Phase => predictionQ α χ row N lval p.1 p.2) p -
          (fun p : Phase => predictionQ α χ row N lval p.1 p.2) q‖ ≤ Lq * ‖p - q‖ := by
    simpa [Lq] using hLqSpec.2
  let B : ℝ := bgLip Lq M n
  have hB0 : 0 ≤ B := bgLip_nonneg hLq0 hM0 n
  let Tconst : ℝ := bgAdj Lq B M n
  have hT0 : 0 ≤ Tconst := bgAdj_nonneg hLq0 hB0 hM0 n
  intro i j hij u hu Z
  have hbgAll := coordLip_backgroundPath (α := α) (T := T) (f := f) (χ := χ) (row := row)
      hχ hrow hbase flow.characteristic hN hs n i j
      (Lq := Lq) (M := M) hLq0 hM0 hM hLq
  have hbg : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z : Config N => backgroundPath α χ row flow.Φ n s N i j n k r Z) B :=
    fun k r hr => hbgAll n k r hr
  have hcoordAll := coordLip_testedPath (α := α) (T := T) (f := f) (χ := χ) (row := row)
      hα hχ hrow hbase flow.characteristic hN hs n i j
      (Lq := Lq) (M := M) hLq0 hM0 hM hLq (B := B) hB0 hbg
  have hcoord : ∀ (start : Fin N), ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z : Config N => testedPath α χ row flow.Φ n s N i j start n r Z)
        Tconst :=
    fun start r hr => hcoordAll start n r hr
  have hu0 : 0 < u := hu.1
  have huHlt : u < signH row N := hu.2
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu0.le, huHlt.le⟩
  let CmaxN : ℝ := CmaxSeq N
  have hCmax0 : 0 ≤ CmaxN := by
    dsimp [CmaxN, CmaxSeq]
    exact le_trans (profileFieldBound_nonneg hbase) (le_max_left _ _)
  let S : ℝ := ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)
  have hSle : S ≤ crudeH α Z := sum_variation_le_crudeH α Z
  have hH1 : 1 ≤ crudeH α Z := by
    dsimp [crudeH]
    have hnn : 0 ≤ ∑ k : Fin N,
        (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  have hH0 : 0 ≤ crudeH α Z := le_trans zero_le_one hH1
  have hvele : ∀ k : Fin N, ‖velocity (Z k)‖ ≤ crudeH α Z := by
    intro k
    have h1 : ‖velocity (Z k)‖ ≤ ∑ l : Fin N, ‖velocity (Z l)‖ :=
      Finset.single_le_sum (f := fun l : Fin N => ‖velocity (Z l)‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ k)
    exact h1.trans (sum_velocity_le_crudeH α Z)
  have hTi := norm_testedVariation_le (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hbase flow.characteristic hN hN2 hs n i j i Z hu0 huHlt hT0 (hcoord i)
  have hTj := norm_testedVariation_le (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hbase flow.characteristic hN hN2 hs n i j j Z hu0 huHlt hT0 (hcoord j)
  have hsumVar : ‖testedVariation α χ row flow.Φ n s N i j i n u Z‖ +
      ‖testedVariation α χ row flow.Φ n s N i j j n u Z‖ ≤
      (2 * Tconst + 2 + 2 * CmaxN) * crudeH α Z := by
    have hCmaxH : CmaxN ≤ CmaxN * crudeH α Z := by
      calc CmaxN = CmaxN * 1 := (mul_one _).symm
        _ ≤ CmaxN * crudeH α Z := mul_le_mul_of_nonneg_left hH1 hCmax0
    have hTterm : Tconst * S ≤ Tconst * crudeH α Z :=
      mul_le_mul_of_nonneg_left hSle hT0
    have hvi := hvele i
    have hvj := hvele j
    nlinarith
  have hder := abs_fderiv_predictionPhi_apply_crude_le (α := α) (T := T) (f := f)
    (χ := χ) (row := row) hbase hχ hα hrow hd hN hCψ0 hψb hLψ0 hψL hCχ0 hCχ
    hscale.1 hscale.2 hRw hs hu0 huHlt.le
    (predictedPath α χ row flow.Φ n s N i j i u Z,
      predictedPath α χ row flow.Φ n s N i j j u Z)
    (testedVariation α χ row flow.Φ n s N i j i n u Z,
      testedVariation α χ row flow.Φ n s N i j j n u Z)
  have hcut_eq : 2 * (2 * Cψ * CC + 8 * Lψ + 8 * Cψ * Cχ / signW row N) = CcutN N := by
    dsimp [CC, CcutN]
    rw [div_eq_mul_inv]
    ring
  have hLT_bound : |predictionLT α T f χ row flow n s N i j u Z| ≤
      CcutN N * (signA row N) ^ (-(3 - (row.d : ℝ))) *
        (‖testedVariation α χ row flow.Φ n s N i j i n u Z‖ +
          ‖testedVariation α χ row flow.Φ n s N i j j n u Z‖) := by
    have h := hder
    rw [hcut_eq] at h
    simpa [predictionLT, predRelPos] using h
  have hCseq0 : 0 ≤ Cseq N := by
    dsimp [Cseq, CmaxSeq]
    have hlq0 := hLq0
    have hinvW0 : 0 ≤ (signW row N)⁻¹ :=
      inv_nonneg.mpr (lengthScale_pos (row.w : ℝ) hN).le
    have hpow0 : 0 ≤ (signA row N) ^ (-(3 - (row.d : ℝ))) :=
      Real.rpow_nonneg (lengthScale_pos (row.a : ℝ) hN).le _
    have hTnn : 0 ≤ Tseq N := hT0
    have hCmaxN : 0 ≤ CmaxSeq N := hCmax0
    have hCcut0 : 0 ≤ CcutN N := by
      dsimp [CcutN]
      have h1 : 0 ≤ 2 * (2 * Cψ * CC + 8 * Lψ) := by positivity
      have h2 : 0 ≤ 2 * (8 * Cψ * Cχ) := by positivity
      nlinarith
    positivity
  have hCboundN' : Cseq N ≤ C * (N : ℝ) ^ K := by
    have h := hCboundN
    rw [abs_of_nonneg hCseq0] at h
    exact h
  calc |predictionLT α T f χ row flow n s N i j u Z|
      ≤ CcutN N * (signA row N) ^ (-(3 - (row.d : ℝ))) *
          (‖testedVariation α χ row flow.Φ n s N i j i n u Z‖ +
            ‖testedVariation α χ row flow.Φ n s N i j j n u Z‖) := hLT_bound
    _ ≤ CcutN N * (signA row N) ^ (-(3 - (row.d : ℝ))) *
          ((2 * Tconst + 2 + 2 * CmaxN) * crudeH α Z) := by
        have hCcut0 : 0 ≤ CcutN N * (signA row N) ^ (-(3 - (row.d : ℝ))) := by
          have hinvW0 : 0 ≤ (signW row N)⁻¹ :=
            inv_nonneg.mpr (lengthScale_pos (row.w : ℝ) hN).le
          have hCcut0' : 0 ≤ CcutN N := by
            dsimp [CcutN]
            have h1 : 0 ≤ 2 * (2 * Cψ * CC + 8 * Lψ) := by positivity
            have h2 : 0 ≤ 2 * (8 * Cψ * Cχ) := by positivity
            nlinarith
          exact mul_nonneg hCcut0' (Real.rpow_nonneg (lengthScale_pos (row.a : ℝ) hN).le _)
        exact mul_le_mul_of_nonneg_left hsumVar hCcut0
    _ = Cseq N * crudeH α Z := by
        dsimp [Cseq]; ring
    _ ≤ C * (N : ℝ) ^ K * crudeH α Z := by
        exact mul_le_mul_of_nonneg_right hCboundN' hH0

end RieszChaos.ProofsB.S11
