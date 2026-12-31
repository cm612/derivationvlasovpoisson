module

public import RieszChaos.ProofsB.CutBIII.CrudePaths
public import RieszChaos.ProofsB.S10.Corrected.Defs

/-!
# Crude bound on the corrected tested variations `testedVariationTs`

From the explicit base-time derivative bound `CutTsDerivativeBound` and the
closed S5 coordinate-Lipschitz estimate `norm_testedVariation_le` we obtain
a polynomial-in-`N` bound on `testedVariationTs` by `crudeH`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- A uniform-in-base-time Lipschitz constant of the shifted characteristics
`z ↦ Φ r s z`, obtained from the two uniform Gronwall bounds. -/
lemma cut_shifted_lipschitz_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ z z' : Phase, dist (Φ r s z) (Φ r s z') ≤ M * dist z z' := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := characteristic_flow_dist_le hbase hΦ
  obtain ⟨M₂, hM₂0, hM₂⟩ := characteristic_flow_back_dist_le hbase hΦ
  refine ⟨M₁ * M₂, mul_nonneg hM₁0 hM₂0, fun r hr s hs z z' => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hcomp : Φ r s z = Φ r 0 (Φ 0 s z) :=
    (hΦ.composition r hr 0 h0 s hsP z).symm
  have hcomp' : Φ r s z' = Φ r 0 (Φ 0 s z') :=
    (hΦ.composition r hr 0 h0 s hsP z').symm
  rw [hcomp, hcomp']
  calc dist (Φ r 0 (Φ 0 s z)) (Φ r 0 (Φ 0 s z'))
      ≤ M₁ * dist (Φ 0 s z) (Φ 0 s z') := hM₁ r hr _ _
    _ ≤ M₁ * (M₂ * dist z z') := by
        refine mul_le_mul_of_nonneg_left ?_ hM₁0
        simpa [dist_eq_norm] using hM₂ s hsP z z'
    _ = M₁ * M₂ * dist z z' := by ring

/-- The corrected variation `testedVariationTs` equals the legacy tested
variation plus the base-time derivative term. -/
lemma testedVariationTs_eq_testedVariation_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j start : Fin N}
    (t : ℕ) (u : ℝ) (Z : Config N) :
    S10Corrected.testedVariationTs α T χ row Φ n s N i j start t u Z =
      testedVariation α χ row Φ n s N i j start t u Z +
        derivWithin (fun σ : ℝ => testedPath α χ row Φ n σ N i j start t u Z)
          (profileTimeInterval T) s := by
  unfold S10Corrected.testedVariationTs S10Corrected.mathcalTs testedVariation mathcalT
  abel


lemma norm_velocity_start_le_crudeH
    {α : ℝ} {N : ℕ} (Z : Config N) (start : Fin N) :
    ‖velocity (Z start)‖ ≤ crudeH α Z := by
  have h1 : ‖velocity (Z start)‖ ≤ ∑ k : Fin N, ‖velocity (Z k)‖ :=
    Finset.single_le_sum (f := fun k : Fin N => ‖velocity (Z k)‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ start)
  exact h1.trans (sum_velocity_le_crudeH α Z)

lemma one_le_crudeH {α : ℝ} {N : ℕ} (Z : Config N) : 1 ≤ crudeH α Z := by
  unfold crudeH
  have hnn : 0 ≤ ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
    Finset.sum_nonneg fun k _ => by positivity
  linarith

/-- A uniform crude bound on `testedVariationTs` from `CutTsDerivativeBound`
and the closed S5 estimates. -/
lemma exists_testedVariationTs_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hbase : BaseProfile α T f)
    (hTs : CutTsDerivativeBound α T f χ row flow n) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
      ∀ (start : Fin N), ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ Z : Config N,
        ‖S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j start n u Z‖ ≤
          C * (N : ℝ) ^ K * crudeH α Z := by
  obtain ⟨M, hM0, hMunif⟩ := cut_shifted_lipschitz_uniform hbase flow.characteristic
  obtain ⟨Cts, Kts, hCts0, hTsEv⟩ := hTs
  have hBpoly : PolyBounded (fun N : ℕ => bgLip (qLipConst α row χ hχ N) M n) :=
    PolyBounded.bgLip_seq α (row := row) hχ M hM0 n
  have hTpoly : PolyBounded (fun N : ℕ =>
      bgAdj (qLipConst α row χ hχ N) (bgLip (qLipConst α row χ hχ N) M n) M n) :=
    PolyBounded.bgAdj_seq α (row := row) hχ M hM0 n
  have hCmaxpoly : PolyBounded (fun N : ℕ =>
      max (profileFieldBound hbase) (qValBound α hα hχ row N)) := by
    have hsum := (PolyBounded.const (profileFieldBound hbase)).add
      (qValBound_poly α hα hχ (row := row))
    refine PolyBounded.of_bound hsum ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : 0 ≤ profileFieldBound hbase := profileFieldBound_nonneg hbase
    have h2 : 0 ≤ qValBound α hα hχ row N := qValBound_nonneg α hα hχ row N
    rw [abs_of_nonneg (le_trans h1 (le_max_left _ _)), abs_of_nonneg (add_nonneg h1 h2)]
    exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
  let Ctot : ℕ → ℝ := fun N =>
    2 * (bgAdj (qLipConst α row χ hχ N) (bgLip (qLipConst α row χ hχ N) M n) M n +
      1 + max (profileFieldBound hbase) (qValBound α hα hχ row N) +
      2 * Cts * (N : ℝ) ^ Kts)
  have hCtotpoly : PolyBounded Ctot := by
    have hsum : PolyBounded (fun N : ℕ =>
        bgAdj (qLipConst α row χ hχ N) (bgLip (qLipConst α row χ hχ N) M n) M n +
          1 + max (profileFieldBound hbase) (qValBound α hα hχ row N) +
          2 * Cts * (N : ℝ) ^ Kts) :=
      ((hTpoly.add (PolyBounded.const 1)).add hCmaxpoly).add
        ((PolyBounded.rpow Kts).const_mul (2 * Cts))
    simpa [Ctot] using hsum.const_mul 2
  obtain ⟨C, K, hC0, hCtotbd⟩ := hCtotpoly
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hTsEv, hCtotbd] with N hN2 hTsN hCboundN
  have hN : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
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
  let Cmax : ℝ := max (profileFieldBound hbase) (qValBound α hα hχ row N)
  have hCmax0 : 0 ≤ Cmax := by
    dsimp [Cmax]; exact le_trans (profileFieldBound_nonneg hbase) (le_max_left _ _)
  have hCtot_eq : Ctot N = 2 * (Tconst + 1 + Cmax + 2 * Cts * (N : ℝ) ^ Kts) := rfl
  have hpow0 : 0 ≤ (N : ℝ) ^ Kts := Real.rpow_nonneg hNpos.le _
  have hcoef0 : 0 ≤ 2 * Cts * (N : ℝ) ^ Kts :=
    mul_nonneg (mul_nonneg (by norm_num) hCts0) hpow0
  have hCtot_nn : 0 ≤ Ctot N := by
    rw [hCtot_eq]; nlinarith [hT0, hCmax0, hcoef0]
  have hTconst_le : Tconst ≤ |Ctot N| := by
    rw [abs_of_nonneg hCtot_nn]
    rw [hCtot_eq]; nlinarith [hT0, hCmax0, hcoef0]
  have hCmax_le : Cmax ≤ |Ctot N| := by
    rw [abs_of_nonneg hCtot_nn]
    rw [hCtot_eq]; nlinarith [hT0, hCmax0, hcoef0]
  have hCtot_le : Ctot N ≤ C * (N : ℝ) ^ K := by
    have h := hCboundN
    rwa [abs_of_nonneg hCtot_nn] at h
  intro s hs i j hij start u hu Z
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.1.le, hu.2.le⟩
  have hM : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (flow.Φ r s z) (flow.Φ r s z') ≤ M * dist z z' := fun r hr z z' =>
    hMunif r hr s hs z z'
  have hbgAll := coordLip_backgroundPath (α := α) (T := T) (f := f) (χ := χ)
    (row := row) hχ hrow hbase flow.characteristic hN hs n i j
    (Lq := Lq) (M := M) hLq0 hM0 hM hLq
  have hbg : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z : Config N => backgroundPath α χ row flow.Φ n s N i j n k r Z) B :=
    fun k r hr => hbgAll n k r hr
  have hcoordAll := coordLip_testedPath (α := α) (T := T) (f := f) (χ := χ)
    (row := row) hα hχ hrow hbase flow.characteristic hN hs n i j
    (Lq := Lq) (M := M) hLq0 hM0 hM hLq (B := B) hB0 hbg
  have hcoord : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z : Config N => testedPath α χ row flow.Φ n s N i j start n r Z)
        Tconst :=
    fun r hr => hcoordAll start n r hr
  have hTi := norm_testedVariation_le (α := α) (T := T) (f := f) (χ := χ)
    (row := row) hα hχ hrow hbase flow.characteristic hN hN2 hs n i j start Z
    hu.1 hu.2 hT0 hcoord
  have hTsN' := hTsN s hs i j hij start n u huIcc Z
  have hsplit := testedVariationTs_eq_testedVariation_add (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (Φ := flow.Φ) (n := n) (s := s) (N := N) (i := i) (j := j)
    (start := start) n u Z
  have hH1 : 1 ≤ crudeH α Z := one_le_crudeH Z
  have hH0 : 0 ≤ crudeH α Z := le_trans zero_le_one hH1
  have hvelstart := norm_velocity_start_le_crudeH (α := α) Z start
  have hsum := sum_variation_le_crudeH (α := α) Z
  have hCmaxH : Cmax ≤ Cmax * crudeH α Z := by
    calc Cmax = Cmax * 1 := (mul_one _).symm
      _ ≤ Cmax * crudeH α Z := mul_le_mul_of_nonneg_left hH1 hCmax0
  have hTsH : Cts * (N : ℝ) ^ Kts * (1 + crudeH α Z) ≤
      2 * Cts * (N : ℝ) ^ Kts * crudeH α Z := by
    have hpow0 : 0 ≤ (N : ℝ) ^ Kts := Real.rpow_nonneg hNpos.le _
    have hcoef0 : 0 ≤ Cts * (N : ℝ) ^ Kts := mul_nonneg hCts0 hpow0
    nlinarith [hH1, hcoef0]
  have hTle : Tconst * (∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)) ≤
      Tconst * crudeH α Z :=
    mul_le_mul_of_nonneg_left hsum hT0
  have hbase_term : ‖velocity (Z start)‖ + Cmax ≤
      crudeH α Z + Cmax * crudeH α Z := by
    linarith [hvelstart, hCmaxH]
  calc ‖S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j start n u Z‖
      = ‖testedVariation α χ row flow.Φ n s N i j start n u Z +
          derivWithin (fun σ : ℝ =>
            testedPath α χ row flow.Φ n σ N i j start n u Z) (profileTimeInterval T) s‖ := by
            rw [hsplit]
    _ ≤ ‖testedVariation α χ row flow.Φ n s N i j start n u Z‖ +
          ‖derivWithin (fun σ : ℝ =>
            testedPath α χ row flow.Φ n σ N i j start n u Z) (profileTimeInterval T) s‖ :=
          norm_add_le _ _
    _ ≤ (Tconst * (∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)) +
          (‖velocity (Z start)‖ + Cmax)) +
          Cts * (N : ℝ) ^ Kts * (1 + crudeH α Z) :=
          add_le_add hTi hTsN'
    _ ≤ (Tconst * crudeH α Z + (crudeH α Z + Cmax * crudeH α Z)) +
          2 * Cts * (N : ℝ) ^ Kts * crudeH α Z :=
          add_le_add (add_le_add hTle hbase_term) hTsH
    _ ≤ Ctot N * crudeH α Z := by
        dsimp [Ctot, Cmax, Tconst, B, Lq]
        have hpow0 : 0 ≤ (N : ℝ) ^ Kts := Real.rpow_nonneg hNpos.le _
        have hcoef0 : 0 ≤ Cts * (N : ℝ) ^ Kts := mul_nonneg hCts0 hpow0
        nlinarith [hH0, hH1, hT0, hCmax0, hcoef0]
    _ ≤ C * (N : ℝ) ^ K * crudeH α Z :=
        mul_le_mul_of_nonneg_right hCtot_le hH0

end RieszChaos.ProofsB.CutBIII
