module

public import RieszChaos.ProofsB.CutBIII.PB.DerivPoly
public import RieszChaos.ProofsB.CutBIII.PB.CrudeVarBounds
public import RieszChaos.ProofsB.S10.Corrected.Defs

/-!
# Uniform polynomial bound on `testedVariationTs` for an arbitrary trial

Combines the closed coordinate-Lipschitz estimates (`CrudeCoord`,
`CrudeVel`, `CrudeVarBounds`) with the base-time derivative bound
`derivWithin_testedPath_bound_poly` to obtain
`C * N^K * crudeH` for the corrected tested variation of an arbitrary
`CutTrial`, uniformly in `s ∈ [0,T]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma one_le_crudeH_trial {α : ℝ} {N : ℕ} (Z : Config N) : 1 ≤ crudeH α Z := by
  unfold crudeH
  have hnn : 0 ≤ ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
    Finset.sum_nonneg fun k _ => by positivity
  linarith

lemma norm_velocity_start_le_crudeH_trial {α : ℝ} {N : ℕ}
    (Z : Config N) (start : Fin N) :
    ‖velocity (Z start)‖ ≤ crudeH α Z := by
  have h1 : ‖velocity (Z start)‖ ≤
      ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
    have := Finset.single_le_sum
      (f := fun k : Fin N => ‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)
      (fun k _ => by positivity) (Finset.mem_univ start)
    have hnn : 0 ≤ ‖newtonAccel α N Z start‖ := norm_nonneg _
    linarith
  unfold crudeH
  linarith

lemma bgAdj_PB_eq_S11 (Lq B M : ℝ) : ∀ t : ℕ,
    PB.bgAdj Lq B M t = S11.bgAdj Lq B M t
  | 0 => rfl
  | t + 1 => by
      simp [PB.bgAdj, S11.bgAdj, bgAdj_PB_eq_S11 Lq B M t]

/-- Uniform polynomial-in-`N` crude bound on the corrected tested variation
of an arbitrary `CutTrial` (no `BaseProfile` assumption). -/
theorem exists_testedVariationTs_bound_trial (D : CutTrial) (n : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        ∀ (i j : Fin N), i ≠ j →
          ∀ (start : Fin N), ∀ u ∈ Set.Ioo (0 : ℝ) (signH D.row N),
            ∀ Z : Config N,
              ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ
                  n s N i j start n u Z‖ ≤
                C * (N : ℝ) ^ K * crudeH D.α Z := by
  have hT : 0 < D.T := (trialCore D).hT
  have hfield : ContinuousOn (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)) :=
    (trialCore D).riesz_cont
  have hCEspec := trialCE_spec D
  have hCE0 : 0 ≤ trialCE D := hCEspec.1
  have hCEbound := hCEspec.2
  have hMspec := trialM_spec D
  have hM0 : 0 ≤ trialM D := hMspec.1
  have hMfull := hMspec.2
  obtain ⟨Cts, Kts, hCts0, hTsEv⟩ := derivWithin_testedPath_bound_poly D n
  have hBpoly : PolyBounded (fun N : ℕ =>
      S11.bgLip (qLipConst D.α D.row D.χ D.hχ N) (trialM D) n) :=
    PolyBounded.bgLip_seq D.α (row := D.row) D.hχ (trialM D) hM0 n
  have hTpoly : PolyBounded (fun N : ℕ =>
      PB.bgAdj (qLipConst D.α D.row D.χ D.hχ N)
        (S11.bgLip (qLipConst D.α D.row D.χ D.hχ N) (trialM D) n) (trialM D) n) := by
    have h0 := PolyBounded.bgAdj_seq D.α (row := D.row) D.hχ (trialM D) hM0 n
    refine PolyBounded.of_bound h0 ?_
    filter_upwards with N
    exact le_of_eq (congrArg abs (bgAdj_PB_eq_S11 _ _ _ n))
  have hMle : ∀ᶠ N : ℕ in atTop,
      S11.bgLip (qLipConst D.α D.row D.χ D.hχ N) (trialM D) n ≤
        S11.bgLip (qLipConst D.α D.row D.χ D.hχ N) (trialM D) n := by
    exact Eventually.of_forall fun _ => le_rfl
  have hCmaxpoly : PolyBounded (fun N : ℕ =>
      max (trialCE D) (qValBound D.α D.hα D.hχ D.row N)) := by
    have hsum := (PolyBounded.const (trialCE D)).add
      (qValBound_poly D.α D.hα D.hχ (row := D.row))
    refine PolyBounded.of_bound hsum ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : 0 ≤ trialCE D := hCE0
    have h2 : 0 ≤ qValBound D.α D.hα D.hχ D.row N :=
      qValBound_nonneg D.α D.hα D.hχ D.row N
    have hmax_nonneg : 0 ≤ max (trialCE D) (qValBound D.α D.hα D.hχ D.row N) :=
      le_trans h1 (le_max_left _ _)
    have hsum_nonneg : 0 ≤ trialCE D + qValBound D.α D.hα D.hχ D.row N :=
      add_nonneg h1 h2
    rw [abs_of_nonneg hmax_nonneg, abs_of_nonneg hsum_nonneg]
    exact max_le (by linarith) (by linarith)
  let Ctot : ℕ → ℝ := fun N =>
    2 * (PB.bgAdj (qLipConst D.α D.row D.χ D.hχ N)
        (S11.bgLip (qLipConst D.α D.row D.χ D.hχ N) (trialM D) n) (trialM D) n +
      1 + max (trialCE D) (qValBound D.α D.hα D.hχ D.row N) +
      2 * Cts * (N : ℝ) ^ Kts)
  have hCtotpoly : PolyBounded Ctot := by
    have hsum : PolyBounded (fun N : ℕ =>
        PB.bgAdj (qLipConst D.α D.row D.χ D.hχ N)
            (S11.bgLip (qLipConst D.α D.row D.χ D.hχ N) (trialM D) n) (trialM D) n +
          1 + max (trialCE D) (qValBound D.α D.hα D.hχ D.row N) +
          2 * Cts * (N : ℝ) ^ Kts) :=
      ((hTpoly.add (PolyBounded.const 1)).add hCmaxpoly).add
        ((PolyBounded.rpow Kts).const_mul (2 * Cts))
    simpa [Ctot] using hsum.const_mul 2
  obtain ⟨C, K, hC0, hCtotbd⟩ := hCtotpoly
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hTsEv, hCtotbd] with N hN2 hTsN hCboundN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  let Lq : ℝ := qLipConst D.α D.row D.χ D.hχ N
  have hLqSpec := predictionQ_lipschitz_lval_const (α := D.α) (χ := D.χ) (row := D.row)
    D.hα D.hχ D.hrow hN1
  have hLq0 : 0 ≤ Lq := hLqSpec.1
  have hLq : ∀ (lval : ℝ), (lval = signB D.row N ∨ lval = signBPrime D.row N) →
      ∀ p q : Phase,
        ‖(fun p : Phase => predictionQ D.α D.χ D.row N lval p.1 p.2) p -
          (fun p : Phase => predictionQ D.α D.χ D.row N lval p.1 p.2) q‖ ≤
            Lq * ‖p - q‖ := by
    simpa [Lq] using hLqSpec.2
  let B : ℝ := S11.bgLip Lq (trialM D) n
  have hB0 : 0 ≤ B := S11.bgLip_nonneg hLq0 hM0 n
  let Tconst : ℝ := PB.bgAdj Lq B (trialM D) n
  have hT0 : 0 ≤ Tconst := PB.bgAdj_nonneg hLq0 hB0 hM0 n
  let Cmax : ℝ := max (trialCE D) (qValBound D.α D.hα D.hχ D.row N)
  have hCmax0 : 0 ≤ Cmax := by
    dsimp [Cmax]
    exact le_trans hCE0 (le_max_left _ _)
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
  have hsProfile : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH D.row N) := ⟨hu.1.le, hu.2.le⟩
  have hM : ∀ r ∈ profileTimeInterval D.T, ∀ z z' : Phase,
      dist (D.flow.Φ r s z) (D.flow.Φ r s z') ≤ trialM D * dist z z' :=
    fun r hr z z' => hMfull r hr s hsProfile z z'
  have hbgAll := PB.m1_coordLip_backgroundPath (α := D.α) (T := D.T) (f := D.g)
    (χ := D.χ) (row := D.row) D.hχ D.hrow hT D.flow.characteristic hN1 hs n i j
    (Lq := Lq) (M := trialM D) hLq0 hM0 hM hLq
  have hbg : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH D.row N),
      CoordLip (fun Z : Config N => backgroundPath D.α D.χ D.row D.flow.Φ
        n s N i j n k r Z) B :=
    fun k r hr => hbgAll n k r hr
  have hcoordAll := PB.m1_coordLip_testedPath (α := D.α) (T := D.T) (f := D.g)
    (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hT D.flow.characteristic hN1 hs n i j
    (Lq := Lq) (M := trialM D) hLq0 hM0 hM hLq (B := B) hB0 hbg
  have hcoord : ∀ r ∈ Set.Icc (0 : ℝ) (signH D.row N),
      CoordLip (fun Z : Config N => testedPath D.α D.χ D.row D.flow.Φ
        n s N i j start n r Z) Tconst :=
    fun r hr => hcoordAll start n r hr
  have hTi := PB.m1_norm_testedVariation_le (α := D.α) (T := D.T) (f := D.g)
    (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hfield hT (trialCE D) hCE0 hCEbound
    D.flow.characteristic hN1 hN2 hs n i j start Z hu.1 hu.2 hT0 hcoord
  have hTsN' := hTsN s hs i j hij start u huIcc Z
  have hsplit := PB.m1_testedVariationTs_eq_testedVariation_add (α := D.α) (T := D.T)
    (f := D.g) (χ := D.χ) (row := D.row) (Φ := D.flow.Φ) (n := n) (s := s)
    (N := N) (i := i) (j := j) (start := start) n u Z
  have hH1 : 1 ≤ crudeH D.α Z := one_le_crudeH_trial Z
  have hH0 : 0 ≤ crudeH D.α Z := le_trans zero_le_one hH1
  have hvelstart := norm_velocity_start_le_crudeH_trial (α := D.α) Z start
  have hsum := sum_variation_le_crudeH D.α Z
  have hCmaxH : Cmax ≤ Cmax * crudeH D.α Z := by
    calc Cmax = Cmax * 1 := (mul_one _).symm
      _ ≤ Cmax * crudeH D.α Z := mul_le_mul_of_nonneg_left hH1 hCmax0
  have hTsH : Cts * (N : ℝ) ^ Kts * crudeH D.α Z ≤
      2 * Cts * (N : ℝ) ^ Kts * crudeH D.α Z := by
    have hpow0 : 0 ≤ (N : ℝ) ^ Kts := Real.rpow_nonneg hNpos.le _
    have hcoef0 : 0 ≤ Cts * (N : ℝ) ^ Kts := mul_nonneg hCts0 hpow0
    nlinarith [hH1, hcoef0]
  have hTle : Tconst * (∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel D.α N Z k‖)) ≤
      Tconst * crudeH D.α Z :=
    mul_le_mul_of_nonneg_left hsum hT0
  have hbase_term : ‖velocity (Z start)‖ + Cmax ≤
      crudeH D.α Z + Cmax * crudeH D.α Z := by
    linarith [hvelstart, hCmaxH]
  calc ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ
          n s N i j start n u Z‖
      = ‖testedVariation D.α D.χ D.row D.flow.Φ n s N i j start n u Z +
          derivWithin (fun σ : ℝ =>
            testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
            (profileTimeInterval D.T) s‖ := by
            rw [hsplit]
    _ ≤ ‖testedVariation D.α D.χ D.row D.flow.Φ n s N i j start n u Z‖ +
          ‖derivWithin (fun σ : ℝ =>
            testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
            (profileTimeInterval D.T) s‖ :=
          norm_add_le _ _
    _ ≤ (Tconst * (∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel D.α N Z k‖)) +
          (‖velocity (Z start)‖ + Cmax)) +
          Cts * (N : ℝ) ^ Kts * crudeH D.α Z :=
          add_le_add hTi hTsN'
    _ ≤ (Tconst * crudeH D.α Z + (crudeH D.α Z + Cmax * crudeH D.α Z)) +
          2 * Cts * (N : ℝ) ^ Kts * crudeH D.α Z :=
          add_le_add (add_le_add hTle hbase_term) hTsH
    _ ≤ Ctot N * crudeH D.α Z := by
        dsimp [Ctot, Cmax, Tconst, B, Lq]
        have hpow0 : 0 ≤ (N : ℝ) ^ Kts := Real.rpow_nonneg hNpos.le _
        have hcoef0 : 0 ≤ Cts * (N : ℝ) ^ Kts := mul_nonneg hCts0 hpow0
        nlinarith [hH0, hH1, hT0, hCmax0, hcoef0]
    _ ≤ C * (N : ℝ) ^ K * crudeH D.α Z :=
        mul_le_mul_of_nonneg_right hCtot_le hH0

end RieszChaos.ProofsB.CutBIII.PB
