module

public import RieszChaos.ProofsB.CutM1.DerivPoly
public import RieszChaos.ProofsB.CutM1.HTopDeriv
public import RieszChaos.ProofsB.CutM1.CrudeCoord
public import RieszChaos.ProofsB.S11.GoodComplement.CrudePoly

/-!
# Uniform crude bound on the corrected tested variations for a trial

Combines the polynomial base-time derivative bound `DerivPoly`, the closed
coordinate-Lipschitz estimates and the endpoint bounds at `u = 0` and
`u = signH` to get `‖testedVariationTs‖ ≤ C N^K * crudeH` uniformly over
the closed offset interval `[0, signH]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_bgAdj_eq_s11 (Lq B M : ℝ) : ∀ t : ℕ,
    bgAdj Lq B M t = RieszChaos.ProofsB.S11.bgAdj Lq B M t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show 2 + Lq * (bgAdj Lq B M t + B) =
      2 + Lq * (RieszChaos.ProofsB.S11.bgAdj Lq B M t + B)
    rw [ih]

theorem m1_norm_testedVariationTs_le_trial (D : CutTrial) (n : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        ∀ (start : Fin N), ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
          ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j start n u Z‖ ≤
            C * (N : ℝ) ^ K * crudeH D.α Z := by
  obtain ⟨hT, hfield, ⟨CE, hCE0, hCEbound⟩, ⟨M, hM0, hMprof⟩⟩ := profileCore_of_trial D
  obtain ⟨Cts, Kts, hCts0, hTsEv⟩ := m1_derivWithin_testedPath_bound_trial_poly D n
  have hBpoly : PolyBounded (fun N : ℕ =>
      bgLip (qLipConst D.α D.row D.χ D.hχ N) M n) :=
    PolyBounded.bgLip_seq D.α (row := D.row) D.hχ M hM0 n
  have hTpoly : PolyBounded (fun N : ℕ =>
      bgAdj (qLipConst D.α D.row D.χ D.hχ N)
        (bgLip (qLipConst D.α D.row D.χ D.hχ N) M n) M n) := by
    have h := PolyBounded.bgAdj_seq D.α (row := D.row) D.hχ M hM0 n
    refine PolyBounded.of_bound h ?_
    filter_upwards with N
    rw [m1_bgAdj_eq_s11]
  let CmaxF : ℕ → ℝ := fun N => max CE (qValBound D.α D.hα D.hχ D.row N)
  have hCmaxF_poly : PolyBounded CmaxF := by
    have hsum := (PolyBounded.const CE).add (qValBound_poly D.α D.hα D.hχ (row := D.row))
    refine PolyBounded.of_bound hsum ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have h1 : 0 ≤ CE := hCE0
    have h2 : 0 ≤ qValBound D.α D.hα D.hχ D.row N :=
      qValBound_nonneg D.α D.hα D.hχ D.row N
    have hmax : 0 ≤ CmaxF N := le_trans h1 (le_max_left _ _)
    rw [abs_of_nonneg hmax, abs_of_nonneg (add_nonneg h1 h2)]
    exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
  let Ctot : ℕ → ℝ := fun N =>
    2 * (bgAdj (qLipConst D.α D.row D.χ D.hχ N)
        (bgLip (qLipConst D.α D.row D.χ D.hχ N) M n) M n +
      1 + CmaxF N + 2 * Cts * (N : ℝ) ^ Kts)
  have hCtotpoly : PolyBounded Ctot := by
    have hsum : PolyBounded (fun N : ℕ =>
        bgAdj (qLipConst D.α D.row D.χ D.hχ N)
          (bgLip (qLipConst D.α D.row D.χ D.hχ N) M n) M n +
        1 + CmaxF N + 2 * Cts * (N : ℝ) ^ Kts) :=
      ((hTpoly.add (PolyBounded.const 1)).add hCmaxF_poly).add
        ((PolyBounded.rpow Kts).const_mul (2 * Cts))
    simpa [Ctot] using hsum.const_mul 2
  obtain ⟨C, K, hC0, hCtotbd⟩ := hCtotpoly
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hTsEv, hCtotbd] with N hN2 hTsN hCboundN
  have hN : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  let Lq : ℝ := qLipConst D.α D.row D.χ D.hχ N
  have hLqSpec := predictionQ_lipschitz_lval_const (α := D.α) (χ := D.χ) (row := D.row)
    D.hα D.hχ D.hrow hN
  have hLq0 : 0 ≤ Lq := hLqSpec.1
  have hLq : ∀ (lval : ℝ), (lval = signB D.row N ∨ lval = signBPrime D.row N) →
      ∀ p q : Phase,
        ‖(fun p : Phase => predictionQ D.α D.χ D.row N lval p.1 p.2) p -
          (fun p : Phase => predictionQ D.α D.χ D.row N lval p.1 p.2) q‖ ≤ Lq * ‖p - q‖ := by
    simpa [Lq] using hLqSpec.2
  let B : ℝ := bgLip Lq M n
  have hB0 : 0 ≤ B := bgLip_nonneg hLq0 hM0 n
  let Tconst : ℝ := bgAdj Lq B M n
  have hT0 : 0 ≤ Tconst := bgAdj_nonneg hLq0 hB0 hM0 n
  let Cmax : ℝ := CmaxF N
  have hCmax_eq : max CE (qValBound D.α D.hα D.hχ D.row N) = Cmax := rfl
  have hCmax0 : 0 ≤ Cmax := by
    dsimp [Cmax, CmaxF]
    exact le_trans hCE0 (le_max_left _ _)
  have hCtot_eq : Ctot N = 2 * (Tconst + 1 + Cmax + 2 * Cts * (N : ℝ) ^ Kts) := rfl
  have hpow0 : 0 ≤ (N : ℝ) ^ Kts := Real.rpow_nonneg hNpos.le _
  have hcoef0 : 0 ≤ 2 * Cts * (N : ℝ) ^ Kts :=
    mul_nonneg (mul_nonneg (by norm_num) hCts0) hpow0
  have hCtot_nn : 0 ≤ Ctot N := by
    rw [hCtot_eq]
    nlinarith [hT0, hCmax0, hcoef0]
  have hCtot_le : Ctot N ≤ C * (N : ℝ) ^ K := by
    have h := hCboundN
    rwa [abs_of_nonneg hCtot_nn] at h
  intro s hs i j hij start u hu Z
  have hHpos : 0 < signH D.row N := signH_pos'' D.row hN
  have hHle : signH D.row N ≤ 1 := signH_le_one'' D.row D.hrow hN
  have hHlt : signH D.row N < 1 := signH_lt_one_of_two_le D.row D.hrow hN2
  have hH1c : 1 ≤ crudeH D.α Z := m1_one_le_crudeH Z
  have hH0c : 0 ≤ crudeH D.α Z := le_trans zero_le_one hH1c
  have hMs : ∀ r ∈ profileTimeInterval D.T, ∀ z z' : Phase,
      dist (D.flow.Φ r s z) (D.flow.Φ r s z') ≤ M * dist z z' :=
    fun r hr z z' => hMprof r hr s (profileTimeInterval_subset hs) z z'
  have hbgAll := m1_coordLip_backgroundPath (α := D.α) (T := D.T) (f := D.g)
    (χ := D.χ) (row := D.row) D.hχ D.hrow hT D.flow.characteristic hN hs n i j
    (Lq := Lq) (M := M) hLq0 hM0 hMs hLq
  have hbg : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH D.row N),
      CoordLip (fun Z : Config N => backgroundPath D.α D.χ D.row D.flow.Φ n s N i j n k r Z) B :=
    fun k r hr => hbgAll n k r hr
  have hcoordAll := m1_coordLip_testedPath (α := D.α) (T := D.T) (f := D.g)
    (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hT D.flow.characteristic hN hs n i j
    (Lq := Lq) (M := M) hLq0 hM0 hMs hLq (B := B) hB0 hbg
  have hcoord : ∀ r ∈ Set.Icc (0 : ℝ) (signH D.row N),
      CoordLip (fun Z' : Config N =>
        testedPath D.α D.χ D.row D.flow.Φ n s N i j start n r Z') Tconst :=
    fun r hr => hcoordAll start n r hr
  have hgen_le : ∀ u' ∈ Set.Icc (0 : ℝ) (signH D.row N),
      ‖phaseNewtonGenerator D.α N Z
          (fun Z' => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u' Z')‖ ≤
        Tconst * crudeH D.α Z := by
    intro u' hu'
    have hp := m1_norm_phaseNewtonGenerator_testedPath_le (α := D.α) (T := D.T)
      (f := D.g) (χ := D.χ) (row := D.row) D.hrow D.flow.characteristic hN hs
      n i j start n Z u' hu' hT0 hcoord
    have hsum := sum_variation_le_crudeH D.α Z
    calc ‖phaseNewtonGenerator D.α N Z
          (fun Z' => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u' Z')‖
        ≤ Tconst * ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel D.α N Z k‖) := hp
      _ ≤ Tconst * crudeH D.α Z := mul_le_mul_of_nonneg_left hsum hT0
  have hder_le : ∀ u' ∈ Set.Icc (0 : ℝ) (signH D.row N),
      ‖deriv (fun r => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n r Z) u'‖ ≤
        ‖velocity (Z start)‖ + 2 * Cmax := by
    intro u' hu'
    have hCmax2 : Cmax ≤ 2 * Cmax :=
      le_mul_of_one_le_left hCmax0 (by norm_num : (1 : ℝ) ≤ 2)
    rcases eq_or_lt_of_le hu'.1 with h0 | hpos
    · have hu0 : u' = 0 := h0.symm
      subst hu0
      have h := m1_norm_deriv_testedPath_zero_le (α := D.α) (T := D.T) (f := D.g)
        (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hfield hT CE hCE0 hCEbound
        D.flow.characteristic hN hs n i j start n Z
      rw [hCmax_eq] at h
      linarith
    · rcases lt_or_eq_of_le hu'.2 with hlt | heq
      · have h := m1_norm_deriv_testedPath_le (α := D.α) (T := D.T) (f := D.g)
          (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hfield hT CE hCE0 hCEbound
          D.flow.characteristic hN hN2 hs n i j start n Z hpos hlt
        rw [hCmax_eq] at h
        linarith
      · have huH : u' = signH D.row N := heq
        subst huH
        have h := m1_norm_deriv_testedPath_H_le (α := D.α) (T := D.T) (f := D.g)
          (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hfield hT CE hCE0 hCEbound
          D.flow.characteristic hN hs n i j start n Z
        rw [hCmax_eq] at h
        exact h
  have htv_le : ∀ u' ∈ Set.Icc (0 : ℝ) (signH D.row N),
      ‖testedVariation D.α D.χ D.row D.flow.Φ n s N i j start n u' Z‖ ≤
        Tconst * crudeH D.α Z + (‖velocity (Z start)‖ + 2 * Cmax) := by
    intro u' hu'
    unfold testedVariation mathcalT
    exact (norm_sub_le _ _).trans (add_le_add (hgen_le u' hu') (hder_le u' hu'))
  have hsum_vel_le : 1 + ∑ l : Fin N, ‖velocity (Z l)‖ ≤ crudeH D.α Z := by
    have hsum := sum_velocity_le_crudeH D.α Z
    have hcr : crudeH D.α Z =
        1 + ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel D.α N Z k‖) := rfl
    have hacc : 0 ≤ ∑ k : Fin N, ‖newtonAccel D.α N Z k‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    have hsplit : ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel D.α N Z k‖) =
        ∑ k : Fin N, ‖velocity (Z k)‖ + ∑ k : Fin N, ‖newtonAccel D.α N Z k‖ :=
      Finset.sum_add_distrib
    linarith
  have hvel_le_crude : ‖velocity (Z start)‖ ≤ crudeH D.α Z := by
    have hsingle := Finset.single_le_sum (f := fun k : Fin N => ‖velocity (Z k)‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ start)
    exact le_trans hsingle (sum_velocity_le_crudeH D.α Z)
  have hts := hTsN i j hij start u hu Z s hs
  have hderW_le : ‖derivWithin
      (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
      (profileTimeInterval D.T) s‖ ≤ Cts * (N : ℝ) ^ Kts * crudeH D.α Z := by
    calc ‖derivWithin
          (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
          (profileTimeInterval D.T) s‖
        ≤ Cts * (N : ℝ) ^ Kts * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := hts
      _ ≤ Cts * (N : ℝ) ^ Kts * crudeH D.α Z :=
          mul_le_mul_of_nonneg_left hsum_vel_le
            (mul_nonneg hCts0 (Real.rpow_nonneg hNpos.le _))
  have hsplit := m1_testedVariationTs_eq_testedVariation_add (α := D.α) (T := D.T)
    (f := D.g) (χ := D.χ) (row := D.row) (Φ := D.flow.Φ) (n := n) (s := s)
    (N := N) (i := i) (j := j) (start := start) n u Z
  have hCmaxH : 2 * Cmax ≤ 2 * Cmax * crudeH D.α Z := by
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * Cmax) hH1c
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hTH : 0 ≤ Tconst * crudeH D.α Z := mul_nonneg hT0 hH0c
  have hCH : 0 ≤ 2 * Cmax * crudeH D.α Z := mul_nonneg (by positivity) hH0c
  have hKH : 0 ≤ Cts * (N : ℝ) ^ Kts * crudeH D.α Z :=
    mul_nonneg (mul_nonneg hCts0 hpow0) hH0c
  calc ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j start n u Z‖
      = ‖testedVariation D.α D.χ D.row D.flow.Φ n s N i j start n u Z +
          derivWithin (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
            (profileTimeInterval D.T) s‖ := by
        rw [hsplit]
    _ ≤ ‖testedVariation D.α D.χ D.row D.flow.Φ n s N i j start n u Z‖ +
          ‖derivWithin (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
            (profileTimeInterval D.T) s‖ := norm_add_le _ _
    _ ≤ (Tconst * crudeH D.α Z + (‖velocity (Z start)‖ + 2 * Cmax)) +
          Cts * (N : ℝ) ^ Kts * crudeH D.α Z :=
        add_le_add (htv_le u hu) hderW_le
    _ ≤ Ctot N * crudeH D.α Z := by
        rw [hCtot_eq]
        nlinarith [hvel_le_crude, hCmaxH, hTH, hCH, hKH, hH0c]
    _ ≤ C * (N : ℝ) ^ K * crudeH D.α Z := by
        refine mul_le_mul_of_nonneg_right hCtot_le hH0c
        -- goal shape: (C * N^K) * H
        -- handled below
        <;> ring_nf

end RieszChaos.ProofsB.CutM1
