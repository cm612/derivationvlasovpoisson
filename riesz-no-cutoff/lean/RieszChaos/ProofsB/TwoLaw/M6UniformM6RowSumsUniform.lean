module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M6Uniform.M6RowSumsUniform
public import RieszChaos.ProofsB.TwoLaw.S10RowControlUniform
public import RieszChaos.ProofsB.TwoLaw.S11M2M2BareInt
public import RieszChaos.ProofsB.TwoLaw.S11M2M2GoodExp
public import RieszChaos.ProofsB.TwoLaw.S11M2M2RowSumsCore

/-! Version for two laws of
`RieszChaos.ProofsB.M6Uniform.M6RowSumsUniform`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11.M2

theorem m6_integral_bareLin_one_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        Integrable (fun Z : Config N =>
            ∑ k ∈ predictionIndexSet i j,
              bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k)
          (productLaw (lawN N) s N) ∧
        (∫ Z : Config N,
            ∑ k ∈ predictionIndexSet i j,
              bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k
          ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) := by
  classical
  obtain ⟨K0, hK00, hK0⟩ :=
    RieszChaos.ProofsB.S10.RowS9.predictionRowSum_J_good_row_uniform_proved_gen
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (C := 1) (by norm_num) hbase hframe hχ hrow hα hd (0 : Fin 2)
  obtain ⟨K1, hK10, hK1⟩ :=
    RieszChaos.ProofsB.S10.RowS9.predictionRowSum_J_good_row_uniform_proved_gen
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (C := 1) (by norm_num) hbase hframe hχ hrow hα hd (1 : Fin 2)
  set Ccrude : ℝ := ((1 + 260 * ((n : ℝ) + C0)) * (260 : ℝ) ^ n + 260 * (260 : ℝ) ^ n)
  have hCcrude0 : 0 ≤ Ccrude := by positivity
  let D : ℝ := ((3 * n + 10 : ℕ) : ℝ)
  have hRowProb := prediction_good_probability_row_uniform_law (T := T) (f := f)
    hα hrow hd hbase hframe hχ D
  have hρ0ev : ∀ᶠ N : ℕ in atTop, 2 * (K0 * predictionTarget row N 0) ≤ 1 := by
    have hE0neg : -predictionA0 row + predictionKappa < 0 := by
      have := predictionKappa_lt_A0 row hrow; linarith
    have h := eventually_const_mul_rpow_le_rpow (C := 2 * K0)
      (p := -predictionA0 row + predictionKappa) (q := 0) (by positivity) hE0neg
    filter_upwards [h] with N hN
    have ht : predictionTarget row N 0 = (N : ℝ) ^ (-predictionA0 row + predictionKappa) := by
      simp [predictionTarget]
    rw [ht]
    have h' : (2 * K0) * (N : ℝ) ^ (-predictionA0 row + predictionKappa) ≤ 1 := by
      simpa using hN
    calc 2 * (K0 * (N : ℝ) ^ (-predictionA0 row + predictionKappa))
        = (2 * K0) * (N : ℝ) ^ (-predictionA0 row + predictionKappa) := by ring
      _ ≤ 1 := h'
  have hHbad : ∀ᶠ N : ℕ in atTop,
      Ccrude * (N : ℝ) ^ (3 * n + 5) * (N : ℝ) ^ (-D) ≤ 1 := by
    have h := eventually_const_mul_rpow_le_rpow (C := Ccrude) (p := (-5 : ℝ)) (q := 0)
      hCcrude0 (by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hEq : Ccrude * (N : ℝ) ^ (3 * n + 5) * (N : ℝ) ^ (-D) =
        Ccrude * (N : ℝ) ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) (3 * n + 5)]
      have hsum : (((3 * n + 5 : ℕ) : ℝ) + (-D)) = (-5 : ℝ) := by
        dsimp [D]; push_cast; ring
      calc Ccrude * (N : ℝ) ^ ((3 * n + 5 : ℕ) : ℝ) * (N : ℝ) ^ (-D)
          = Ccrude * ((N : ℝ) ^ ((3 * n + 5 : ℕ) : ℝ) * (N : ℝ) ^ (-D)) := by ring
        _ = Ccrude * (N : ℝ) ^ (((3 * n + 5 : ℕ) : ℝ) + (-D)) := by
            rw [← Real.rpow_add hNpos]
        _ = Ccrude * (N : ℝ) ^ (-5 : ℝ) := by rw [hsum]
    rw [hEq]
    simpa using hN
  have hE1pos : 0 < predictionA1 row + predictionKappa := by
    have := predictionA1_pos row hrow
    have := predictionKappa_pos
    linarith
  refine ⟨2 + 2 * ((n : ℝ) + C0) * K1, by positivity, ?_⟩
  filter_upwards [hRowProb, hρ0ev, hHbad, eventually_ge_atTop (1 : ℕ)] with
    N hprobN hρ0small hHbadN hN
  intro s hs i j hij
  set I := predictionIndexSet i j
  set h : Config N → ℝ := fun Z =>
    ∑ k ∈ I, bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k
  have hmeas : Measurable h := Finset.measurable_sum _ fun k _ =>
    m2_measurable_bareLin_one flow row s n i j C0 k
  have hnn : ∀ Z, 0 ≤ h Z := by
    intro Z
    refine Finset.sum_nonneg fun k hk => ?_
    exact bareLin_nonneg row flow.Φ s n i j Z hN hrow hC0 (fun q => zero_le_one) hk
  
  have hH : ∀ Z, h Z ≤ Ccrude * (N : ℝ) ^ (3 * n + 5) := by
    intro Z
    have h1 : ∀ k ∈ I, bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k ≤
        (N : ℝ) * m2BareConst row N n C0 := by
      intro k hk
      rw [m2_bareLin_one_eq_sum_basis row flow.Φ s n i j Z C0 k]
      calc ∑ p : Fin N, bareLin row N flow.Φ s n i j Z C0
            (fun q => if q = p then (1 : ℝ) else 0) k
          ≤ ∑ _p : Fin N, m2BareConst row N n C0 :=
            Finset.sum_le_sum fun p _ => bareLin_basis_le_gen hbase hframe hχ hrow hα hd hs hC0 hN Z p hk
        _ = (N : ℝ) * m2BareConst row N n C0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc h Z ≤ ∑ _k ∈ I, ((N : ℝ) * m2BareConst row N n C0) :=
          Finset.sum_le_sum h1
      _ = (I.card : ℝ) * ((N : ℝ) * m2BareConst row N n C0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((N : ℝ) * m2BareConst row N n C0) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (Nat.cast_nonneg N) (m2BareConst_nonneg row hN n hC0))
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
      _ = (N : ℝ) ^ 2 * m2BareConst row N n C0 := by ring
      _ ≤ (N : ℝ) ^ 2 * (((1 + 260 * ((n : ℝ) + C0)) * (260 : ℝ) ^ n) *
            (N : ℝ) ^ (3 * n + 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa [mul_assoc] using m2BareConst_le_poly hrow hN n hC0
      _ = ((1 + 260 * ((n : ℝ) + C0)) * (260 : ℝ) ^ n) * (N : ℝ) ^ (3 * n + 5) := by
          have hpowadd : (N : ℝ) ^ 2 * (N : ℝ) ^ (3 * n + 3) = (N : ℝ) ^ (3 * n + 5) := by
            rw [← pow_add]; congr 1; omega
          rw [← hpowadd]; ring
      _ ≤ Ccrude * (N : ℝ) ^ (3 * n + 5) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg N) _)
          dsimp [Ccrude]
          have hp : 0 ≤ (260 : ℝ) ^ n := by positivity
          nlinarith
  
  have hCg0 : 0 ≤ (N : ℝ) * (1 + 2 * (n : ℝ) * (K1 * predictionTarget row N 1) +
      C0 * (2 * (K1 * predictionTarget row N 1))) := by
    have hTpos : 0 ≤ predictionTarget row N 1 := (predictionTarget_pos row hrow hN 1).le
    have : 0 ≤ K1 * predictionTarget row N 1 := mul_nonneg hK10 hTpos
    positivity
  have hgood_le : ∀ Z, PredictionGoodRow 1 α T f χ row flow s N Z →
      h Z ≤ (N : ℝ) * (1 + 2 * (n : ℝ) * (K1 * predictionTarget row N 1) +
        C0 * (2 * (K1 * predictionTarget row N 1))) := by
    intro Z hZ
    have hrow0 : ∀ q ∈ I,
        predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
          (signB row N) flow.Φ s a b Z) I q ≤ K0 * predictionTarget row N 0 :=
      fun q hq => m2_rowSum_I_le_of_rowGood
        (hK := fun a b hG => by simpa using hK0 N hN a b s hs Z hG)
        hrow hN i j hZ hq
    have hrow1 : ∀ q ∈ I,
        predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
          (signBPrime row N) flow.Φ s a b Z) I q ≤ K1 * predictionTarget row N 1 :=
      fun q hq => m2_rowSum_I_le_of_rowGood_fine
        (hK := fun a b hG => by simpa using hK1 N hN a b s hs Z hG)
        hrow hN i j hZ hq
    have hρ00 : 0 ≤ K0 * predictionTarget row N 0 :=
      mul_nonneg hK00 (predictionTarget_pos row hrow hN 0).le
    have hρ10 : 0 ≤ K1 * predictionTarget row N 1 :=
      mul_nonneg hK10 (predictionTarget_pos row hrow hN 1).le
    have hle1 : ∀ k ∈ I, bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k ≤
        1 + 2 * (n : ℝ) * (K1 * predictionTarget row N 1) +
          C0 * (2 * (K1 * predictionTarget row N 1)) :=
      fun k hk => m2_bareLin_one_le_of_rowbounds row flow.Φ s n i j Z C0 hN hrow hC0
        hρ00 hρ10 hρ0small hrow0 hrow1 hk
    calc h Z ≤ ∑ _k ∈ I, (1 + 2 * (n : ℝ) * (K1 * predictionTarget row N 1) +
          C0 * (2 * (K1 * predictionTarget row N 1))) := Finset.sum_le_sum hle1
      _ = (I.card : ℝ) * (1 + 2 * (n : ℝ) * (K1 * predictionTarget row N 1) +
          C0 * (2 * (K1 * predictionTarget row N 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 + 2 * (n : ℝ) * (K1 * predictionTarget row N 1) +
          C0 * (2 * (K1 * predictionTarget row N 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by
            have hTpos : 0 ≤ predictionTarget row N 1 :=
              (predictionTarget_pos row hrow hN 1).le
            have : 0 ≤ K1 * predictionTarget row N 1 := mul_nonneg hK10 hTpos
            positivity)
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
  have hH0 : 0 ≤ Ccrude * (N : ℝ) ^ (3 * n + 5) :=
    mul_nonneg hCcrude0 (pow_nonneg (Nat.cast_nonneg N) _)
  have hmain := m2_good_bad_integral_le_gen (h := h) hα hbase hframe hχ hrow hs hN
    hmeas hnn hH0 hH hCg0 hgood_le (D := D) (hprobN s hs) hHbadN
  refine ⟨hmain.1, ?_⟩
  exact le_trans hmain.2 (m2_good_bound_bare_le hrow hN hC0 hK10)

theorem m6_integral_tailOne_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hbase : GPack α T f lawN lawD)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        Integrable (fun Z : Config N =>
            ∑ k ∈ predictionIndexSet i j,
              predictionBStar
                (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
                (predictionIndexSet i j)
                (predictionBStarPow
                  (predictionJMatrix row N (signB row N) flow.Φ s Z)
                  (predictionIndexSet i j) (n - 1) (fun _ => (1 : ℝ))) k)
          (productLaw (lawN N) s N) ∧
        (∫ Z : Config N,
            ∑ k ∈ predictionIndexSet i j,
              predictionBStar
                (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
                (predictionIndexSet i j)
                (predictionBStarPow
                  (predictionJMatrix row N (signB row N) flow.Φ s Z)
                  (predictionIndexSet i j) (n - 1) (fun _ => (1 : ℝ))) k
          ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) := by
  classical
  obtain ⟨K0, hK00, hK0⟩ :=
    RieszChaos.ProofsB.S10.RowS9.predictionRowSum_J_good_row_uniform_proved_gen
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (C := 1) (by norm_num) hbase hframe hχ hrow hα hd (0 : Fin 2)
  obtain ⟨K1, hK10, hK1⟩ :=
    RieszChaos.ProofsB.S10.RowS9.predictionRowSum_J_good_row_uniform_proved_gen
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (C := 1) (by norm_num) hbase hframe hχ hrow hα hd (1 : Fin 2)
  set Ccrude : ℝ := 261 * (260 : ℝ) ^ n
  have hCcrude0 : 0 ≤ Ccrude := by positivity
  let D : ℝ := ((3 * n + 10 : ℕ) : ℝ)
  have hRowProb := prediction_good_probability_row_uniform_law (T := T) (f := f)
    hα hrow hd hbase hframe hχ D
  have hρ0ev : ∀ᶠ N : ℕ in atTop, 2 * (K0 * predictionTarget row N 0) ≤ 1 := by
    have hE0neg : -predictionA0 row + predictionKappa < 0 := by
      have := predictionKappa_lt_A0 row hrow; linarith
    have h := eventually_const_mul_rpow_le_rpow (C := 2 * K0)
      (p := -predictionA0 row + predictionKappa) (q := 0) (by positivity) hE0neg
    filter_upwards [h] with N hN
    have ht : predictionTarget row N 0 = (N : ℝ) ^ (-predictionA0 row + predictionKappa) := by
      simp [predictionTarget]
    rw [ht]
    have h' : (2 * K0) * (N : ℝ) ^ (-predictionA0 row + predictionKappa) ≤ 1 := by
      simpa using hN
    calc 2 * (K0 * (N : ℝ) ^ (-predictionA0 row + predictionKappa))
        = (2 * K0) * (N : ℝ) ^ (-predictionA0 row + predictionKappa) := by ring
      _ ≤ 1 := h'
  have hHbad : ∀ᶠ N : ℕ in atTop,
      Ccrude * (N : ℝ) ^ (3 * n + 5) * (N : ℝ) ^ (-D) ≤ 1 := by
    have h := eventually_const_mul_rpow_le_rpow (C := Ccrude) (p := (-5 : ℝ)) (q := 0)
      hCcrude0 (by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hEq : Ccrude * (N : ℝ) ^ (3 * n + 5) * (N : ℝ) ^ (-D) =
        Ccrude * (N : ℝ) ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) (3 * n + 5)]
      have hsum : (((3 * n + 5 : ℕ) : ℝ) + (-D)) = (-5 : ℝ) := by
        dsimp [D]; push_cast; ring
      calc Ccrude * (N : ℝ) ^ ((3 * n + 5 : ℕ) : ℝ) * (N : ℝ) ^ (-D)
          = Ccrude * ((N : ℝ) ^ ((3 * n + 5 : ℕ) : ℝ) * (N : ℝ) ^ (-D)) := by ring
        _ = Ccrude * (N : ℝ) ^ (((3 * n + 5 : ℕ) : ℝ) + (-D)) := by
            rw [← Real.rpow_add hNpos]
        _ = Ccrude * (N : ℝ) ^ (-5 : ℝ) := by rw [hsum]
    rw [hEq]
    simpa using hN
  have hE1pos : 0 < predictionA1 row + predictionKappa := by
    have := predictionA1_pos row hrow
    have := predictionKappa_pos
    linarith
  refine ⟨1 + 2 * K1, by positivity, ?_⟩
  filter_upwards [hRowProb, hρ0ev, hHbad, eventually_ge_atTop (1 : ℕ)] with
    N hprobN hρ0small hHbadN hN
  intro s hs i j hij
  set I := predictionIndexSet i j
  set h : Config N → ℝ := fun Z =>
    ∑ k ∈ I, predictionBStar
      (predictionJMatrix row N (signBPrime row N) flow.Φ s Z) I
      (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z) I
        (n - 1) (fun _ => (1 : ℝ))) k
  have hJ0meas : ∀ a b, Measurable (fun Z : Config N =>
      predictionJMatrix row N (signB row N) flow.Φ s Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1meas : ∀ a b, Measurable (fun Z : Config N =>
      predictionJMatrix row N (signBPrime row N) flow.Φ s Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  have hpowMeas : ∀ q, Measurable (fun Z : Config N =>
      predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z) I
        (n - 1) (fun _ => (1 : ℝ)) q) :=
    m2_measurable_BStarPow (I := I)
      (J := fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z)
      (v := fun _ _ => (1 : ℝ)) hJ0meas (fun _ => measurable_const) (n - 1)
  have hmeas : Measurable h := by
    refine Finset.measurable_sum _ fun k _ => ?_
    exact m2_measurable_BStar (I := I)
      (J := fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
      (v := fun Z q => predictionBStarPow
        (predictionJMatrix row N (signB row N) flow.Φ s Z) I
        (n - 1) (fun _ => (1 : ℝ)) q) hJ1meas hpowMeas k
  have hnn : ∀ Z, 0 ≤ h Z := by
    intro Z
    refine Finset.sum_nonneg fun k hk => ?_
    have hJ0nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ predictionJMatrix row N
        (signB row N) flow.Φ s Z a b := fun a b _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s a b Z
    have hJ1nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ predictionJMatrix row N
        (signBPrime row N) flow.Φ s Z a b := fun a b _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s a b Z
    exact predictionBStar_nonneg hJ1nn
      (fun p hp => predictionBStarPow_nonneg hJ0nn (fun q _ => zero_le_one) (n - 1) p hp) k hk
  
  have hH : ∀ Z, h Z ≤ Ccrude * (N : ℝ) ^ (3 * n + 5) := by
    intro Z
    have h1 : ∀ k ∈ I, predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z) I
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z) I
          (n - 1) (fun _ => (1 : ℝ))) k ≤
        260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) :=
      fun k hk => m2_tailOne_crude_le_gen hbase hframe hχ hrow hα hd hs hN n Z hk
    calc h Z ≤ ∑ _k ∈ I, (260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3)) :=
          Finset.sum_le_sum h1
      _ = (I.card : ℝ) * (260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
      _ = 260 * (260 : ℝ) ^ n * ((N : ℝ) * (N : ℝ) ^ (3 * n + 3)) := by ring
      _ = 260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 4) := by
          have hpow : (N : ℝ) * (N : ℝ) ^ (3 * n + 3) = (N : ℝ) ^ (3 * n + 4) := by
            rw [← pow_succ']
          rw [hpow]
      _ ≤ 260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 5) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine pow_le_pow_right₀ (by exact_mod_cast hN) ?_
          omega
      _ ≤ Ccrude * (N : ℝ) ^ (3 * n + 5) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg N) _)
          dsimp [Ccrude]
          have hp : 0 ≤ (260 : ℝ) ^ n := by positivity
          nlinarith
  
  have hCg0 : 0 ≤ (N : ℝ) * (2 * (K1 * predictionTarget row N 1)) := by
    have hTpos : 0 ≤ predictionTarget row N 1 := (predictionTarget_pos row hrow hN 1).le
    have : 0 ≤ K1 * predictionTarget row N 1 := mul_nonneg hK10 hTpos
    positivity
  have hgood_le : ∀ Z, PredictionGoodRow 1 α T f χ row flow s N Z →
      h Z ≤ (N : ℝ) * (2 * (K1 * predictionTarget row N 1)) := by
    intro Z hZ
    have hrow0 : ∀ q ∈ I,
        predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
          (signB row N) flow.Φ s a b Z) I q ≤ K0 * predictionTarget row N 0 :=
      fun q hq => m2_rowSum_I_le_of_rowGood
        (hK := fun a b hG => by simpa using hK0 N hN a b s hs Z hG)
        hrow hN i j hZ hq
    have hrow1 : ∀ q ∈ I,
        predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
          (signBPrime row N) flow.Φ s a b Z) I q ≤ K1 * predictionTarget row N 1 :=
      fun q hq => m2_rowSum_I_le_of_rowGood_fine
        (hK := fun a b hG => by simpa using hK1 N hN a b s hs Z hG)
        hrow hN i j hZ hq
    have hρ00 : 0 ≤ K0 * predictionTarget row N 0 :=
      mul_nonneg hK00 (predictionTarget_pos row hrow hN 0).le
    have hρ10 : 0 ≤ K1 * predictionTarget row N 1 :=
      mul_nonneg hK10 (predictionTarget_pos row hrow hN 1).le
    have hle1 : ∀ k ∈ I, predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z) I
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z) I
          (n - 1) (fun _ => (1 : ℝ))) k ≤
        2 * (K1 * predictionTarget row N 1) :=
      fun k hk => m2_tailOne_le_of_rowbounds row flow.Φ s n i j Z hN hrow
        hρ00 hρ10 hρ0small hrow0 hrow1 hk
    calc h Z ≤ ∑ _k ∈ I, (2 * (K1 * predictionTarget row N 1)) :=
          Finset.sum_le_sum hle1
      _ = (I.card : ℝ) * (2 * (K1 * predictionTarget row N 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * (K1 * predictionTarget row N 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by
            have hTpos : 0 ≤ predictionTarget row N 1 :=
              (predictionTarget_pos row hrow hN 1).le
            have : 0 ≤ K1 * predictionTarget row N 1 := mul_nonneg hK10 hTpos
            positivity)
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
  have hH0 : 0 ≤ Ccrude * (N : ℝ) ^ (3 * n + 5) :=
    mul_nonneg hCcrude0 (pow_nonneg (Nat.cast_nonneg N) _)
  have hmain := m2_good_bad_integral_le_gen (h := h) hα hbase hframe hχ hrow hs hN
    hmeas hnn hH0 hH hCg0 hgood_le (D := D) (hprobN s hs) hHbadN
  refine ⟨hmain.1, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set E1 : ℝ := predictionA1 row + predictionKappa with hE1def
  have hE1pos' : 0 < E1 := by
    have := predictionA1_pos row hrow
    have := predictionKappa_pos
    dsimp [E1]; linarith
  have hT : predictionTarget row N 1 = (N : ℝ) ^ E1 := by
    simp [predictionTarget, E1]
  have hNpow : (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) =
      (N : ℝ) * (N : ℝ) ^ E1 := by
    rw [show (1 : ℝ) + predictionA1 row + predictionKappa = 1 + E1 by dsimp [E1]; ring]
    rw [Real.rpow_add hNpos, Real.rpow_one]
  have hNbig : (1 : ℝ) ≤ (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) :=
    Real.one_le_rpow hN1 (by linarith)
  have hfin : (N : ℝ) * (2 * (K1 * predictionTarget row N 1)) + 1 ≤
      (1 + 2 * K1) * (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) := by
    rw [hT, hNpow]
    have h1 : (N : ℝ) * (2 * (K1 * (N : ℝ) ^ E1)) + 1 =
        2 * K1 * ((N : ℝ) * (N : ℝ) ^ E1) + 1 := by ring
    rw [h1]
    have h2 : (1 : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ E1 := by
      rw [← hNpow]
      exact Real.one_le_rpow hN1 (by linarith [hE1pos'])
    nlinarith [h2]
  exact le_trans hmain.2 hfin

end RieszChaos.ProofsB.S11M6
