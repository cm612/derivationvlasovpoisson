module

public import RieszChaos.ProofsB.S11.GoodComplement.Crude7
public import RieszChaos.ProofsB.S11.GoodComplement.Poly

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma signBPrime_rpow_neg_one_add {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    (signBPrime row N) ^ (-(1 + α)) =
      (N : ℝ) ^ ((row.bPrime : ℝ) * (1 + α)) := by
  unfold signBPrime lengthScale
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [← Real.rpow_mul hN0]
  congr 1
  ring

lemma signB_rpow_neg {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    (signB row N) ^ (-α) = (N : ℝ) ^ ((row.b : ℝ) * α) := by
  unfold signB lengthScale
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [← Real.rpow_mul hN0]
  congr 1
  ring

lemma signA_rpow_neg {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (d : ℝ) :
    (signA row N) ^ (-d) = (N : ℝ) ^ ((row.a : ℝ) * d) := by
  unfold signA lengthScale
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [← Real.rpow_mul hN0]
  congr 1
  ring

lemma inv_signW_eq {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) :
    (signW row N)⁻¹ = (N : ℝ) ^ (row.w : ℝ) := by
  unfold signW lengthScale
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  rw [Real.rpow_neg hNpos.le]
  simp

lemma qLipConst_rpow_eq {α : ℝ} {row : ScalesRow} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {N : ℕ} (hN : 1 ≤ N) :
    qLipConst α row χ hχ N =
      2 * qMasterConst α row χ hχ * (N : ℝ) ^ ((row.bPrime : ℝ) * (1 + α)) := by
  unfold qLipConst
  rw [signBPrime_rpow_neg_one_add hN α]

lemma qLipConst_poly (α : ℝ) {row : ScalesRow} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    PolyBounded (fun N : ℕ => qLipConst α row χ hχ N) := by
  let C : ℝ := 2 * qMasterConst α row χ hχ
  let K : ℝ := (row.bPrime : ℝ) * (1 + α)
  have hpow : PolyBounded (fun N : ℕ => (N : ℝ) ^ K) := PolyBounded.rpow K
  have h := (PolyBounded.const C).mul hpow
  refine PolyBounded.of_bound h ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hCnn : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (qMasterConst_nonneg α row χ hχ)
  have hpow_nn : 0 ≤ (N : ℝ) ^ K := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [qLipConst_rpow_eq hχ hN]
  try rfl

lemma bgLip_le_exp {Lq M : ℝ} (hLq0 : 0 ≤ Lq) (hM0 : 0 ≤ M) :
    ∀ t : ℕ, bgLip Lq M t ≤ max M 1 * (3 + 2 * Lq) ^ t := by
  intro t
  induction t with
  | zero =>
    have h1 : max M 1 * (3 + 2 * Lq) ^ 0 = max M 1 := by rw [pow_zero, mul_one]
    rw [h1]
    unfold bgLip
    exact le_max_left _ _
  | succ t ih =>
    unfold bgLip
    have hC1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
    have hC0 : 0 ≤ max M 1 := le_trans zero_le_one hC1
    have hbase : 1 ≤ 3 + 2 * Lq := by linarith
    have hpow1 : 1 ≤ (3 + 2 * Lq) ^ t := one_le_pow₀ hbase
    have hpowpos : 0 ≤ (3 + 2 * Lq) ^ t := le_trans zero_le_one hpow1
    have hleft : M ≤ max M 1 * (3 + 2 * Lq) ^ (t + 1) := by
      rw [pow_succ]
      calc M ≤ max M 1 := le_max_left _ _
        _ = max M 1 * 1 := (mul_one _).symm
        _ ≤ max M 1 * ((3 + 2 * Lq) ^ t * (3 + 2 * Lq)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0
            have h1 : 1 * 1 ≤ (3 + 2 * Lq) ^ t * (3 + 2 * Lq) :=
              mul_le_mul hpow1 hbase zero_le_one (by positivity)
            simpa using h1
    have hright : 2 + 2 * Lq * bgLip Lq M t ≤ max M 1 * (3 + 2 * Lq) ^ (t + 1) := by
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 2 * Lq)
      have hstep : 2 + 2 * Lq * bgLip Lq M t ≤
          2 + (2 * Lq) * (max M 1 * (3 + 2 * Lq) ^ t) := by linarith
      have hterm : (2 * Lq) * (max M 1 * (3 + 2 * Lq) ^ t) =
          max M 1 * ((3 + 2 * Lq) ^ t * (3 + 2 * Lq)) -
            max M 1 * ((3 + 2 * Lq) ^ t * 3) := by ring
      have hthree : 3 * (max M 1 * (3 + 2 * Lq) ^ t) =
          max M 1 * ((3 + 2 * Lq) ^ t * 3) := by ring
      have hge3 : 3 ≤ 3 * (max M 1 * (3 + 2 * Lq) ^ t) := by
        have : 1 ≤ max M 1 * (3 + 2 * Lq) ^ t := by
          calc (1 : ℝ) = 1 * 1 := (one_mul _).symm
            _ ≤ max M 1 * (3 + 2 * Lq) ^ t := mul_le_mul hC1 hpow1 zero_le_one hC0
        nlinarith
      calc 2 + 2 * Lq * bgLip Lq M t
          ≤ 2 + (2 * Lq) * (max M 1 * (3 + 2 * Lq) ^ t) := hstep
        _ = max M 1 * (3 + 2 * Lq) ^ (t + 1) - (3 * (max M 1 * (3 + 2 * Lq) ^ t) - 2) := by
            rw [pow_succ]; ring
        _ ≤ max M 1 * (3 + 2 * Lq) ^ (t + 1) := by linarith
    exact max_le hleft hright

lemma bgAdj_le_exp {Lq B M : ℝ} (hLq0 : 0 ≤ Lq) (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) :
    ∀ t : ℕ, bgAdj Lq B M t ≤
      max (max M (2 + Lq * B)) 1 * (2 + Lq) ^ t := by
  intro t
  induction t with
  | zero =>
    unfold bgAdj
    have h1 : max (max M (2 + Lq * B)) 1 * (2 + Lq) ^ 0 =
        max (max M (2 + Lq * B)) 1 := by rw [pow_zero, mul_one]
    rw [h1]
    exact le_trans (le_max_left M _) (le_max_left _ _)
  | succ t ih =>
    unfold bgAdj
    let C := max (max M (2 + Lq * B)) 1
    have hC1 : (1 : ℝ) ≤ C := le_max_right _ _
    have hC0 : 0 ≤ C := le_trans zero_le_one hC1
    have hbase : 1 ≤ 2 + Lq := by linarith
    have hpow1 : 1 ≤ (2 + Lq) ^ t := one_le_pow₀ hbase
    have hpowpos : 0 ≤ (2 + Lq) ^ t := le_trans zero_le_one hpow1
    have hMB : 2 + Lq * B ≤ C := le_trans (le_max_right M _) (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left ih hLq0
    have hstep : 2 + Lq * (bgAdj Lq B M t + B) ≤
        C + Lq * (C * (2 + Lq) ^ t) := by
      have h1 : Lq * (bgAdj Lq B M t + B) = Lq * bgAdj Lq B M t + Lq * B := by ring
      have h2 : Lq * bgAdj Lq B M t ≤ Lq * (C * (2 + Lq) ^ t) := hmul
      linarith
    have hfinal : C + Lq * (C * (2 + Lq) ^ t) ≤ C * (2 + Lq) ^ (t + 1) := by
      have hineq : 1 + Lq * (2 + Lq) ^ t ≤ (2 + Lq) ^ t * (2 + Lq) := by
        have h2 : 1 ≤ 2 * (2 + Lq) ^ t := by nlinarith
        nlinarith
      calc C + Lq * (C * (2 + Lq) ^ t)
          = C * (1 + Lq * (2 + Lq) ^ t) := by ring
        _ ≤ C * ((2 + Lq) ^ t * (2 + Lq)) := mul_le_mul_of_nonneg_left hineq hC0
        _ = C * (2 + Lq) ^ (t + 1) := by rw [pow_succ]
    calc 2 + Lq * (bgAdj Lq B M t + B) ≤ C + Lq * (C * (2 + Lq) ^ t) := hstep
      _ ≤ C * (2 + Lq) ^ (t + 1) := hfinal


lemma PolyBounded.bgLip_seq (α : ℝ) {row : ScalesRow} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (M : ℝ) (hM0 : 0 ≤ M) (n : ℕ) :
    PolyBounded (fun N : ℕ => bgLip (qLipConst α row χ hχ N) M n) := by
  have hLq := qLipConst_poly α (row := row) hχ
  have hbase : PolyBounded (fun N : ℕ => 3 + 2 * qLipConst α row χ hχ N) :=
    (PolyBounded.const 3).add (hLq.const_mul 2)
  have hpow : PolyBounded (fun N : ℕ => (3 + 2 * qLipConst α row χ hχ N) ^ n) :=
    hbase.pow n
  have h := hpow.const_mul (max M 1)
  refine PolyBounded.of_bound h ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hLq0 := qLipConst_nonneg (α := α) (row := row) (χ := χ) hχ N
  have hC0 : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right _ _)
  have hbase_nn : 0 ≤ 3 + 2 * qLipConst α row χ hχ N := by linarith
  have hpow_nn : 0 ≤ (3 + 2 * qLipConst α row χ hχ N) ^ n := pow_nonneg hbase_nn n
  rw [abs_of_nonneg (bgLip_nonneg hLq0 hM0 n),
    abs_of_nonneg (mul_nonneg hC0 hpow_nn)]
  exact bgLip_le_exp hLq0 hM0 n

lemma PolyBounded.bgAdj_seq (α : ℝ) {row : ScalesRow} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (M : ℝ) (hM0 : 0 ≤ M) (n : ℕ) :
    PolyBounded (fun N : ℕ =>
      bgAdj (qLipConst α row χ hχ N)
        (bgLip (qLipConst α row χ hχ N) M n) M n) := by
  have hLq := qLipConst_poly α (row := row) hχ
  have hB := PolyBounded.bgLip_seq α (row := row) hχ M hM0 n
  have hprod : PolyBounded (fun N : ℕ =>
      qLipConst α row χ hχ N * bgLip (qLipConst α row χ hχ N) M n) := hLq.mul hB
  have hC : PolyBounded (fun N : ℕ =>
      3 + M + qLipConst α row χ hχ N * bgLip (qLipConst α row χ hχ N) M n) :=
    ((PolyBounded.const 3).add (PolyBounded.const M)).add hprod
  have hbase : PolyBounded (fun N : ℕ => 2 + qLipConst α row χ hχ N) :=
    (PolyBounded.const 2).add hLq
  have hpow : PolyBounded (fun N : ℕ => (2 + qLipConst α row χ hχ N) ^ n) :=
    hbase.pow n
  have hR := hC.mul hpow
  refine PolyBounded.of_bound hR ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hLq0 := qLipConst_nonneg (α := α) (row := row) (χ := χ) hχ N
  have hB0 := bgLip_nonneg hLq0 hM0 n
  have hCmax0 : 0 ≤ max (max M (2 + qLipConst α row χ hχ N *
      bgLip (qLipConst α row χ hχ N) M n)) 1 :=
    le_trans zero_le_one (le_max_right _ _)
  have hbase_nn : 0 ≤ 2 + qLipConst α row χ hχ N := by linarith
  have hpow_nn : 0 ≤ (2 + qLipConst α row χ hχ N) ^ n := pow_nonneg hbase_nn n
  have hnn : 0 ≤ bgAdj (qLipConst α row χ hχ N)
      (bgLip (qLipConst α row χ hχ N) M n) M n :=
    bgAdj_nonneg hLq0 hB0 hM0 n
  have hCbound : max (max M (2 + qLipConst α row χ hχ N *
        bgLip (qLipConst α row χ hχ N) M n)) 1 ≤
      3 + M + qLipConst α row χ hχ N * bgLip (qLipConst α row χ hχ N) M n := by
    have hprod_nn : 0 ≤ qLipConst α row χ hχ N *
        bgLip (qLipConst α row χ hχ N) M n := mul_nonneg hLq0 hB0
    have h2 : 2 + qLipConst α row χ hχ N * bgLip (qLipConst α row χ hχ N) M n ≤
        3 + M + qLipConst α row χ hχ N * bgLip (qLipConst α row χ hχ N) M n := by
      linarith
    exact max_le (max_le (by linarith) h2) (by linarith)
  rw [abs_of_nonneg hnn,
    abs_of_nonneg (mul_nonneg (by positivity) hpow_nn)]
  exact (bgAdj_le_exp hLq0 hB0 hM0 n).trans
    (mul_le_mul_of_nonneg_right hCbound hpow_nn)

lemma qValBound_rpow_eq {α : ℝ} {row : ScalesRow} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) {N : ℕ} (hN : 1 ≤ N) :
    qValBound α hα hχ row N =
      qValConst α hα hχ * (N : ℝ) ^ ((row.b : ℝ) * α) := by
  unfold qValBound
  rw [signB_rpow_neg hN α]

lemma qValBound_poly (α : ℝ) {row : ScalesRow} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) :
    PolyBounded (fun N : ℕ => qValBound α hα hχ row N) := by
  have hpow : PolyBounded (fun N : ℕ => (N : ℝ) ^ ((row.b : ℝ) * α)) :=
    PolyBounded.rpow _
  have h := hpow.const_mul (qValConst α hα hχ)
  refine PolyBounded.of_bound h ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hC0 := qValConst_nonneg α hα hχ
  have hpow_nn : 0 ≤ (N : ℝ) ^ ((row.b : ℝ) * α) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [qValBound_rpow_eq hα hχ hN, abs_of_nonneg (mul_nonneg hC0 hpow_nn)]

end RieszChaos.ProofsB.S11
