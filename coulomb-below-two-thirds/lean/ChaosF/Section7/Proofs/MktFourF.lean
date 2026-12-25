module

public import ChaosF.Section7.Proofs.MktFourE
public import ChaosF.Section7.Proofs.TclDeg

/-! # Job MKt, last part of `mkt_fourth`: the half sums and the constants

`mkt_half_le`: a weighted sum of quadruples over the classes, each class costing at most `B`, is at most
`card ι · B` (step (2) with `mkt_weighted_quad`).
`mkt_budget`: the logarithms and constants of the classes are absorbed in `Λ₁ = C log^m` (as in `MksEdge`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- A weighted sum of the quadruples over the classes: if each class costs at most `B` (after the factor
`κ`), the whole sum is at most `card ι · B`. -/
theorem mkt_half_le {ι : Type*} [Fintype ι] {N : ℕ} (S S₀ : Finset (Fin N)) (p m : Fin N → Fin N → Prop)
    (E : Finset ι) (c : ι → Fin N → Fin N → Fin N → Fin N → Prop)
    (w : Fin N → Fin N → Fin N → Fin N → ℝ) (W : ι → ℝ) (κ B : ℝ) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hW : ∀ e ∈ E, 0 ≤ W e) (hw : ∀ i j k l, 0 ≤ w i j k l)
    (hcov : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S₀, j ≠ i → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l ≠ k →
      p i j → m i k → 0 < w i j k l → ∃ e ∈ E, c e i j k l ∧ w i j k l ≤ W e)
    (hcls : ∀ e ∈ E, κ * (W e * ((mkt_quad S S₀ p m (c e)).card : ℝ)) ≤ B) :
    κ * (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, w i j k l else 0) ≤ (Fintype.card ι : ℝ) * B := by
  have h1 := mkt_weighted_quad S S₀ p m E c w W hW hw hcov
  calc κ * (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, w i j k l else 0)
      ≤ κ * ∑ e ∈ E, W e * ((mkt_quad S S₀ p m (c e)).card : ℝ) := mul_le_mul_of_nonneg_left h1 hκ
    _ = ∑ e ∈ E, κ * (W e * ((mkt_quad S S₀ p m (c e)).card : ℝ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ e ∈ E, B := Finset.sum_le_sum hcls
    _ = (E.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ E) hB

/-- The constants of the classes: `2 · 98 L² · 4·131072 · C L⁴ D (N τ z' f') √` with `D ≤ 4 (C₀+Cl'+2)³ L^{3M}`
and `z' ≤ 2ρ` is at most `(C_H) L^{m_H} · (N τ ρ f' √)` for `C_H = 10⁹ C (C₀+Cl'+2)³ + (2+Cl') C + 1`. -/
theorem mkt_budget (L Cq C₀ Cl' Dn N τ z' ρ fp sq Lhs B : ℝ) (M mH : ℕ) (hL : 1 ≤ L) (hCq : 0 ≤ Cq)
    (hC₀ : 0 ≤ C₀) (hCl : 0 ≤ Cl') (hM : 6 + 3 * M ≤ mH) (_hDn0 : 0 ≤ Dn)
    (hDn : Dn ≤ 4 * (C₀ + Cl' + 2) ^ 3 * L ^ (3 * M)) (hN : 0 ≤ N) (hτ : 0 ≤ τ) (hz : 0 ≤ z')
    (hzρ : z' ≤ 2 * ρ) (hfp : 0 ≤ fp) (hsq : 0 ≤ sq)
    (hB : B = 4 * (131072 * (Cq * L ^ 4 * Dn) * ((N * τ * z' * fp) * sq)))
    (hLhs : Lhs ≤ 2 * (98 * L ^ 2) * B) :
    Lhs ≤ (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 + (2 + Cl') * Cq + 1) * L ^ mH * (N * τ * ρ * fp * sq) := by
  subst hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hY : 0 ≤ Cq * (C₀ + Cl' + 2) ^ 3 := mul_nonneg hCq (by positivity)
  set P := N * τ * ρ * fp * sq with hP
  have hP0 : 0 ≤ P := by
    rw [hP]
    have hρ : 0 ≤ ρ := by
      have h1 : 0 ≤ 2 * ρ := hz.trans hzρ
      linarith
    positivity
  -- the factor `z'` by `2ρ`
  have hz' : (N * τ * z' * fp) * sq ≤ 2 * P := by
    have hQ : 0 ≤ N * τ * fp * sq := by positivity
    calc (N * τ * z' * fp) * sq = (N * τ * fp * sq) * z' := by ring
      _ ≤ (N * τ * fp * sq) * (2 * ρ) := mul_le_mul_of_nonneg_left hzρ hQ
      _ = 2 * P := by rw [hP]; ring
  -- the powers of the logarithm
  have hLp : L ^ (6 + 3 * M) ≤ L ^ mH := pow_le_pow_right₀ hL hM
  have hD : Cq * L ^ 4 * Dn ≤ Cq * L ^ 4 * (4 * (C₀ + Cl' + 2) ^ 3 * L ^ (3 * M)) :=
    mul_le_mul_of_nonneg_left hDn (by positivity)
  have hA : Lhs ≤ 2 * (98 * L ^ 2) * (4 * (131072 * (Cq * L ^ 4 * (4 * (C₀ + Cl' + 2) ^ 3 * L ^ (3 * M)))
      * (2 * P))) := by
    refine hLhs.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left hD (by norm_num)
    · exact hz'
  have hE : 2 * (98 * L ^ 2) * (4 * (131072 * (Cq * L ^ 4 * (4 * (C₀ + Cl' + 2) ^ 3 * L ^ (3 * M)))
      * (2 * P))) = 822083584 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ (6 + 3 * M) * P := by
    rw [pow_add]; ring
  have hK : 822083584 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ (6 + 3 * M) ≤
      (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 + (2 + Cl') * Cq + 1) * L ^ mH := by
    have h1 : 822083584 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ (6 + 3 * M) ≤
        (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3) * L ^ mH := by
      have e : 10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 = 10 ^ 9 * (Cq * (C₀ + Cl' + 2) ^ 3) := by ring
      rw [e]
      have hpow : 0 ≤ L ^ (6 + 3 * M) := by positivity
      calc 822083584 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ (6 + 3 * M)
          ≤ 10 ^ 9 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ (6 + 3 * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hY) hpow
        _ ≤ 10 ^ 9 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ mH :=
            mul_le_mul_of_nonneg_left hLp (by positivity)
    have h2 : (0 : ℝ) ≤ (2 + Cl') * Cq + 1 := by positivity
    have h3 : 0 ≤ L ^ mH := by positivity
    calc 822083584 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ (6 + 3 * M)
        ≤ (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3) * L ^ mH := h1
      _ ≤ (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 + (2 + Cl') * Cq + 1) * L ^ mH := by
          apply mul_le_mul_of_nonneg_right _ h3
          linarith
  calc Lhs ≤ 2 * (98 * L ^ 2) * (4 * (131072 * (Cq * L ^ 4 * (4 * (C₀ + Cl' + 2) ^ 3 * L ^ (3 * M)))
      * (2 * P))) := hA
    _ = 822083584 * (Cq * (C₀ + Cl' + 2) ^ 3) * L ^ (6 + 3 * M) * P := hE
    _ ≤ (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 + (2 + Cl') * Cq + 1) * L ^ mH * P :=
        mul_le_mul_of_nonneg_right hK hP0
    _ = (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 + (2 + Cl') * Cq + 1) * L ^ mH * (N * τ * ρ * fp * sq) := by
        rw [hP]

/-- The degree bound `4 (x + y + 2)³` with `x = C₀ L^{m₀}`, `y = Cl' L^{ml}` in powers of `L^M`. -/
theorem mkt_D_pow (L C₀ Cl' : ℝ) (m₀ ml M : ℕ) (hL : 1 ≤ L) (hC₀ : 0 ≤ C₀) (hCl : 0 ≤ Cl')
    (hm₀ : m₀ ≤ M) (hml : ml ≤ M) :
    4 * (C₀ * L ^ m₀ + Cl' * L ^ ml + 2) ^ 3 ≤ 4 * (C₀ + Cl' + 2) ^ 3 * L ^ (3 * M) := by
  have h1 : L ^ m₀ ≤ L ^ M := pow_le_pow_right₀ hL hm₀
  have h2 : L ^ ml ≤ L ^ M := pow_le_pow_right₀ hL hml
  have h3 : 1 ≤ L ^ M := one_le_pow₀ hL
  have hx : C₀ * L ^ m₀ + Cl' * L ^ ml + 2 ≤ (C₀ + Cl' + 2) * L ^ M := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hC₀, mul_le_mul_of_nonneg_left h2 hCl]
  have hx0 : 0 ≤ C₀ * L ^ m₀ + Cl' * L ^ ml + 2 := by
    have : 0 ≤ L ^ m₀ := pow_nonneg (zero_le_one.trans hL) _
    have : 0 ≤ L ^ ml := pow_nonneg (zero_le_one.trans hL) _
    have := mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans hL) m₀)
    have := mul_nonneg hCl (pow_nonneg (zero_le_one.trans hL) ml)
    linarith
  have h4 := pow_le_pow_left₀ hx0 hx 3
  have e : ((C₀ + Cl' + 2) * L ^ M) ^ 3 = (C₀ + Cl' + 2) ^ 3 * L ^ (3 * M) := by
    rw [mul_pow, ← pow_mul, mul_comm M 3]
  rw [e] at h4
  linarith

end ChaosF.Proofs
