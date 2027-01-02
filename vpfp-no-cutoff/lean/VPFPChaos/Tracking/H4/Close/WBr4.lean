module

public import VPFPChaos.Tracking.H4.Close.WBr3
public import VPFPChaos.Tracking.H4.Close.WLam

/-!
# H4 weight: the uniform bound on the bracket of the regularised weight

From the exact identity of `trkH4w_bracket_eq`, the bracket is bounded by
`(C0² + K + 1) q k` with `K = m²(1+64 lam0 T)²/(4 lam0²)`. The interaction part of the
energy is nonnegative, the time term and the `σ`-term are dominated by the kinetic
`-64 q λ² ∑|v_i|²` gain, and the transport and drift terms are absorbed by Cauchy-Schwarz.

Main declarations: `trkH4w_HkR_ge`, `trkH4w_pair_le`, `trkH4w_bracket_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set InnerProductSpace
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.S2

/-- The energy `𝔥_R` dominates the kinetic part `∑ |v_i|²`, since `g_R ≥ 0`. -/
lemma trkH4w_HkR_ge (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (N : ℕ) (hN : 2 ≤ N)
    {n : ℕ} (z : Fin n → Phase) :
    ∑ i : Fin n, ‖(z i).2‖ ^ 2 ≤ trkH4c_HkR φ N n z := by
  unfold trkH4c_HkR
  have hN' : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then trkH4c_gR φ N ((z i).1 - (z j).1) else 0) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact trkH4w_gR_nonneg hφ hN _
    · exact le_refl _
  nlinarith [mul_nonneg hN' hnn]

/-- Per-particle bound: transport plus drift is at most `2 q λ² |v_i|² + q (m²/(4λ²) + C0²)`. -/
lemma trkH4w_pair_le (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (m : ℝ) (hm : 0 ≤ m)
    (N : ℕ) (hN : 2 ≤ N) (q : ℕ) (hq : 1 ≤ q) (T C0 : ℝ) (E : ℝ → Pos → Pos)
    (lam0 s : ℝ) (hlam : 0 < trkH4c_lamExt lam0 s)
    (hE : ∀ x : Pos, ‖E (trkS2_clamp 0 T s) x‖ ≤ C0) {n : ℕ} (z : Fin n → Phase) (i : Fin n) :
    inner ℝ (z i).2 (gradient (fun x : Pos =>
          trkH4_Wcal m q n (Function.update z i (x, (z i).2))) (z i).1)
          / trkH4_Wcal m q n z
      + 2 * ((q : ℝ) * trkH4c_lamExt lam0 s)
          * inner ℝ (E (trkS2_clamp 0 T s) (z i).1) (z i).2
    ≤ 2 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
      + (q : ℝ) * (m ^ 2 / (4 * (trkH4c_lamExt lam0 s) ^ 2) + C0 ^ 2) := by
  set L := trkH4c_lamExt lam0 s with hLdef
  set t := ‖(z i).2‖ with htdef
  have ht0 : 0 ≤ t := norm_nonneg _
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have htrans := trkH4_Wcal_x_transport_bound hm hq z i (z i).2
  have hT1 := le_trans (le_abs_self _) htrans
  have hE2 : inner ℝ (E (trkS2_clamp 0 T s) (z i).1) (z i).2 ≤ C0 * t :=
    le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hE _) ht0)
  -- m t ≤ L² t² + m²/(4 L²)
  have hmt : m * t ≤ L ^ 2 * t ^ 2 + m ^ 2 / (4 * L ^ 2) := by
    have hL0 : L ≠ 0 := hlam.ne'
    have key : L ^ 2 * t ^ 2 + m ^ 2 / (4 * L ^ 2) - m * t = (L * t - m / (2 * L)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (L * t - m / (2 * L))]
  -- the transport term, with m (q-1) ≤ m q
  have hA : m * ((q : ℝ) - 1) * t ≤ (q : ℝ) * (L ^ 2 * t ^ 2 + m ^ 2 / (4 * L ^ 2)) := by
    have h1 : m * ((q : ℝ) - 1) * t ≤ m * (q : ℝ) * t := by
      nlinarith [mul_nonneg hm ht0]
    nlinarith [mul_le_mul_of_nonneg_left hmt hq0]
  -- the drift term, 2 L C0 t ≤ L² t² + C0²
  have hB : 2 * ((q : ℝ) * L) * inner ℝ (E (trkS2_clamp 0 T s) (z i).1) (z i).2
      ≤ (q : ℝ) * (L ^ 2 * t ^ 2 + C0 ^ 2) := by
    have hpos : 0 ≤ 2 * ((q : ℝ) * L) := by
      have := hlam.le
      positivity
    have h2 : 2 * ((q : ℝ) * L) * inner ℝ (E (trkS2_clamp 0 T s) (z i).1) (z i).2
        ≤ 2 * ((q : ℝ) * L) * (C0 * t) := mul_le_mul_of_nonneg_left hE2 hpos
    have h3 : 2 * L * (C0 * t) ≤ L ^ 2 * t ^ 2 + C0 ^ 2 := by
      nlinarith [sq_nonneg (L * t - C0)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hq0]
  nlinarith [hT1, hA, hB]

/-- Uniform bound of the bracket of the regularised weight. -/
lemma trkH4w_bracket_le (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (m : ℝ) (hm : 3 < m)
    (T C0 lam0 : ℝ) (hT : 0 < T) (hC0 : 0 ≤ C0) (hl : 0 < lam0)
    (N : ℕ) (hN : 2 ≤ N) (E : ℝ → Pos → Pos)
    (hE : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖E s x‖ ≤ C0)
    (q : ℕ) (hq3 : 3 ≤ q) {n : ℕ} (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (z : Fin n → Phase) :
    trkH4c_bracket q ν (trkH4c_driftR φ N T E n) (trkH4c_wR φ m N q n lam0) s z
      ≤ (C0 ^ 2 + m ^ 2 * (1 + 64 * lam0 * T) ^ 2 / (4 * lam0 ^ 2) + 1) * (q : ℝ) * (n : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hq1 : 1 ≤ q := by omega
  have hm0 : 0 ≤ m := by linarith
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hD : 0 < 1 + 64 * lam0 * T := by
    have := mul_pos hl hT
    linarith
  have hlamGE : lam0 / (1 + 64 * lam0 * T) ≤ trkH4c_lamExt lam0 s :=
    trkH4w_lam_ge hl hT hs0 hsT
  have hLpos : 0 < trkH4c_lamExt lam0 s := lt_of_lt_of_le (div_pos hl hD) hlamGE
  set L := trkH4c_lamExt lam0 s with hLdef
  set K : ℝ := m ^ 2 * (1 + 64 * lam0 * T) ^ 2 / (4 * lam0 ^ 2) with hKdef
  have hE' : ∀ x : Pos, ‖E (trkS2_clamp 0 T s) x‖ ≤ C0 :=
    fun x => hE _ (trkS2_clamp_mem hT.le s) x
  -- the bound on the mass-like term M = m²/(4 L²) by K
  have hMK : m ^ 2 / (4 * L ^ 2) ≤ K := by
    have hu : 1 / L ≤ (1 + 64 * lam0 * T) / lam0 := by
      rw [div_le_div_iff₀ hLpos hl]
      have := (div_le_iff₀ hD).mp hlamGE
      nlinarith
    have hM : m ^ 2 / (4 * L ^ 2) = (m ^ 2 / 4) * (1 / L) ^ 2 := by
      field_simp
    have hK' : K = (m ^ 2 / 4) * ((1 + 64 * lam0 * T) / lam0) ^ 2 := by
      rw [hKdef]
      field_simp
    rw [hM, hK']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hu 2
  -- the identity
  rw [trkH4w_bracket_eq φ hφ m N hN q hq0 lam0 hl T ν E hs0 z]
  have hS0 : 0 ≤ ∑ i : Fin n, ‖(z i).2‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hHk := trkH4w_HkR_ge φ hφ N hN z
  -- time term
  have hTime : (q : ℝ) * (-64 * (trkH4c_lamExt lam0 s) ^ 2 * trkH4c_HkR φ N n z)
      ≤ (q : ℝ) * (-64 * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hHk
      (by positivity : (0 : ℝ) ≤ 64 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2)]
  -- transport and drift
  have hPair : ∑ i : Fin n, (inner ℝ (z i).2 (gradient (fun x : Pos =>
          trkH4_Wcal m q n (Function.update z i (x, (z i).2))) (z i).1)
          / trkH4_Wcal m q n z
        + 2 * ((q : ℝ) * trkH4c_lamExt lam0 s)
            * inner ℝ (E (trkS2_clamp 0 T s) (z i).1) (z i).2)
      ≤ ∑ i : Fin n, (2 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
          + (q : ℝ) * (m ^ 2 / (4 * (trkH4c_lamExt lam0 s) ^ 2) + C0 ^ 2)) :=
    Finset.sum_le_sum fun i _ =>
      trkH4w_pair_le φ hφ m hm0 N hN q hq1 T C0 E lam0 s hLpos hE' z i
  have hPair' : ∑ i : Fin n, (2 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
          + (q : ℝ) * (m ^ 2 / (4 * (trkH4c_lamExt lam0 s) ^ 2) + C0 ^ 2))
      = 2 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2
        + (n : ℝ) * ((q : ℝ) * (m ^ 2 / (4 * (trkH4c_lamExt lam0 s) ^ 2) + C0 ^ 2)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  -- σ-term
  have hc : 0 ≤ 6 * ((q : ℝ) - 2) * trkH4c_lamExt lam0 s := by
    have : (0 : ℝ) ≤ (q : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    positivity
  have hσA : ∑ i : Fin n, (4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
        - 6 * ((q : ℝ) - 2) * trkH4c_lamExt lam0 s)
      ≤ 4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by linarith [hc]
  have hσ : ν * ∑ i : Fin n, (4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
        - 6 * ((q : ℝ) - 2) * trkH4c_lamExt lam0 s)
      ≤ 4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2 := by
    have hnn : 0 ≤ 4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2 :=
      mul_nonneg (by positivity) hS0
    calc ν * ∑ i : Fin n, (4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
            - 6 * ((q : ℝ) - 2) * trkH4c_lamExt lam0 s)
        ≤ ν * (4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hσA hν0.le
      _ ≤ 4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2 :=
          mul_le_of_le_one_left hnn hν1
  -- kinetic term
  have hKin : 1 / (2 * (q : ℝ)) * ∑ i : Fin n, (2 * ((q : ℝ) * trkH4c_lamExt lam0 s)) ^ 2
            * ‖(z i).2‖ ^ 2
      = 2 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2 := by
    rw [← Finset.mul_sum]
    field_simp
  -- combine
  have hqn : 0 ≤ (q : ℝ) * (n : ℝ) := by positivity
  have hM' : (n : ℝ) * ((q : ℝ) * (m ^ 2 / (4 * (trkH4c_lamExt lam0 s) ^ 2) + C0 ^ 2))
      ≤ (n : ℝ) * ((q : ℝ) * (K + C0 ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hMK]
  have hfin : (n : ℝ) * ((q : ℝ) * (K + C0 ^ 2)) ≤ (C0 ^ 2 + K + 1) * (q : ℝ) * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (by linarith : K + C0 ^ 2 ≤ C0 ^ 2 + K + 1) hqn
    nlinarith [h]
  have hneg : 0 ≤ (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ∑ i : Fin n, ‖(z i).2‖ ^ 2 :=
    mul_nonneg (by positivity) hS0
  nlinarith [hTime, hPair, hPair', hσ, hKin, hM', hfin, hneg]

end VPFPChaos.Tracking.H4.Close
