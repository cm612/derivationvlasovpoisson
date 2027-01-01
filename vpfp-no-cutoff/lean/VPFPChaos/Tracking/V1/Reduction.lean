module

public import VPFPChaos.Tracking.Interface.V1

/-!
# V1 deterministic reductions and assembly helpers

This file collects deterministic reductions for the V1 interface (`trkV1Shell`,
`trkV1Cost`):
* `trkV1_exists_shell_neighbor`: `L_h(x) > 0` exhibits a particle in the shell;
* `trkV1_Lh_le`: for `h > 0` and `n ≤ N`, `L_h(x) ≤ h⁻²` (the elementary bound
  behind the shell estimate);
* `trkV1_cost_assembly`: the `eq:cost` inequality follows from separate bounds on
  `Q(𝒜)` and `E_Q U`;
* `trkV1_delta_eq_zero_of_not_lt_tau` and `trkV1_deltaBath_eq_zero_of_not_lt_tau`:
  the drift changes vanish after the stopping time.
These are reductions and deterministic bookkeeping; they do not claim `trkV1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.V1

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- If `L_h(x) > 0`, some particle lies in the annulus `h ≤ |x - X_j| < 2h`. -/
lemma trkV1_exists_shell_neighbor {N n : ℕ} {z : Config n} {h : ℝ} {x : Pos}
    (hpos : 0 < trkV1_Lh N z h x) :
    ∃ j : Fin n, h ≤ ‖x - (z j).1‖ ∧ ‖x - (z j).1‖ < 2 * h := by
  unfold trkV1_Lh at hpos
  by_contra hcon
  push_neg at hcon
  have hzero : (∑ j : Fin n,
      if h ≤ ‖x - (z j).1‖ ∧ ‖x - (z j).1‖ < 2 * h then
        ENNReal.ofReal ((‖x - (z j).1‖ ^ 2)⁻¹)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj := hcon j
    rw [if_neg (fun hc => (not_lt_of_ge (hj hc.1)) hc.2)]
  rw [hzero, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- Elementary bound: for `h > 0` and `n ≤ N`, `L_h(x) ≤ h⁻²`. -/
lemma trkV1_Lh_le {N n : ℕ} {z : Config n} {h : ℝ} {x : Pos}
    (hh : 0 < h) (hnN : n ≤ N) :
    trkV1_Lh N z h x ≤ ENNReal.ofReal ((h ^ 2)⁻¹) := by
  unfold trkV1_Lh
  let c : ℝ≥0∞ := ENNReal.ofReal ((h ^ 2)⁻¹)
  have hterm : ∀ j : Fin n,
      (if h ≤ ‖x - (z j).1‖ ∧ ‖x - (z j).1‖ < 2 * h then
        ENNReal.ofReal ((‖x - (z j).1‖ ^ 2)⁻¹)
      else 0) ≤ c := by
    intro j
    by_cases hc : h ≤ ‖x - (z j).1‖ ∧ ‖x - (z j).1‖ < 2 * h
    · rw [if_pos hc]
      apply ENNReal.ofReal_le_ofReal
      have hnorm : 0 < ‖x - (z j).1‖ := lt_of_lt_of_le hh hc.1
      have hsq : h ^ 2 ≤ ‖x - (z j).1‖ ^ 2 := by
        nlinarith [norm_nonneg (x - (z j).1)]
      exact inv_anti₀ (by positivity) hsq
    · rw [if_neg hc]
      exact zero_le
  have hsum : (∑ j : Fin n,
      if h ≤ ‖x - (z j).1‖ ∧ ‖x - (z j).1‖ < 2 * h then
        ENNReal.ofReal ((‖x - (z j).1‖ ^ 2)⁻¹)
      else 0) ≤ (n : ℝ≥0∞) * c := by
    calc (∑ j : Fin n, _) ≤ ∑ _j : Fin n, c := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ≥0∞) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul : (N : ℝ≥0∞)⁻¹ * (∑ j : Fin n, _) ≤ (N : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * c) :=
    mul_le_mul_right hsum (N : ℝ≥0∞)⁻¹
  refine hmul.trans ?_
  have hnc : (N : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * c) ≤ c := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      have hn0 : n = 0 := by omega
      subst hn0
      simp
    · have hN : (0 : ℝ≥0∞) < (N : ℝ≥0∞) := by exact_mod_cast hNpos
      have hratio : (N : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) ≤ 1 := by
        have hnle : (n : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hnN
        calc (N : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) ≤ (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) :=
              mul_le_mul_right hnle (N : ℝ≥0∞)⁻¹
          _ = 1 := ENNReal.inv_mul_cancel hN.ne' (by simp)
      calc (N : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * c)
          = ((N : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)) * c := by ring
        _ ≤ 1 * c := mul_le_mul_left hratio c
        _ = c := one_mul _
  simpa [c] using hnc

/-- Scalar assembly for `eq:cost`: separate bounds `Q(𝒜) ≤ C₁ k γ` and
`E_Q U ≤ C₂ k γ` give the `trkV1Cost` bound with `C = C₁ + C₂`. -/
theorem trkV1_cost_assembly
    {T C0 m κ : ℝ} {φ : Pos → ℝ} {M0 b L0 : ℝ} {N k : ℕ} {ν : ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k)}
    (hγ0 : 0 ≤ trkV1_gamma N ν) (hk0 : 0 ≤ (k : ℝ))
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hA : (trkV1_Q N k fIn W) {ω | trkV1_Aevent φ m N k b M0 T ν E γ Z ω} ≤
      ENNReal.ofReal (C1 * (k : ℝ) * trkV1_gamma N ν))
    (hU : ∫⁻ ω, trkV1_U φ m N k b M0 T ν E γ Z ω ∂(trkV1_Q N k fIn W) ≤
      ENNReal.ofReal (C2 * (k : ℝ) * trkV1_gamma N ν)) :
    (trkV1_Q N k fIn W) {ω | trkV1_Aevent φ m N k b M0 T ν E γ Z ω} +
        ∫⁻ ω, trkV1_U φ m N k b M0 T ν E γ Z ω ∂(trkV1_Q N k fIn W) ≤
      ENNReal.ofReal ((C1 + C2) * (k : ℝ) * trkV1_gamma N ν) := by
  have ha : 0 ≤ C1 * (k : ℝ) * trkV1_gamma N ν := by positivity
  have hb : 0 ≤ C2 * (k : ℝ) * trkV1_gamma N ν := by positivity
  calc (trkV1_Q N k fIn W) {ω | trkV1_Aevent φ m N k b M0 T ν E γ Z ω} +
        ∫⁻ ω, trkV1_U φ m N k b M0 T ν E γ Z ω ∂(trkV1_Q N k fIn W)
      ≤ ENNReal.ofReal (C1 * (k : ℝ) * trkV1_gamma N ν) +
          ENNReal.ofReal (C2 * (k : ℝ) * trkV1_gamma N ν) := add_le_add hA hU
    _ = ENNReal.ofReal (C1 * (k : ℝ) * trkV1_gamma N ν +
          C2 * (k : ℝ) * trkV1_gamma N ν) := (ENNReal.ofReal_add ha hb).symm
    _ = ENNReal.ofReal ((C1 + C2) * (k : ℝ) * trkV1_gamma N ν) := by
        congr 1
        ring

lemma trkV1_delta_eq_zero_of_not_lt_tau
    (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) (b M0 T ν : ℝ) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k))
    (i : Fin k) (ω : trkV1_CostSpace N k) (t : ℝ)
    (h : ¬ t < trkV1_tau φ m N b M0 T E (Z ω.1)) :
    trkV1_delta φ m N k b M0 T ν E γ Z i ω t = 0 := by
  unfold trkV1_delta
  rw [if_neg h]

lemma trkV1_deltaBath_eq_zero_of_not_lt_tau
    (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) (b M0 T ν : ℝ) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k))
    (j : Fin (N - k)) (ω : trkV1_CostSpace N k) (t : ℝ)
    (h : ¬ t < trkV1_tau φ m N b M0 T E (Z ω.1)) :
    trkV1_deltaBath φ m N k b M0 T ν E γ Z j ω t = 0 := by
  unfold trkV1_deltaBath
  rw [if_neg h]

end VPFPChaos.Tracking.V1
