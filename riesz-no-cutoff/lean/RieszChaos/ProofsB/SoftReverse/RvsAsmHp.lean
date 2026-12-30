module

public import RieszChaos.ProofsB.SoftReverse.RvsGsiExist
public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Operator norm from the pointwise bound `‖h x‖ ≤ ‖x‖/8`. -/
lemma rvsAsm_opnorm_le {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) :
    ‖h‖ ≤ 1 / 8 :=
  ContinuousLinearMap.opNorm_le_bound h (by norm_num) hop

/-- Existence of the operator `h_p` with its operator, inner-product and Hilbert-Schmidt bounds. -/
theorem rvsAsm_hp {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ hp : RvsV m →L[ℝ] RvsV m, hp.toLinearMap.IsSymmetric ∧
      hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h ∧
      (∀ x, ‖hp x‖ ≤ 2 * p * ‖h x‖) ∧ (∀ x, ‖hp x‖ ≤ (1 / 4) * ‖x‖) ∧
      (∀ x y, |⟪x, hp y⟫| ≤ p * |⟪x, h y⟫| + 2 * p * ‖h x‖ * ‖h y‖) ∧
      rvsHS hp ≤ 4 * p ^ 2 * rvsHS h := by
  obtain ⟨b, lam, hb, hlam'⟩ := rvs_spec h hh
  have hlam : ∀ i, |lam i| ≤ 1 / 8 := fun i => (hlam' i).trans (rvsAsm_opnorm_le h hop)
  obtain ⟨hp, hps, hhp⟩ := rvs_hp_exists h b lam hb hlam p hp0 hp1
  have hn : ∀ x, ‖hp x‖ ≤ 2 * p * ‖h x‖ := fun x => rvs_hp_norm_le h hp hh hps b lam hb hlam p hp0 hp1 hhp x
  refine ⟨hp, hps, hhp, hn, fun x => ?_, fun x y => rvs_hp_inner_le h hp hps p hp0 hp1 hn hhp x y,
    rvs_hp_HS_le_sq h hp b lam hb hlam p hp0 hp1 hhp⟩
  have h2 : 2 * p * ‖h x‖ ≤ 2 * ‖h x‖ := by nlinarith [norm_nonneg (h x)]
  linarith [hn x, hop x]

/-- Real inequality for one eigenvalue: `|c² − p² d²| ≤ 6 p N p² d²` where
`c = pa/(1+(1-p)a)`, `d = -a/(1+a)`, `|a| ≤ N`, `|a| ≤ 1/8`. -/
lemma rvsAsm_term {p a N : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : |a| ≤ 1 / 8) (hN : |a| ≤ N) :
    |(p * a / (1 + (1 - p) * a)) ^ 2 - p ^ 2 * (-a / (1 + a)) ^ 2|
      ≤ 6 * p * N * (p ^ 2 * (-a / (1 + a)) ^ 2) := by
  have hal := abs_le.mp ha
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + (1 - p) * a := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + a := ⟨_, rfl⟩
  have hE1 : 7 / 8 ≤ E := by rw [hE]; nlinarith
  have hE2 : E ≤ 9 / 8 := by rw [hE]; nlinarith
  have hD1 : 7 / 8 ≤ D := by rw [hD]; linarith
  have hD2 : D ≤ 9 / 8 := by rw [hD]; linarith
  have hEne : E ≠ 0 := (by linarith : (0 : ℝ) < E).ne'
  have hDne : D ≠ 0 := (by linarith : (0 : ℝ) < D).ne'
  rw [← hE, ← hD]
  have hid : (p * a / E) ^ 2 - p ^ 2 * (-a / D) ^ 2
      = p ^ 3 * a ^ 3 * (2 + (2 - p) * a) / (E ^ 2 * D ^ 2) := by
    field_simp
    rw [hE, hD]
    ring
  have hrhs : 6 * p * N * (p ^ 2 * (-a / D) ^ 2)
      = 6 * p ^ 3 * N * a ^ 2 * E ^ 2 / (E ^ 2 * D ^ 2) := by
    field_simp
  rw [hid, hrhs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < E ^ 2 * D ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  -- |p³ a³ (2+(2-p)a)| ≤ 6 p³ N a² E²
  have hT : |2 + (2 - p) * a| ≤ 9 / 4 := by
    have h1 : |(2 - p) * a| ≤ 2 * (1 / 8) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - p)]
      nlinarith [abs_nonneg a]
    have h2 := abs_add_le (2 : ℝ) ((2 - p) * a)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith
  have hp3 : 0 ≤ p ^ 3 * a ^ 2 := by positivity
  have hL : |p ^ 3 * a ^ 3 * (2 + (2 - p) * a)| = p ^ 3 * a ^ 2 * (|a| * |2 + (2 - p) * a|) := by
    have e3 : |a| ^ 3 = a ^ 2 * |a| := by rw [pow_succ, sq_abs]
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hp0, e3]
    ring
  have hR : 6 * p ^ 3 * N * a ^ 2 * E ^ 2 = p ^ 3 * a ^ 2 * (6 * N * E ^ 2) := by ring
  rw [hL, hR]
  apply mul_le_mul_of_nonneg_left _ hp3
  have hNa : 0 ≤ |a| := abs_nonneg a
  have hE2' : 49 / 64 ≤ E ^ 2 := by nlinarith
  have hN0 : 0 ≤ N := le_trans hNa hN
  have hm : |a| * |2 + (2 - p) * a| ≤ |a| * (9 / 4) := mul_le_mul_of_nonneg_left hT hNa
  nlinarith [mul_le_mul_of_nonneg_left hE2' hN0]

/-- Comparison with the Gaussian-side operator `D`, with `(1+D)(1+h) = 1`:
`|rvsHS h_p − p² rvsHS D| ≤ 6 p ‖h‖ p² rvsHS D`. -/
theorem rvsAsm_hp_vs_D {m : ℕ} (h hp D : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h)
    (hD : (1 + D).comp ((1 : RvsV m →L[ℝ] RvsV m) + h) = 1) :
    |rvsHS hp - p ^ 2 * rvsHS D| ≤ 6 * p * ‖h‖ * (p ^ 2 * rvsHS D) := by
  obtain ⟨b, lam, hb, hlam'⟩ := rvs_spec h hh
  have hl8 : ∀ i, |lam i| ≤ 1 / 8 := fun i => (hlam' i).trans (rvsAsm_opnorm_le h hop)
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hl8 i)).1]
  have hpeig := rvs_hp_eig h b lam hb hl p hp0 hp1 hp hhp
  have hDeig : ∀ i, D (b i) = (-lam i / (1 + lam i)) • b i := by
    intro i
    have hne : (1 + lam i) ≠ 0 := by linarith [hl i]
    have h1 := congrArg (fun T : RvsV m →L[ℝ] RvsV m => T (b i)) hD
    change (1 + D) ((1 + h) (b i)) = b i at h1
    have e2 : (1 + h) (b i) = (1 + lam i) • b i := by
      change b i + h (b i) = (1 + lam i) • b i
      rw [hb i, add_smul, one_smul]
    have h5 : (1 + D) ((1 + lam i) • b i) = (1 + lam i) • (b i + D (b i)) := by
      change (1 + lam i) • b i + D ((1 + lam i) • b i) = _
      rw [map_smul, smul_add]
    rw [e2, h5] at h1
    have h3 : b i + D (b i) = (1 + lam i)⁻¹ • b i := by
      calc b i + D (b i) = (1 + lam i)⁻¹ • ((1 + lam i) • (b i + D (b i))) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (1 + lam i)⁻¹ • b i := by rw [h1]
    have h4 : D (b i) = (1 + lam i)⁻¹ • b i - b i := by
      rw [← h3]; abel
    have h6 : -lam i / (1 + lam i) = (1 + lam i)⁻¹ - 1 := by
      field_simp
      ring
    rw [h4, h6, sub_smul, one_smul]
  have hpS : rvsHS hp = ∑ i, (p * lam i / (1 + (1 - p) * lam i)) ^ 2 :=
    rvs_HS_eq hp b _ hpeig
  have hDS : rvsHS D = ∑ i, (-lam i / (1 + lam i)) ^ 2 := rvs_HS_eq D b _ hDeig
  have hsum : ∑ i, (p * lam i / (1 + (1 - p) * lam i)) ^ 2 - p ^ 2 * ∑ i, (-lam i / (1 + lam i)) ^ 2
      = ∑ i, ((p * lam i / (1 + (1 - p) * lam i)) ^ 2 - p ^ 2 * (-lam i / (1 + lam i)) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  have hR : 6 * p * ‖h‖ * (p ^ 2 * ∑ i, (-lam i / (1 + lam i)) ^ 2)
      = ∑ i, 6 * p * ‖h‖ * (p ^ 2 * (-lam i / (1 + lam i)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hpS, hDS, hsum, hR]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact rvsAsm_term hp0 hp1 (hl8 i) (hlam' i)

end RieszChaos.ProofsB
