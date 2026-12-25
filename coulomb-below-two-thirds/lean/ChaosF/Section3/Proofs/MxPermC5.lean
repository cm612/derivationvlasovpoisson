module

public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxPermA3
public import ChaosF.Section3.Proofs.MxFinal

/-! # Part F, Section 3: the permanent velocity test, exponents (FILE MxPermC5, prefix `mxc_n_`)

* `mxc_n_scale`: `N^η √(k s²) h₀ ≤ W² H` and `k s² h₀ ≤ W³ H` for large `N`;
* `mxc_n_fin`: the resulting bound of the main and end terms by `Zz`;
* `mxc_n_Qs`: `𝒬_* ≥ 0`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

lemma mxc_n_scale (CR : ℝ) (hCR : 0 ≤ CR) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (κ : Cls) (Q : ℝ), 0 ≤ Q →
    Q ≤ CR * sc (100315 * eta + (739 / 1000 - 1)) N →
    (N : ℝ) ^ eta * Real.sqrt Q * mx_hh N κ ≤ sc eW N ^ 2 * sc eH N ∧ Q * mx_hh N κ ≤ sc eW N ^ 3 * sc eH N := by
  have h1 : ∀ κ : Cls, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.sqrt CR * sc (eta + (100315 * eta + (739 / 1000 - 1)) / 2 + mx_ehh κ) N ≤ sc (2 * eW + eH) N ∧
      CR * sc (100315 * eta + (739 / 1000 - 1) + mx_ehh κ) N ≤ sc (3 * eW + eH) N := by
    intro κ
    obtain ⟨N1, h1⟩ := mx_absorb (Real.sqrt CR) (eta + (100315 * eta + (739 / 1000 - 1)) / 2 + mx_ehh κ) (2 * eW + eH)
      (by linarith [(mx_exps κ).2.2.2.2.1])
    obtain ⟨N2, h2⟩ := mx_absorb CR (100315 * eta + (739 / 1000 - 1) + mx_ehh κ) (3 * eW + eH)
      (by linarith [(mx_exps κ).2.2.2.2.2.1])
    exact ⟨max N1 N2, fun N hN => ⟨h1 N ((le_max_left _ _).trans hN), h2 N ((le_max_right _ _).trans hN)⟩⟩
  choose N1 hN1 using h1
  refine ⟨max (N1 .primary) (max (N1 .medium) (N1 .secondary)), fun N hN hN2 κ Q hQ hQle => ?_⟩
  have hκ : N1 κ ≤ N := by
    simp only [max_le_iff] at hN
    cases κ
    · exact hN.1
    · exact hN.2.1
    · exact hN.2.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨ha, hb⟩ := hN1 κ N hκ
  have hW2 : sc eW N ^ 2 * sc eH N = sc (2 * eW + eH) N := by
    rw [sq, mx_sc_add _ _ N hN0, mx_sc_add _ _ N hN0]; congr 1; ring
  have hW3 : sc eW N ^ 3 * sc eH N = sc (3 * eW + eH) N := by
    rw [show sc eW N ^ 3 = sc eW N * sc eW N * sc eW N by ring, mx_sc_add _ _ N hN0, mx_sc_add _ _ N hN0,
      mx_sc_add _ _ N hN0]; congr 1; ring
  have hhh0 : 0 ≤ mx_hh N κ := by rw [mx_hh_eq]; exact mx_sc_nonneg _ N
  constructor
  · have hs : Real.sqrt Q ≤ Real.sqrt CR * sc ((100315 * eta + (739 / 1000 - 1)) / 2) N := by
      refine (Real.sqrt_le_sqrt hQle).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hCR]
      congr 1
      unfold sc
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
      congr 1; ring
    rw [hW2]
    refine le_trans ?_ ha
    have e : (N : ℝ) ^ eta * (Real.sqrt CR * sc ((100315 * eta + (739 / 1000 - 1)) / 2) N) * mx_hh N κ =
        Real.sqrt CR * sc (eta + (100315 * eta + (739 / 1000 - 1)) / 2 + mx_ehh κ) N := by
      rw [mx_hh_eq, ← mx_sc_add _ _ N hN0, ← mx_sc_add _ _ N hN0]
      show sc eta N * _ * _ = _
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hN0.le _)) hhh0
  · rw [hW3]
    refine le_trans ?_ hb
    rw [← mx_sc_add (100315 * eta + (739 / 1000 - 1)) (mx_ehh κ) N hN0, ← mul_assoc, ← mx_hh_eq]
    exact mul_le_mul_of_nonneg_right hQle hhh0

/-- `k s² ≤ C_R N^{p₀ + β_* - 1}`. -/
lemma mxc_n_ks {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} (hN2 : 2 ≤ N)
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) :
    x.D.k * x.s2 ≤ |CR| * sc (100315 * eta + (739 / 1000 - 1)) N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs2le : x.s2 ≤ sc (739 / 1000 - 1) N := by
    have e1 : x.s2 = (N : ℝ) ^ (x.D.β - 1) := by
      have e2 : x.D.ε = (N : ℝ) ^ (-x.D.β) := rfl
      unfold mx_Par.s2 charge
      rw [e2, Real.rpow_neg hNpos.le, Real.rpow_sub hNpos, Real.rpow_one]
      field_simp
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hx.ready.physical.beta.2])
  have hs20 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hx.data.pos.2.1.le
  have hk : x.D.k ≤ |CR| * sc (100315 * eta) N :=
    hx.ready.k_up.trans (mul_le_mul_of_nonneg_right (le_abs_self CR) (mx_sc_nonneg _ N))
  calc x.D.k * x.s2 ≤ (|CR| * sc (100315 * eta) N) * sc (739 / 1000 - 1) N :=
        mul_le_mul hk hs2le hs20 (mul_nonneg (abs_nonneg _) (mx_sc_nonneg _ N))
    _ = |CR| * sc (100315 * eta + (739 / 1000 - 1)) N := by rw [mul_assoc, mx_sc_add _ _ N hNpos]

/-- The algebra of the main term and of the end term. -/
lemma mxc_n_fin {k s2 W H hh Nη A CG : ℝ} (hk : 0 ≤ k) (hs2 : 0 ≤ s2) (hW : 0 < W) (hh0 : 0 < hh)
    (hA : 0 ≤ A) (hCG : 0 ≤ CG) (hNη : 0 ≤ Nη) (hsm : k * (s2 / W ^ 2) ≤ 1)
    (h1 : Nη * Real.sqrt (k * s2) * hh ≤ W ^ 2 * H) (h2 : k * s2 * hh ≤ W ^ 3 * H) :
    Nη * (A * s2 / W ^ 3) * (k ^ (3 / 2 : ℝ) * W * Real.sqrt s2 + k ^ 2 * s2) + CG * (k ^ 2 * s2 * (A * s2 / W ^ 3)) ≤
      (2 + CG) * A * (k * H * s2 / hh) := by
  set r := Real.sqrt (k * s2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hks : 0 ≤ k * s2 := mul_nonneg hk hs2
  have hr2 : r ^ 2 = k * s2 := Real.sq_sqrt hks
  have hrW : r ≤ W := by
    refine Real.sqrt_le_iff.2 ⟨hW.le, ?_⟩
    have := mul_le_mul_of_nonneg_right hsm (pow_nonneg hW.le 2)
    have e : k * (s2 / W ^ 2) * W ^ 2 = k * s2 := by field_simp
    linarith
  have hkr : k ^ (3 / 2 : ℝ) * Real.sqrt s2 = k * r := by
    rw [hr, Real.sqrt_mul hk, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hk (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  have hg : k ^ (3 / 2 : ℝ) * W * Real.sqrt s2 + k ^ 2 * s2 ≤ 2 * (k * r * W) := by
    have e1 : k ^ (3 / 2 : ℝ) * W * Real.sqrt s2 = k * r * W := by rw [← hkr]; ring
    have e2 : k ^ 2 * s2 = k * r * r := by rw [show k * r * r = k * r ^ 2 by ring, hr2]; ring
    have := mul_le_mul_of_nonneg_left hrW (mul_nonneg hk hr0)
    rw [e1, e2]; linarith
  have hq1 : Nη * r / W ^ 2 ≤ H / hh := by
    rw [div_le_div_iff₀ (by positivity) hh0]; linarith
  have hq2 : k * s2 / W ^ 3 ≤ H / hh := by
    rw [div_le_div_iff₀ (by positivity) hh0]; linarith
  have hB : 0 ≤ Nη * (A * s2 / W ^ 3) := mul_nonneg hNη (div_nonneg (mul_nonneg hA hs2) (pow_nonneg hW.le _))
  have m1 : Nη * (A * s2 / W ^ 3) * (k ^ (3 / 2 : ℝ) * W * Real.sqrt s2 + k ^ 2 * s2) ≤ 2 * A * (k * H * s2 / hh) := by
    refine (mul_le_mul_of_nonneg_left hg hB).trans ?_
    have e : Nη * (A * s2 / W ^ 3) * (2 * (k * r * W)) = 2 * A * (k * s2) * (Nη * r / W ^ 2) := by
      field_simp
    have e' : 2 * A * (k * H * s2 / hh) = 2 * A * (k * s2) * (H / hh) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hq1 (by positivity)
  have m2 : CG * (k ^ 2 * s2 * (A * s2 / W ^ 3)) ≤ CG * A * (k * H * s2 / hh) := by
    have e : CG * (k ^ 2 * s2 * (A * s2 / W ^ 3)) = CG * A * (k * s2) * (k * s2 / W ^ 3) := by ring
    have e' : CG * A * (k * H * s2 / hh) = CG * A * (k * s2) * (H / hh) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hq2 (by positivity)
  linarith

lemma mxc_n_Qs {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (M : ℕ) : 0 ≤ x.Qs M := by
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hGam0 : ∀ v : Pos, 0 ≤ x.Gam M v := fun v => by
    unfold mx_Par.Gam mx_Gam; apply inv_nonneg.mpr; apply pow_nonneg; positivity
  have hc0 : ∀ v : Pos, 0 ≤ mx_c (sc eW N) v := fun v => by unfold mx_c; positivity
  show 0 ≤ ∫ u in (0 : ℝ)..x.t, x.Sm (x.qs M) u
  refine intervalIntegral.integral_nonneg hx.tpos.le
    (fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  unfold mx_Par.qs
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 (hGam0 _)) (by positivity))
    (hc0 _)) (by linarith [norm_nonneg (x.xr u i j)])) ?_
  split_ifs <;> norm_num

end ChaosF.Proofs
