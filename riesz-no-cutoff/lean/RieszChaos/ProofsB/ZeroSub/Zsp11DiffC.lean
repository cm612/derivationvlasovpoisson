module

public import RieszChaos.ProofsB.ZeroSub.Zsp11DiffB
public import RieszChaos.ProofsB.ZeroSub.Zsp11Dc
public import RieszChaos.ProofsB.ZeroSub.Zsp11Bnd
public import RieszChaos.ProofsB.ZeroSub.Zsp11Sup

/-!
# zsp_11: velocity gradient of the difference `D = Q - Q~`

`‖beG D z z'‖ ≤ K' W h(z,z')` with `h` as in `zsp11_err`, `K'` independent of `N`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

theorem zsp11_supp_R {G : RieszChaos.Phase → ℝ} {N : ℕ} {A0 : ℝ} (hN : 2 ≤ N)
    (hGpos : ∀ z, 0 < G z) (hdec : ∀ u, (1 + ‖u‖) ^ (4 : ℕ) * G u ≤ A0) (u : RieszChaos.Phase)
    (hu : zsp11_h ((N : ℝ) ^ 8 * G u) ≠ 0) : ‖u‖ ≤ A0 * (N : ℝ) ^ 8 := by
  have h1 : 1 < (N : ℝ) ^ 8 * G u := by
    by_contra hc
    push_neg at hc
    exact hu (zsp11_h_eq_zero hc)
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 8 := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hd := hdec u
  have hn : (1 + ‖u‖) ^ (4 : ℕ) ≤ (1 + ‖u‖) ^ (4 : ℕ) * ((N : ℝ) ^ 8 * G u) :=
    le_mul_of_one_le_right (by positivity) h1.le
  have h2 : (1 + ‖u‖) ^ (4 : ℕ) * ((N : ℝ) ^ 8 * G u) ≤ A0 * (N : ℝ) ^ 8 := by
    calc (1 + ‖u‖) ^ (4 : ℕ) * ((N : ℝ) ^ 8 * G u)
        = ((1 + ‖u‖) ^ (4 : ℕ) * G u) * (N : ℝ) ^ 8 := by ring
      _ ≤ A0 * (N : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hd hNpos.le
  have h3 : ‖u‖ ≤ (1 + ‖u‖) ^ (4 : ℕ) := by
    have hx := norm_nonneg u
    nlinarith [sq_nonneg ‖u‖, mul_nonneg hx hx, pow_nonneg hx 2, pow_nonneg hx 3]
  linarith


/-- The truncation constant for the velocity gradient. -/
noncomputable def zsp11_K2 (A Mh Cv Cs Ca : ℝ) : ℝ :=
  (A ^ (7 / 512 : ℝ)) ^ 2 + 2 * Mh * Cv * A ^ (7 / 512 : ℝ) + 2 * Mh * Cv * Ca * A ^ (1 / 64 : ℝ)
    + A ^ (7 / 512 : ℝ) * Cs * A ^ (1 / 64 : ℝ)

theorem zsp11_combo {K1 Cs Ah Mh Cv Ca W s1 s2 ε g1 g2 : ℝ} (hK1 : 0 ≤ K1) (hCs : 0 ≤ Cs)
    (hAh : 0 ≤ Ah) (hMh : 0 ≤ Mh) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (hW : 0 ≤ W) (hs1 : 0 ≤ s1)
    (hs2 : 0 ≤ s2) (hε : 0 ≤ ε) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) :
    K1 ^ 2 * W * (s1 + s2) * (g1 * g2) + (2 * Mh * Cv) * W * K1 * s1 * (g1 * g2)
      + (2 * Mh * Cv) * W * Ca * Ah * s1 * (g1 * g2) + W * K1 * Cs * Ah * ε * (g1 * g2)
      ≤ (K1 ^ 2 + 2 * Mh * Cv * K1 + 2 * Mh * Cv * Ca * Ah + K1 * Cs * Ah) * W *
          ((s1 + s2 + ε) * g1 * g2) := by
  have hc1 : 0 ≤ K1 * Cs * Ah := mul_nonneg (mul_nonneg hK1 hCs) hAh
  have hm : 0 ≤ 2 * Mh * Cv := mul_nonneg (mul_nonneg zero_le_two hMh) hCv
  have hc2 : 0 ≤ 2 * Mh * Cv * K1 + 2 * Mh * Cv * Ca * Ah + K1 * Cs * Ah :=
    add_nonneg (add_nonneg (mul_nonneg hm hK1) (mul_nonneg (mul_nonneg hm hCa) hAh)) hc1
  have hc3 : 0 ≤ K1 ^ 2 + 2 * Mh * Cv * K1 + 2 * Mh * Cv * Ca * Ah :=
    add_nonneg (add_nonneg (sq_nonneg K1) (mul_nonneg hm hK1)) (mul_nonneg (mul_nonneg hm hCa) hAh)
  have hgg : 0 ≤ g1 * g2 := mul_nonneg hg1 hg2
  have hdiff : 0 ≤ (K1 * Cs * Ah * s1 + (2 * Mh * Cv * K1 + 2 * Mh * Cv * Ca * Ah + K1 * Cs * Ah) * s2
      + (K1 ^ 2 + 2 * Mh * Cv * K1 + 2 * Mh * Cv * Ca * Ah) * ε) * W * (g1 * g2) := by
    apply mul_nonneg (mul_nonneg _ hW) hgg
    exact add_nonneg (add_nonneg (mul_nonneg hc1 hs1) (mul_nonneg hc2 hs2)) (mul_nonneg hc3 hε)
  nlinarith [hdiff]

end RieszChaos.ProofsB
