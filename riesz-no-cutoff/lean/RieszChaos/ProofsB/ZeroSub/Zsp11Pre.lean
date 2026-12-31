module

public import RieszChaos.ProofsB.ZeroSub.Zsp11ErrC
public import RieszChaos.ProofsB.ZeroSub.Zsp11Dens
public import RieszChaos.ProofsB.ZeroSub.Zsp11Cut
public import RieszChaos.ProofsB.ZeroSub.Zsp11Phi
public import RieszChaos.ProofsB.ZeroSub.Zsp11Bnd
public import RieszChaos.ProofsB.ZeroSub.Zsp11Small
public import RieszChaos.ProofsB.ZeroSub.Zsp11DiffC

/-!
# zsp_11: constant-level facts for the truncation assembly

Rpow/inverse conversions, the form of the weight `zsp11e_h`, the small-set bound, pointwise
comparisons of powers, the score gradient bound, the uniform bound on `F`, and the bound
`φ(u) a(u) ≤ N^(1/64)` for `φ = zsp11_h(N^8 F)`, `a = F^(-1/512)`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

theorem zsp11_rp8 {N : ℝ} (hN : 0 ≤ N) : N ^ (-(8 : ℝ)) = (N ^ 8)⁻¹ := by
  rw [Real.rpow_neg hN, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem zsp11_rp2 {N : ℝ} (hN : 0 ≤ N) : N ^ (-(2 : ℝ)) = (N ^ 2)⁻¹ := by
  rw [Real.rpow_neg hN, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The weight `zsp11e_h` in the form used by the truncation lemmas. -/
theorem zsp11_e_conv {G : RieszChaos.Phase → ℝ} {N : ℕ} (hN : 1 ≤ N) (z z' : RieszChaos.Phase) :
    zsp11e_h G N z z' =
      ((if G z < 2 / (N : ℝ) ^ 8 then 1 else 0) + (if G z' < 2 / (N : ℝ) ^ 8 then 1 else 0)
        + ((N : ℝ) ^ 2)⁻¹) * G z ^ (-(1 / 64 : ℝ)) * G z' ^ (-(1 / 64 : ℝ)) := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hb : 2 * (N : ℝ) ^ (-(8 : ℝ)) = 2 / (N : ℝ) ^ 8 := by
    rw [zsp11_rp8 h0]; ring
  unfold zsp11e_h
  rw [hb, zsp11_rp2 h0]

/-- The small-set weight `(2/N^8)^(1/4) ≤ 2/N^2`. -/
theorem zsp11_small_const {N : ℕ} (hN : 1 ≤ N) :
    (2 / (N : ℝ) ^ 8) ^ (1 / 4 : ℝ) ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  have hy0 : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hy4 : (2 * ((N : ℝ) ^ 2)⁻¹) ^ (4 : ℕ) = 16 / (N : ℝ) ^ 8 := by
    field_simp
    ring
  have hx : 2 / (N : ℝ) ^ 8 ≤ (2 * ((N : ℝ) ^ 2)⁻¹) ^ (4 : ℕ) := by
    rw [hy4]
    gcongr
    norm_num
  calc (2 / (N : ℝ) ^ 8) ^ (1 / 4 : ℝ)
      ≤ ((2 * ((N : ℝ) ^ 2)⁻¹) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hx (by norm_num)
    _ = 2 * ((N : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
        norm_num

/-- Indicator bound: `1{G < b} ≤ b^(1/64) G^(-1/64)`. -/
theorem zsp11_ind_le {G b : ℝ} (hG : 0 < G) (hb : 0 < b) :
    (if G < b then (1 : ℝ) else 0) ≤ b ^ (1 / 64 : ℝ) * G ^ (-(1 / 64 : ℝ)) := by
  split_ifs with h
  · have h1 : G ^ (1 / 64 : ℝ) ≤ b ^ (1 / 64 : ℝ) :=
      Real.rpow_le_rpow hG.le h.le (by norm_num)
    have h2 : G ^ (-(1 / 64 : ℝ)) * G ^ (1 / 64 : ℝ) = 1 := by
      rw [← Real.rpow_add hG]; norm_num
    calc (1 : ℝ) = G ^ (-(1 / 64 : ℝ)) * G ^ (1 / 64 : ℝ) := h2.symm
      _ ≤ G ^ (-(1 / 64 : ℝ)) * b ^ (1 / 64 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hG.le _)
      _ = b ^ (1 / 64 : ℝ) * G ^ (-(1 / 64 : ℝ)) := mul_comm _ _
  · exact mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hG.le _)

/-- Power comparison: `G^(-1/64) ≤ A^(1/64) G^(-1/32)` for `G ≤ A`. -/
theorem zsp11_pw {G A : ℝ} (hG : 0 < G) (hGA : G ≤ A) :
    G ^ (-(1 / 64 : ℝ)) ≤ A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) := by
  have h1 : G ^ (1 / 64 : ℝ) ≤ A ^ (1 / 64 : ℝ) := Real.rpow_le_rpow hG.le hGA (by norm_num)
  have h2 : G ^ (-(1 / 32 : ℝ)) * G ^ (1 / 64 : ℝ) = G ^ (-(1 / 64 : ℝ)) := by
    rw [← Real.rpow_add hG]; norm_num
  have h3 : 0 ≤ G ^ (-(1 / 32 : ℝ)) := Real.rpow_nonneg hG.le _
  calc G ^ (-(1 / 64 : ℝ)) = G ^ (-(1 / 32 : ℝ)) * G ^ (1 / 64 : ℝ) := h2.symm
    _ ≤ A ^ (1 / 64 : ℝ) * G ^ (-(1 / 32 : ℝ)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 h3

/-- The score gradient bound in the form needed for the cutoff gradient. -/
theorem zsp11_hV {α : ℝ} {F : ℕ → ℝ → RieszChaos.Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ z : RieszChaos.Phase,
      ‖gradient (fun w : Pos => Real.log (F N s (z.1, w))) z.2‖ ≤
        Cv * F N s z ^ (-(1 / 512 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hS.score
  refine ⟨C, hC0, fun N hN s hs z => ?_⟩
  have hpos : 0 < F N s z := hS.pos N hN s hs z
  have hv : RieszChaos.velocityScore (F N) s z =
      gradient (fun w : Pos => Real.log (F N s (z.1, w))) z.2 := by
    unfold RieszChaos.velocityScore
    rw [if_neg hpos.ne']
  rw [← hv]
  exact hC N hN s hs z

/-- The uniform bound `(1+‖z‖)^4 F ≤ A` with `1 ≤ A`. -/
theorem zsp11_G_bound {α : ℝ} {F : ℕ → ℝ → RieszChaos.Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ z : RieszChaos.Phase,
      (1 + ‖z‖) ^ (4 : ℕ) * F N s z ≤ A := by
  obtain ⟨A, _, hA⟩ := hS.decay
  exact ⟨max A 1, le_max_right _ _, fun N hN s hs z => (hA N hN s hs z).trans (le_max_left _ _)⟩

/-- Pointwise: `F ≤ A` from the decay bound. -/
theorem zsp11_G_le {α : ℝ} {F : ℕ → ℝ → RieszChaos.Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ I)
    (z : RieszChaos.Phase) {A : ℝ} (hA : ∀ z : RieszChaos.Phase,
      (1 + ‖z‖) ^ (4 : ℕ) * F N s z ≤ A) : F N s z ≤ A := by
  have h0 : 0 ≤ F N s z := (hS.pos N hN s hs z).le
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (4 : ℕ) :=
    one_le_pow₀ (by have := norm_nonneg z; linarith)
  exact (le_mul_of_one_le_left h0 h1).trans (hA z)

/-- Lower support bound: `zsp11_h(N^8 x) ≠ 0` forces `N^(-8) ≤ x`. -/
theorem zsp11_supp_lo {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hφ : zsp11_h ((N : ℝ) ^ 8 * x) ≠ 0) :
    (N : ℝ) ^ (-(8 : ℝ)) ≤ x := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : 1 < (N : ℝ) ^ 8 * x := by
    by_contra h
    push_neg at h
    exact hφ (zsp11_h_eq_zero h)
  have hp : 0 < (N : ℝ) ^ 8 := by positivity
  rw [zsp11_rp8 hN0.le]
  calc ((N : ℝ) ^ 8)⁻¹ ≤ ((N : ℝ) ^ 8)⁻¹ * ((N : ℝ) ^ 8 * x) :=
        le_mul_of_one_le_right (by positivity) h1.le
    _ = x := by field_simp

/-- `φ(u) a(u) ≤ N^(1/64)` for `φ = zsp11_h(N^8 x)`, `a = x^(-1/512)`. -/
theorem zsp11_phi_a_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    zsp11_h ((N : ℝ) ^ 8 * x) * x ^ (-(1 / 512 : ℝ)) ≤ (N : ℝ) ^ (1 / 64 : ℝ) := by
  by_cases hφ : zsp11_h ((N : ℝ) ^ 8 * x) = 0
  · rw [hφ, zero_mul]
    exact Real.rpow_nonneg (by positivity) _
  · have hlo : (N : ℝ) ^ (-(8 : ℝ)) ≤ x := zsp11_supp_lo hN hφ
    have hr := zsp11_rpow_N (x := x) (N := (N : ℝ)) (p := 1 / 512)
      (by exact_mod_cast hN) hlo (by norm_num)
    rw [show (8 : ℝ) * (1 / 512) = 1 / 64 by norm_num] at hr
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) (zsp11_h_le_one _)).trans hr

end RieszChaos.ProofsB
