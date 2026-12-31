module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Trunc
public import RieszChaos.ProofsB.ZeroSub.Zsp11Cut

/-!
# zsp_11: pointwise bound of the difference `D = Q - Q~`

With `a = G^(-1/512)`, `g = G^(-1/64)`, `s = 1{G < 2/N^8}` and `ε = N^(-2)`, the difference
`D(z,z') = Q(z,z') - Q~(z,z')` satisfies `|D| ≤ K W ((s z + s z') + ε) g(z) g(z')`, with the
constant `K` independent of `N`, `z`, `z'`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

theorem zsp11_pw_le {G A : ℝ} (hG : 0 < G) (hGA : G ≤ A) :
    G ^ (-(1 / 512 : ℝ)) ≤ A ^ (7 / 512 : ℝ) * G ^ (-(1 / 64 : ℝ)) := by
  have hsplit : G ^ (-(1 / 512 : ℝ)) = G ^ (-(1 / 64 : ℝ)) * G ^ (7 / 512 : ℝ) := by
    rw [← Real.rpow_add hG]; norm_num
  rw [hsplit, mul_comm (A ^ _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hG.le hGA (by norm_num))
    (Real.rpow_nonneg hG.le _)

theorem zsp11_one_le_pw {G A : ℝ} (hA : 1 ≤ A) (hG : 0 < G) (hGA : G ≤ A) :
    1 ≤ A ^ (1 / 64 : ℝ) * G ^ (-(1 / 64 : ℝ)) := by
  have hA0 : 0 < A := by linarith
  have h1 : A ^ (-(1 / 64 : ℝ)) ≤ G ^ (-(1 / 64 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hG hGA (by norm_num)
  have h2 : A ^ (1 / 64 : ℝ) * A ^ (-(1 / 64 : ℝ)) = 1 := by
    rw [← Real.rpow_add hA0]; norm_num
  calc (1 : ℝ) = A ^ (1 / 64 : ℝ) * A ^ (-(1 / 64 : ℝ)) := h2.symm
    _ ≤ A ^ (1 / 64 : ℝ) * G ^ (-(1 / 64 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hA0.le _)

theorem zsp11_S_nonneg {μ : Measure RieszChaos.Phase} {G : RieszChaos.Phase → ℝ}
    (hGpos : ∀ u, 0 < G u) (b : ℝ) :
    0 ≤ ∫ u, (if G u < b then G u ^ (-(1 / 512 : ℝ)) else 0) ∂μ := by
  apply integral_nonneg
  intro u
  simp only [Pi.zero_apply]
  split_ifs
  · exact Real.rpow_nonneg (hGpos u).le _
  · exact le_refl _

/-- `1 - φ ≤ 1{G < b}` for `φ = 1` on `{G ≥ b}`. -/
theorem zsp11_one_sub_le {φ G : RieszChaos.Phase → ℝ} {b : ℝ}
    (hφ0 : ∀ u, 0 ≤ φ u) (hφb : ∀ u, b ≤ G u → φ u = 1) (u : RieszChaos.Phase) :
    1 - φ u ≤ if G u < b then 1 else 0 := by
  split_ifs with hu
  · linarith [hφ0 u]
  · rw [hφb u (not_lt.1 hu)]; norm_num

/-- `|1 - φ z φ z'| ≤ s z + s z'` for `φ ∈ [0,1]`. -/
theorem zsp11_one_sub_prod {φ G : RieszChaos.Phase → ℝ} {b : ℝ}
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) (hφb : ∀ u, b ≤ G u → φ u = 1)
    (z z' : RieszChaos.Phase) :
    |1 - φ z * φ z'| ≤ (if G z < b then 1 else 0) + (if G z' < b then 1 else 0) := by
  have h1 := zsp11_one_sub_le hφ0 hφb z
  have h2 := zsp11_one_sub_le hφ0 hφb z'
  have hpos : 0 ≤ 1 - φ z * φ z' := by
    nlinarith [hφ0 z, hφ0 z', hφ1 z, hφ1 z']
  rw [abs_of_nonneg hpos]
  nlinarith [hφ0 z, hφ0 z', hφ1 z, hφ1 z', mul_nonneg (hφ0 z) (sub_nonneg.2 (hφ1 z'))]

/-- The truncation constant `K`. -/
noncomputable def zsp11_K (A Cs Ca : ℝ) : ℝ :=
  (A ^ (7 / 512 : ℝ)) ^ 2 + 2 * A ^ (7 / 512 : ℝ) * Cs * A ^ (1 / 64 : ℝ)
    + Cs * Ca * A ^ (1 / 32 : ℝ)

theorem zsp11_K_nonneg {A Cs Ca : ℝ} (hA : 1 ≤ A) (hCs : 0 ≤ Cs) (hCa : 0 ≤ Ca) :
    0 ≤ zsp11_K A Cs Ca := by
  unfold zsp11_K
  have h0 : 0 ≤ A := by linarith
  have := Real.rpow_nonneg h0 (7 / 512 : ℝ)
  have := Real.rpow_nonneg h0 (1 / 64 : ℝ)
  have := Real.rpow_nonneg h0 (1 / 32 : ℝ)
  positivity

end RieszChaos.ProofsB
