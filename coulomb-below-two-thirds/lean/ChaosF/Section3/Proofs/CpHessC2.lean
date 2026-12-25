module

public import ChaosF.Section3.Proofs.CpHessC

/-! # Part F, Section 3: second velocity derivative of the first piece `P1` at `v₀` (FILE CpHessC2, prefix `cp_`)

`P1 v = -(a w)⁻¹ ℓ(v) h(v)` with `ℓ(v) = D mx_be(P v + c)[(v - v₀, 0)]` and
`h(v) = ⟪G, J(v - V)⟫`. Since `ℓ(v₀) = 0`, the Leibniz rule gives
`D²(ℓ h)(v₀) = 2 Dℓ(v₀) Dh(v₀) + D²ℓ(v₀) h(v₀)`, and `cp_inv_P1` closes the estimate. -/

@[expose] public section

namespace ChaosF.Proofs

open ContinuousLinearMap Filter Topology

/-- Second velocity derivative of `P1` at `v₀`. -/
theorem cp_b2_P1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U a w σ u : ℝ) (e : cp_Lat) (x X V v₀ : Pos),
    0 < a → 0 < w → w ≤ U → 0 ≤ u - σ → u - σ ≤ a → 0 < ε → U ≠ 0 →
    ‖iteratedFDeriv ℝ 2 (cp_P1 ε U a w σ u e x X V v₀) v₀‖ ≤
      C * ‖mx_G ε (x - X)‖ * cp_be a w σ u e x v₀ / (a * U * w ^ 2) := by
  obtain ⟨Cb, hCb0, hCb⟩ := cp_be_const
  obtain ⟨Cj, hCj0, hCj⟩ := cp_J_const
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; exact norm_nonneg _
  refine ⟨4 * Cb * Cj * K, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCb0) hCj0) hK0,
    fun ε U a w σ u e x X V v₀ ha hw hwU h0 h1 hε hU0 => ?_⟩
  have hUp : 0 < U := lt_of_lt_of_le hw hwU
  have hbe0 : 0 ≤ cp_be a w σ u e x v₀ := by
    rw [cp_be_eq]; exact (mx_be_pos _).le
  have hwi : 0 ≤ w⁻¹ := inv_nonneg.2 hw.le
  -- the pieces as opaque functions
  obtain ⟨F, hFdef⟩ : ∃ F : Pos → (Phase →L[ℝ] ℝ),
      F = fun v => fderiv ℝ mx_be (cp_P a w σ u v + cp_c a w e x) := ⟨_, rfl⟩
  obtain ⟨g1, hg1def⟩ : ∃ g1 : Pos → Phase, g1 = fun v => ((v - v₀, (0 : Pos)) : Phase) :=
    ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : Pos → ℝ, ℓ = fun v => F v (g1 v) := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : Pos → ℝ, h = fun v => inner ℝ (mx_G ε (x - X)) (mx_J U (v - V)) :=
    ⟨_, rfl⟩
  -- smoothness
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [hFdef]
    have hcont : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => fderiv ℝ mx_be (z + cp_c a w e x)) :=
      (mx_be_contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp
        (contDiff_id.add contDiff_const)
    exact hcont.comp (cp_P a w σ u).contDiff
  have hg1c : ContDiff ℝ (⊤ : ℕ∞) g1 := by
    rw [hg1def]; exact (contDiff_id.sub contDiff_const).prodMk contDiff_const
  have hℓc : ContDiff ℝ (⊤ : ℕ∞) ℓ := by rw [hℓdef]; exact hF.clm_apply hg1c
  have hgc : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => mx_J U (v - V)) :=
    (mx_J_contDiff hU0).comp (contDiff_id.sub contDiff_const)
  have hhc : ContDiff ℝ (⊤ : ℕ∞) h := by rw [hhdef]; exact cp_inner_contDiff hU0 _ _
  -- bounds on the derivatives of `F`, `g1`, `ℓ`, `h`
  have hFv : ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i F v₀‖ ≤ Cb * (w⁻¹) ^ i * cp_be a w σ u e x v₀ := by
    intro i hi
    rw [hFdef, cp_be_eq]
    exact cp_Phi_iter hCb hCb0 ha hw h0 h1 e x v₀ i hi
  have hg1v : g1 v₀ = 0 := by rw [hg1def]; simp
  have hg10 : ‖iteratedFDeriv ℝ 0 g1 v₀‖ = 0 := by
    rw [norm_iteratedFDeriv_zero, hg1v, norm_zero]
  have hg12 : iteratedFDeriv ℝ 2 g1 v₀ = 0 := by
    rw [hg1def]; exact cp_f_two v₀ v₀
  have hg11 : ‖iteratedFDeriv ℝ 1 g1 v₀‖ ≤ K := by
    rw [hg1def, hKdef]; exact cp_f_one v₀ v₀
  have hℓ0 : ‖iteratedFDeriv ℝ 0 ℓ v₀‖ = 0 := by
    rw [norm_iteratedFDeriv_zero, hℓdef]
    show ‖F v₀ (g1 v₀)‖ = 0
    rw [hg1v, map_zero, norm_zero]
  have hℓ1 : ‖iteratedFDeriv ℝ 1 ℓ v₀‖ ≤ Cb * cp_be a w σ u e x v₀ * K := by
    rw [hℓdef]
    refine (norm_iteratedFDeriv_clm_apply hF hg1c v₀ (by simp)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hwi : 0 ≤ w⁻¹ := inv_nonneg.2 hw.le
    have hm := mul_le_mul (hFv 0 (by norm_num)) hg11 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hCb0 (pow_nonneg hwi _)) hbe0)
    simp only [pow_zero, mul_one] at hm
    rw [hg10, mul_zero, add_zero]
    exact hm
  have hℓ2 : ‖iteratedFDeriv ℝ 2 ℓ v₀‖ ≤ 2 * (Cb * w⁻¹ * cp_be a w σ u e x v₀) * K := by
    rw [hℓdef]
    refine (norm_iteratedFDeriv_clm_apply hF hg1c v₀ (by simp)).trans ?_
    have c0 : ((Nat.choose 2 0 : ℕ) : ℝ) = 1 := by norm_num
    have c1 : ((Nat.choose 2 1 : ℕ) : ℝ) = 2 := by norm_num [Nat.choose]
    have c2 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, c0, c1, c2]
    have hm := mul_le_mul (hFv 1 (by norm_num)) hg11 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hCb0 (pow_nonneg (inv_nonneg.2 hw.le) 1)) hbe0)
    simp only [pow_one] at hm
    rw [hg12, hg10, norm_zero]
    have hw' : 0 ≤ w⁻¹ := inv_nonneg.2 hw.le
    nlinarith [hm, hK0, hbe0, hCb0]
  -- bounds on the derivatives of `h` at `v₀`
  have hh0 : ‖iteratedFDeriv ℝ 0 h v₀‖ ≤ ‖mx_G ε (x - X)‖ * (Cj * (U ^ (0 + 1))⁻¹) := by
    rw [hhdef]
    have hi := cp_inner_iter (g := fun v : Pos => mx_J U (v - V)) hgc (mx_G ε (x - X)) v₀ 0
    have hJ := cp_J_bound hCj0 hCj hUp V v₀ 0 (by norm_num)
    rw [cp_zpow_eq] at hJ
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact hJ
  have hh1 : ‖iteratedFDeriv ℝ 1 h v₀‖ ≤ ‖mx_G ε (x - X)‖ * (Cj * (U ^ (1 + 1))⁻¹) := by
    rw [hhdef]
    have hi := cp_inner_iter (g := fun v : Pos => mx_J U (v - V)) hgc (mx_G ε (x - X)) v₀ 1
    have hJ := cp_J_bound hCj0 hCj hUp V v₀ 1 (by norm_num)
    rw [cp_zpow_eq] at hJ
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact hJ
  have c0 : ((Nat.choose 2 0 : ℕ) : ℝ) = 1 := by norm_num
  have c1 : ((Nat.choose 2 1 : ℕ) : ℝ) = 2 := by norm_num [Nat.choose]
  have c2 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
  have hLeib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hℓc hhc v₀ (n := 2) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, c0, c1,
    c2] at hLeib
  rw [hℓ0] at hLeib
  have e0 : (U ^ (0 + 1))⁻¹ = U⁻¹ := by norm_num
  have e1 : (U ^ (1 + 1))⁻¹ = (U ^ 2)⁻¹ := by norm_num
  have t1 := mul_le_mul hℓ1 hh1 (norm_nonneg _) (mul_nonneg (mul_nonneg hCb0 hbe0) hK0)
  have t2 := mul_le_mul hℓ2 hh0 (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hCb0 hwi) hbe0)) hK0)
  rw [e1] at t1
  rw [e0] at t2
  have key : ‖iteratedFDeriv ℝ 2 (fun v => ℓ v * h v) v₀‖ ≤
      2 * (‖mx_G ε (x - X)‖ * Cj * (Cb * cp_be a w σ u e x v₀ * K)) *
        ((U ^ 2)⁻¹ + w⁻¹ * U⁻¹) := by
    linarith [hLeib, t1, t2]
  have hP1 : cp_P1 ε U a w σ u e x X V v₀ = fun v => (-((a * w)⁻¹)) • (ℓ v * h v) := by
    funext v
    simp only [cp_P1, hℓdef, hhdef, hFdef, hg1def, smul_eq_mul]
    ring
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ℓ v * h v) v₀ := (hℓc.mul hhc).contDiffAt
  rw [hP1, iteratedFDeriv_const_smul_apply' (hsm.of_le (by simp)), norm_smul]
  have hnorm : ‖-((a * w)⁻¹)‖ = (a * w)⁻¹ := by
    rw [norm_neg, Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos ha, abs_of_pos hw]
  rw [hnorm]
  have hT : 0 ≤ ‖mx_G ε (x - X)‖ * Cj * (Cb * cp_be a w σ u e x v₀ * K) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hCj0) (mul_nonneg (mul_nonneg hCb0 hbe0) hK0)
  calc (a * w)⁻¹ * ‖iteratedFDeriv ℝ 2 (fun v => ℓ v * h v) v₀‖
      ≤ (a * w)⁻¹ * (2 * (‖mx_G ε (x - X)‖ * Cj * (Cb * cp_be a w σ u e x v₀ * K)) *
          ((U ^ 2)⁻¹ + w⁻¹ * U⁻¹)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 (mul_nonneg ha.le hw.le))
    _ = 2 * (‖mx_G ε (x - X)‖ * Cj * (Cb * cp_be a w σ u e x v₀ * K)) *
          ((a * w)⁻¹ * ((U ^ 2)⁻¹ + w⁻¹ * U⁻¹)) := by ring
    _ ≤ 2 * (‖mx_G ε (x - X)‖ * Cj * (Cb * cp_be a w σ u e x v₀ * K)) *
          (2 / (a * U * w ^ 2)) :=
        mul_le_mul_of_nonneg_left (cp_inv_P1 ha hw hwU) (mul_nonneg (by norm_num) hT)
    _ = 4 * Cb * Cj * K * ‖mx_G ε (x - X)‖ * cp_be a w σ u e x v₀ / (a * U * w ^ 2) := by ring

end ChaosF.Proofs
