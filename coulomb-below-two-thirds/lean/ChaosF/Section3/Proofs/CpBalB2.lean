module

public import ChaosF.Section3.Proofs.CpBalB1

/-! # Part F, Section 3: bounds of one slab sum (FILE CpBalB2, prefix `cp_`)

For one slab `m` with `σ m < σ' m`, the slab sum `cp_slabF` (without time indicator) is bounded
by `C Λ s² / U` on the closed slab `[σ m, σ' m]`, uniformly in the phase point with `‖x‖ ≤ R`.
The open slab uses `cp_g_single` and `cp_g_deriv` (order `0`); the closed slab follows by
continuity and the closure of `Ioo`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The one-slab sum is continuous in time on an interval where the boxes are continuous. -/
lemma cp_slabF_contOn {ε U s w a σ : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (C : Finset cp_Lat)
    (X V : cp_Lat → ℝ → Pos) {p q : ℝ} (hX : ∀ e ∈ C, ContinuousOn (X e) (Icc p q))
    (hV : ∀ e ∈ C, ContinuousOn (V e) (Icc p q)) (x v : Pos) :
    ContinuousOn (fun u => cp_slabF ε U s w a σ C X V u x v) (Icc p q) := by
  unfold cp_slabF
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun e he => ?_)
  have hc : Continuous (cp_Psi ε U a w σ e) :=
    (cp_Psi_smooth hε hU a w σ e).continuous
  exact hc.comp_continuousOn ((continuousOn_id.prodMk ((hX e he).prodMk (hV e he))).prodMk
    continuousOn_const)

/-- Open slab: the one-slab sum is bounded by `C Λ s² / U`. -/
lemma cp_slabF_bound_Ico : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s : ℝ) (m : ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Λ R u : ℝ) (x v : Pos),
    cp_Slabs ε U w {m} σ σ' a → 1 + Real.log (2 + 4 * R / ε) ≤ Λ → ‖x‖ ≤ R →
    u ∈ Ico (σ m) (σ' m) → (∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) →
    |cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x v| ≤ C * Λ * s ^ 2 / U := by
  obtain ⟨Cd, hCd⟩ := cp_g_deriv
  refine ⟨max Cd 0, le_max_right _ _, ?_⟩
  intro ε U w s m σ σ' a 𝒞 X V Λ R u x v hS hΛ hx hu hXR
  have hε : 0 < ε := hS.pos.1
  have hU : 0 < U := hS.pos.2.2.2
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have hL : 0 ≤ Real.log (2 + 2 * R / ε) := by
    apply Real.log_nonneg
    have := div_nonneg (mul_nonneg two_pos.le hR) hε.le
    linarith
  have hlog : Real.log (2 + 2 * R / ε) ≤ Λ := by
    have h1 : Real.log (2 + 2 * R / ε) ≤ Real.log (2 + 4 * R / ε) := by
      apply Real.log_le_log
      · have := div_nonneg (mul_nonneg two_pos.le hR) hε.le
        linarith
      · have : 2 * R / ε ≤ 4 * R / ε := div_le_div_of_nonneg_right (by linarith) hε.le
        linarith
    linarith
  have hk := hCd ε U w s {m} σ σ' a 𝒞 X V hS u R x v 0 (Nat.zero_le _) hx
    (fun k hk e he => by
      rw [Finset.mem_singleton] at hk
      subst hk
      exact hXR e he)
  rw [norm_iteratedFDeriv_zero, cp_g_single m σ σ' a 𝒞 X V u x v hu] at hk
  simp only [pow_zero, inv_one, mul_one] at hk
  rw [Real.norm_eq_abs] at hk
  have hsU : 0 ≤ s ^ 2 * U⁻¹ := by positivity
  have key : Cd * Real.log (2 + 2 * R / ε) ≤ max Cd 0 * Λ := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left Cd 0) hL
    have h2 := mul_le_mul_of_nonneg_left hlog (le_max_right Cd 0)
    linarith
  calc |cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x v|
      ≤ Cd * s ^ 2 * Real.log (2 + 2 * R / ε) * U⁻¹ := hk
    _ = (Cd * Real.log (2 + 2 * R / ε)) * (s ^ 2 * U⁻¹) := by ring
    _ ≤ (max Cd 0 * Λ) * (s ^ 2 * U⁻¹) := mul_le_mul_of_nonneg_right key hsU
    _ = max Cd 0 * Λ * s ^ 2 / U := by ring

/-- Closed slab: the one-slab sum is bounded by the same constant on `[σ m, σ' m]`. -/
lemma cp_slabF_bound_Icc : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s : ℝ) (m : ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Λ R u : ℝ) (x v : Pos),
    cp_Slabs ε U w {m} σ σ' a → σ m < σ' m → 1 + Real.log (2 + 4 * R / ε) ≤ Λ → ‖x‖ ≤ R →
    (∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc (σ m) (σ' m))) →
    (∀ e ∈ 𝒞 m, ContinuousOn (V m e) (Icc (σ m) (σ' m))) →
    (∀ u ∈ Icc (σ m) (σ' m), ∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) →
    u ∈ Icc (σ m) (σ' m) →
    |cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x v| ≤ C * Λ * s ^ 2 / U := by
  obtain ⟨Cb, hCb0, hCb⟩ := cp_slabF_bound_Ico
  refine ⟨Cb, hCb0, ?_⟩
  intro ε U w s m σ σ' a 𝒞 X V Λ R u x v hS hlt hΛ hx hX hV hXR hu
  have hε : 0 < ε := hS.pos.1
  have hU : 0 < U := hS.pos.2.2.2
  set B := Cb * Λ * s ^ 2 / U with hB
  have hF : ContinuousOn (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) y x v)
      (Icc (σ m) (σ' m)) :=
    cp_slabF_contOn (s := s) (w := w) (a := a m) (σ := σ m) hε hU.ne' (𝒞 m) (X m) (V m) hX hV x v
  have hcl : IsClosed (Icc (σ m) (σ' m) ∩
      (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) y x v) ⁻¹' Metric.closedBall 0 B) :=
    hF.preimage_isClosed_of_isClosed isClosed_Icc Metric.isClosed_closedBall
  have hsub : Ioo (σ m) (σ' m) ⊆ Icc (σ m) (σ' m) ∩
      (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) y x v) ⁻¹' Metric.closedBall 0 B := by
    intro y hy
    refine ⟨Ioo_subset_Icc_self hy, ?_⟩
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hCb ε U w s m σ σ' a 𝒞 X V Λ R y x v hS hΛ hx (Ioo_subset_Ico_self hy)
      (fun e he => hXR y (Ioo_subset_Icc_self hy) e he)
  have hc := closure_minimal hsub hcl
  rw [closure_Ioo hlt.ne] at hc
  have hmem := (hc hu).2
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  exact hmem

end ChaosF.Proofs
