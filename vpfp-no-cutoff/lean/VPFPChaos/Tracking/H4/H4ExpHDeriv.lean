module

public import VPFPChaos.Tracking.H4.H4TransportEnergy
public import VPFPChaos.Hierarchy.WeightReg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# H4 energy support: derivatives of the exponential energy weight

Partial proof support toward `trkH4_Yineq`: time, position and velocity
derivatives of `exp (lam s * 𝔥_k)` and the velocity Laplacian identity
`Δ_v exp(lam 𝔥_k) = exp(lam 𝔥_k) * (6 lam + 4 lam² |v_i|²)`.

Main declarations: `trkH4_expH_time_hasDerivAt`,
`trkH4_expH_x_hasFDerivAt`, `trkH4_expH_v_hasFDerivAt`,
`trkH4_expH_v_laplacian`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Time derivative of the weighted exponential along `trkH4_lamODE`. -/
lemma trkH4_expH_time_hasDerivAt {φ : Pos → ℝ} {N k : ℕ} {lam : ℝ → ℝ} {T : ℝ}
    (hlam : trkH4_lamODE lam T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (z : Fin k → Phase) :
    HasDerivAt (fun r : ℝ => Real.exp (lam r * trkH4_Hk φ N k z))
      (Real.exp (lam s * trkH4_Hk φ N k z) *
        (-64 * (lam s) ^ 2 * trkH4_Hk φ N k z)) s := by
  have h1 : HasDerivAt (fun r : ℝ => lam r * trkH4_Hk φ N k z)
      ((-64 * (lam s) ^ 2) * trkH4_Hk φ N k z) s :=
    (hlam.2 s hs).mul_const (trkH4_Hk φ N k z)
  have h2 := h1.exp
  convert h2 using 1

/-- Position derivative of `exp(lam s 𝔥_k)` in the `i`-th position. -/
lemma trkH4_expH_x_hasFDerivAt {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ)
    (N : ℕ) (hN : 1 ≤ N) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ≠ 0) (lam _s : ℝ) :
    HasFDerivAt (fun x : Pos =>
        Real.exp (lam * trkH4_Hk φ N k (Function.update z i (x, (z i).2))))
      (innerSL ℝ (((Real.exp (lam * trkH4_Hk φ N k z) * lam) *
        (-2 : ℝ)) • trkH4_internalForce φ N z i)) (z i).1 := by
  have hH := trkH4_Hk_x_hasFDerivAt hφ N hN z i hne
  have hlin : HasFDerivAt (fun x : Pos =>
      lam * trkH4_Hk φ N k (Function.update z i (x, (z i).2)))
      ((lam * (-2 : ℝ)) • innerSL ℝ (trkH4_internalForce φ N z i)) (z i).1 := by
    simpa [map_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hH.const_mul lam
  have hExp := hlin.exp
  convert hExp using 1
  ext u
  simp [innerSL_apply_apply]
  ring

/-- Velocity derivative of `exp(lam s 𝔥_k)` in the `i`-th velocity. -/
lemma trkH4_expH_v_hasFDerivAt {φ : Pos → ℝ} (N : ℕ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) (lam _s : ℝ) :
    HasFDerivAt (fun v : Pos =>
        Real.exp (lam * trkH4_Hk φ N k (Function.update z i ((z i).1, v))))
      (innerSL ℝ (((Real.exp (lam * trkH4_Hk φ N k z) * lam) * 2) • (z i).2)) (z i).2 := by
  have hH := trkH4_Hk_v_hasFDerivAt (φ := φ) N z i
  have hlin : HasFDerivAt (fun v : Pos =>
      lam * trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
      ((lam * 2) • innerSL ℝ ((z i).2)) (z i).2 := by
    simpa [map_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hH.const_mul lam
  have hExp := hlin.exp
  convert hExp using 1
  ext u
  simp [innerSL_apply_apply]
  ring

/-- Moving only the velocity of particle `i` preserves the potential part of
`𝔥_k`, so `𝔥_k` changes by `‖v‖² - ‖(z i).2‖²`. -/
lemma trkH4_Hk_v_update_eq {φ : Pos → ℝ} (N : ℕ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    trkH4_Hk φ N k (Function.update z i ((z i).1, v)) =
      trkH4_Hk φ N k z - ‖(z i).2‖ ^ 2 + ‖v‖ ^ 2 := by
  unfold trkH4_Hk
  have hfst : ∀ a : Fin k,
      (Function.update z i ((z i).1, v) a).1 = (z a).1 := by
    intro a
    by_cases h : a = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hvel : ∀ w : Pos, ∑ a : Fin k, ‖(Function.update z i ((z i).1, w) a).2‖ ^ 2
      = ‖w‖ ^ 2 + ∑ a ∈ Finset.univ.erase i, ‖(z a).2‖ ^ 2 := by
    intro w
    rw [← Finset.add_sum_erase Finset.univ
      (f := fun a => ‖(Function.update z i ((z i).1, w) a).2‖ ^ 2)
      (a := i) (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  have hbase : ∑ a : Fin k, ‖(z a).2‖ ^ 2 =
      ‖(z i).2‖ ^ 2 + ∑ a ∈ Finset.univ.erase i, ‖(z a).2‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (f := fun a => ‖(z a).2‖ ^ 2)
      (a := i) (Finset.mem_univ i)]
  have hpot : ∑ a, ∑ b, (if a < b then
      trkH4_g φ (trkH4_a N) ((Function.update z i ((z i).1, v) a).1 -
        (Function.update z i ((z i).1, v) b).1) else 0)
      = ∑ a, ∑ b, (if a < b then
        trkH4_g φ (trkH4_a N) ((z a).1 - (z b).1) else 0) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hfst a, hfst b]
  rw [hvel v, hbase, hpot]
  ring

/-- Velocity Laplacian of `exp(lam 𝔥_k)`. -/
lemma trkH4_expH_v_laplacian {φ : Pos → ℝ} (N : ℕ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) (lam _s : ℝ) :
    Laplacian.laplacian (fun v : Pos =>
        Real.exp (lam * trkH4_Hk φ N k (Function.update z i ((z i).1, v))))
      (z i).2
      = Real.exp (lam * trkH4_Hk φ N k z) *
          (6 * lam + 4 * lam ^ 2 * ‖(z i).2‖ ^ 2) := by
  let C : ℝ := Real.exp (lam * (trkH4_Hk φ N k z - ‖(z i).2‖ ^ 2))
  have hfun : (fun v : Pos =>
      Real.exp (lam * trkH4_Hk φ N k (Function.update z i ((z i).1, v))))
      = fun v : Pos => C * Real.exp (lam * ‖v‖ ^ 2) := by
    funext v
    rw [trkH4_Hk_v_update_eq]
    dsimp [C]
    rw [show lam * (trkH4_Hk φ N k z - ‖(z i).2‖ ^ 2 + ‖v‖ ^ 2)
        = lam * (trkH4_Hk φ N k z - ‖(z i).2‖ ^ 2) + lam * ‖v‖ ^ 2 by ring,
      Real.exp_add]
  rw [hfun]
  have hlap := VPFPChaos.Hierarchy.gaussC_lap C lam (z i).2
  rw [hlap]
  dsimp [C]
  rw [← Real.exp_add]
  ring_nf

end VPFPChaos.Tracking.H4
