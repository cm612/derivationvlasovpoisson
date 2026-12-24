module

public import ChaosF.Section3.Proofs.EncTest2
public import ChaosF.Section3.Proofs.RegBootVel
public import ChaosF.Section3.SparseDefs
public import ChaosF.Section3.RegularDefs

/-! # Part F, Section 3: the derivative of the test function along the flow (prefix `ec_`)

Compact support of `ec_theta`, the derivative functional `ec_G` of `ec_theta` along the transported mark
`Sparse.mark Hs 0 u (X u, V u)`, its three bounds, and the fundamental theorem of calculus along the flow. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 Set Filter Topology MeasureTheory Classical

lemma ec_theta_compact : HasCompactSupport ec_theta := by
  refine HasCompactSupport.intro (K := Metric.closedBall (0 : Phase) 10) (isCompact_closedBall _ _) ?_
  intro x hx
  apply ec_theta_zero
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact hx.le

/-- The derivative of `ec_theta` vanishes where `‖z‖ > 10`. -/
lemma ec_fderiv_zero {z : Phase} (hz : 10 < ‖z‖) : fderiv ℝ ec_theta z = 0 := by
  have hopen : IsOpen {x : Phase | 10 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hev : (fun x : Phase => ec_theta x) =ᶠ[𝓝 z] (fun _ : Phase => (0 : ℝ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) (fun x hx => ec_theta_zero (le_of_lt hx))
  have h2 : fderiv ℝ (fun x : Phase => ec_theta x) z = fderiv ℝ (fun _ : Phase => (0 : ℝ)) z :=
    Filter.EventuallyEq.fderiv_eq hev
  have h3 : fderiv ℝ (fun _ : Phase => (0 : ℝ)) z = 0 := fderiv_const_apply _
  exact h2.trans h3

/-- The functional `ec_G Hs Wr c z u a`: the derivative of `ec_theta (Wr⁻¹ • (z - c))` in the direction
`Wr⁻¹ • (-(u/Hs) • a, a)`, i.e. the derivative in `u` of the transported mark `z` with acceleration `a`. -/
noncomputable def ec_G (Hs Wr : ℝ) (c z : Phase) (u : ℝ) (a : Pos) : ℝ :=
  fderiv ℝ ec_theta (Wr⁻¹ • (z - c)) (Wr⁻¹ • ((-(u / Hs) • a, a) : Phase))

lemma ec_w_norm {Hs Wr u : ℝ} (a : Pos) (hHs : 0 < Hs) (hWr : 0 < Wr) (hu0 : 0 ≤ u) (hu : u ≤ 2 * Hs) :
    ‖Wr⁻¹ • ((-(u / Hs) • a, a) : Phase)‖ ≤ 2 * ‖a‖ / Wr := by
  have hWinv : 0 ≤ Wr⁻¹ := (inv_pos.2 hWr).le
  have hq0 : 0 ≤ u / Hs := div_nonneg hu0 hHs.le
  have hq2 : u / Hs ≤ 2 := by rw [div_le_iff₀ hHs]; linarith
  have e1 : ‖Wr⁻¹ • (-(u / Hs) • a)‖ = Wr⁻¹ * ((u / Hs) * ‖a‖) := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hWinv, Real.norm_of_nonneg hq0]
  have e2 : ‖Wr⁻¹ • a‖ = Wr⁻¹ * ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hWinv]
  rw [Prod.smul_mk, Prod.norm_def]
  dsimp only
  rw [e1, e2]
  apply max_le
  · have h1 : (u / Hs) * ‖a‖ ≤ 2 * ‖a‖ := mul_le_mul_of_nonneg_right hq2 (norm_nonneg _)
    have h2 : Wr⁻¹ * ((u / Hs) * ‖a‖) ≤ Wr⁻¹ * (2 * ‖a‖) := mul_le_mul_of_nonneg_left h1 hWinv
    calc Wr⁻¹ * ((u / Hs) * ‖a‖) ≤ Wr⁻¹ * (2 * ‖a‖) := h2
      _ = 2 * ‖a‖ / Wr := by ring
  · have h2 : Wr⁻¹ * ‖a‖ ≤ Wr⁻¹ * (2 * ‖a‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a]) hWinv
    calc Wr⁻¹ * ‖a‖ ≤ Wr⁻¹ * (2 * ‖a‖) := h2
      _ = 2 * ‖a‖ / Wr := by ring

/-- First bound: `|G| ≤ 2 L ‖a‖ / Wr` for `0 ≤ u ≤ 2 Hs`. -/
lemma ec_G_bound_one {L Hs Wr u : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L) (c z : Phase) (a : Pos)
    (hHs : 0 < Hs) (hWr : 0 < Wr) (hu0 : 0 ≤ u) (hu : u ≤ 2 * Hs) :
    ‖ec_G Hs Wr c z u a‖ ≤ 2 * L / Wr * ‖a‖ := by
  have h1 : ‖ec_G Hs Wr c z u a‖ ≤ L * ‖Wr⁻¹ • ((-(u / Hs) • a, a) : Phase)‖ := by
    unfold ec_G
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))
  calc ‖ec_G Hs Wr c z u a‖ ≤ L * ‖Wr⁻¹ • ((-(u / Hs) • a, a) : Phase)‖ := h1
    _ ≤ L * (2 * ‖a‖ / Wr) := mul_le_mul_of_nonneg_left (ec_w_norm a hHs hWr hu0 hu) hL0
    _ = 2 * L / Wr * ‖a‖ := by ring

/-- Second bound (Lipschitz in the position): `|G z - G z'| ≤ 2 (L2 + 2 L) min(‖z - z'‖, Wr) ‖a‖ / Wr²`. -/
lemma ec_G_bound_two {L L2 Hs Wr u : ℝ} (hL0 : 0 ≤ L) (hL2_0 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2 : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖) (c z z' : Phase) (a : Pos)
    (hHs : 0 < Hs) (hWr : 0 < Wr) (hu0 : 0 ≤ u) (hu : u ≤ 2 * Hs) :
    ‖ec_G Hs Wr c z u a - ec_G Hs Wr c z' u a‖ ≤ 2 * (L2 + 2 * L) * min ‖z - z'‖ Wr / Wr ^ 2 * ‖a‖ := by
  set w : Phase := Wr⁻¹ • ((-(u / Hs) • a, a) : Phase) with hw
  set d : ℝ := ‖z - z'‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hYY : ‖Wr⁻¹ • (z - c) - Wr⁻¹ • (z' - c)‖ = Wr⁻¹ * d := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hWr).le]
    congr 2; abel
  have hop : ‖fderiv ℝ ec_theta (Wr⁻¹ • (z - c)) - fderiv ℝ ec_theta (Wr⁻¹ • (z' - c))‖ ≤
      min (L2 * (Wr⁻¹ * d)) (2 * L) := by
    apply le_min
    · rw [← hYY]; exact hL2 _ _
    · exact (norm_sub_le _ _).trans (by linarith [hL (Wr⁻¹ • (z - c)), hL (Wr⁻¹ • (z' - c))])
  have hmin : min (L2 * (Wr⁻¹ * d)) (2 * L) ≤ (L2 + 2 * L) * min d Wr * Wr⁻¹ := by
    rcases le_total d Wr with h | h
    · rw [min_eq_left h]
      have hA : L2 * (Wr⁻¹ * d) ≤ (L2 + 2 * L) * d * Wr⁻¹ := by
        have : 0 ≤ 2 * L * (d * Wr⁻¹) :=
          mul_nonneg (mul_nonneg (by norm_num) hL0) (mul_nonneg hd0 (inv_pos.2 hWr).le)
        nlinarith
      exact (min_le_left _ _).trans hA
    · rw [min_eq_right h]
      have hWinv : Wr * Wr⁻¹ = 1 := mul_inv_cancel₀ hWr.ne'
      have hA : 2 * L ≤ (L2 + 2 * L) * Wr * Wr⁻¹ := by
        rw [mul_assoc, hWinv, mul_one]; linarith
      exact (min_le_right _ _).trans hA
  have hG : ec_G Hs Wr c z u a - ec_G Hs Wr c z' u a =
      (fderiv ℝ ec_theta (Wr⁻¹ • (z - c)) - fderiv ℝ ec_theta (Wr⁻¹ • (z' - c))) w := by
    unfold ec_G
    rfl
  rw [hG]
  have hwn : ‖w‖ ≤ 2 * ‖a‖ / Wr := ec_w_norm a hHs hWr hu0 hu
  calc ‖(fderiv ℝ ec_theta (Wr⁻¹ • (z - c)) - fderiv ℝ ec_theta (Wr⁻¹ • (z' - c))) w‖
      ≤ ‖fderiv ℝ ec_theta (Wr⁻¹ • (z - c)) - fderiv ℝ ec_theta (Wr⁻¹ • (z' - c))‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (L2 + 2 * L) * min d Wr * Wr⁻¹ * (2 * ‖a‖ / Wr) :=
        mul_le_mul (hop.trans hmin) hwn (norm_nonneg _)
          (mul_nonneg (mul_nonneg (by linarith) (le_min hd0 hWr.le)) (inv_pos.2 hWr).le)
    _ = 2 * (L2 + 2 * L) * min d Wr / Wr ^ 2 * ‖a‖ := by
        field_simp

/-- Third bound: `G = 0` if `‖z - c‖ > 10 Wr`. -/
lemma ec_G_zero {Hs Wr u : ℝ} (c z : Phase) (a : Pos) (hWr : 0 < Wr) (hfar : 10 * Wr < ‖z - c‖) :
    ec_G Hs Wr c z u a = 0 := by
  unfold ec_G
  have h10 : 10 < ‖Wr⁻¹ • (z - c)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hWr).le, inv_mul_eq_div, lt_div_iff₀ hWr]
    linarith
  rw [ec_fderiv_zero h10]
  rfl

/-- The transported mark `Sparse.mark Hs 0 u (X u, V u)` has derivative `(-(u/Hs) a, a)` when `X' = V`, `V' = a`. -/
lemma ec_mark_deriv {Hs : ℝ} {T : ℝ} {X V a : ℝ → Pos}
    (hX : ∀ u ∈ Icc 0 T, HasDerivWithinAt X (V u) (Icc 0 T) u)
    (hV : ∀ u ∈ Icc 0 T, HasDerivWithinAt V (a u) (Icc 0 T) u) {u : ℝ} (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => Sparse.mark Hs 0 u (X u, V u)) ((-(u / Hs) • a u, a u) : Phase) (Icc 0 T) u := by
  have hu' : HasDerivWithinAt (fun u : ℝ => u - 0) 1 (Icc 0 T) u :=
    ((hasDerivAt_id u).sub_const 0).hasDerivWithinAt
  have hA : HasDerivWithinAt (fun u => (u - 0) • V u) ((u - 0) • a u + (1 : ℝ) • V u) (Icc 0 T) u :=
    hu'.smul (hV u hu)
  have hB : HasDerivWithinAt (fun u => X u - (u - 0) • V u)
      (V u - ((u - 0) • a u + (1 : ℝ) • V u)) (Icc 0 T) u := (hX u hu).sub hA
  have hC : HasDerivWithinAt (fun u => Hs⁻¹ • (X u - (u - 0) • V u))
      (Hs⁻¹ • (V u - ((u - 0) • a u + (1 : ℝ) • V u))) (Icc 0 T) u := hB.const_smul Hs⁻¹
  have hD := hC.prodMk (hV u hu)
  refine hD.congr_deriv ?_
  refine Prod.ext ?_ rfl
  simp only [one_smul, sub_zero]
  module

/-- The derivative of the test function along the flow, in the abstract form. -/
lemma ec_deriv_abs {Hs Wr T : ℝ} {c : Phase} {X V a : ℝ → Pos}
    (hX : ∀ u ∈ Icc 0 T, HasDerivWithinAt X (V u) (Icc 0 T) u)
    (hV : ∀ u ∈ Icc 0 T, HasDerivWithinAt V (a u) (Icc 0 T) u) {u : ℝ} (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)))
      (ec_G Hs Wr c (Sparse.mark Hs 0 u (X u, V u)) u (a u)) (Icc 0 T) u := by
  have hZ := ec_mark_deriv (Hs := Hs) hX hV hu
  have hY : HasDerivWithinAt (fun u => Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c))
      (Wr⁻¹ • ((-(u / Hs) • a u, a u) : Phase)) (Icc 0 T) u := (hZ.sub_const c).const_smul Wr⁻¹
  have hE : HasFDerivAt ec_theta (fderiv ℝ ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)))
      (Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)) :=
    (ec_theta_contDiff.differentiable (by norm_num) _).hasFDerivAt
  exact hE.comp_hasDerivWithinAt u hY

/-- The fundamental theorem of calculus along the flow, in the abstract form. -/
lemma ec_integral_abs {Hs Wr T s t : ℝ} {c : Phase} {X V a : ℝ → Pos}
    (hX : ∀ u ∈ Icc 0 T, HasDerivWithinAt X (V u) (Icc 0 T) u)
    (hV : ∀ u ∈ Icc 0 T, HasDerivWithinAt V (a u) (Icc 0 T) u)
    (ha : ContinuousOn a (Icc 0 T)) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ∫ u in s..t, ec_G Hs Wr c (Sparse.mark Hs 0 u (X u, V u)) u (a u) =
      ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 t (X t, V t) - c)) -
        ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 s (X s, V s) - c)) := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have hF : ∀ u ∈ Icc s t, HasDerivWithinAt (fun u => ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)))
      (ec_G Hs Wr c (Sparse.mark Hs 0 u (X u, V u)) u (a u)) (Icc 0 T) u :=
    fun u hu => ec_deriv_abs hX hV (hsub hu)
  have hcont : ContinuousOn (fun u => ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c))) (Icc s t) :=
    fun u hu => (hF u hu).continuousWithinAt.mono hsub
  have hderiv : ∀ x ∈ Ioo s t, HasDerivAt (fun u => ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)))
      (ec_G Hs Wr c (Sparse.mark Hs 0 x (X x, V x)) x (a x)) x := by
    intro x hx
    exact (hF x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds (by linarith [hx.1, hs.1]) (by linarith [hx.2, ht.2]))
  have hZc : ContinuousOn (fun u => Sparse.mark Hs 0 u (X u, V u)) (Icc s t) :=
    fun u hu => (ec_mark_deriv hX hV (hsub hu)).continuousWithinAt.mono hsub
  have hY : ContinuousOn (fun u => Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)) (Icc s t) :=
    fun u hu => (((ec_mark_deriv hX hV (hsub hu)).sub_const c).const_smul Wr⁻¹).continuousWithinAt.mono hsub
  have hfd : ContinuousOn (fun u => fderiv ℝ ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c))) (Icc s t) :=
    (ec_theta_contDiff.continuous_fderiv (by norm_num)).comp_continuousOn hY
  have hW : ContinuousOn (fun u => Wr⁻¹ • ((-(u / Hs) • a u, a u) : Phase)) (Icc s t) := by
    have hq : ContinuousOn (fun u : ℝ => -(u / Hs)) (Icc s t) :=
      (continuousOn_id.div_const Hs).neg
    have hpair : ContinuousOn (fun u => ((-(u / Hs) • a u, a u) : Phase)) (Icc s t) :=
      (hq.smul (ha.mono hsub)).prodMk (ha.mono hsub)
    exact hpair.const_smul Wr⁻¹
  have hint : IntervalIntegrable (fun u => ec_G Hs Wr c (Sparse.mark Hs 0 u (X u, V u)) u (a u)) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hfd.clm_apply hW
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont hderiv hint

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The test function along a physical trajectory: derivative in `u` of `ec_theta` at the transported mark of label `j`. -/
lemma ec_phys_deriv (D : Block N) (hD : D.Physical T pad f) (j : Fin N) (Hs Wr : ℝ) (c : Phase) {u : ℝ}
    (hu : u ∈ Icc 0 D.tf) :
    HasDerivWithinAt (fun u => ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (D.γ u j) - c)))
      (ec_G Hs Wr c (Sparse.mark Hs 0 u (D.γ u j)) u (charge N • ∑ i ∈ Finset.univ.erase j,
        coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1))) (Icc 0 D.tf) u := by
  have hX : ∀ u ∈ Icc 0 D.tf, HasDerivWithinAt (fun u => (D.γ u j).1) ((D.γ u j).2) (Icc 0 D.tf) u :=
    fun u hu => hD.system.position j (Finset.mem_univ _) u hu
  have hV : ∀ u ∈ Icc 0 D.tf, HasDerivWithinAt (fun u => (D.γ u j).2) (charge N • ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1)) (Icc 0 D.tf) u :=
    fun u hu => (hD.system.velocity j (Finset.mem_univ _) u hu).congr_deriv (by simp)
  exact ec_deriv_abs (X := fun u => (D.γ u j).1) (V := fun u => (D.γ u j).2)
    (a := fun u => charge N • ∑ i ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1))
    hX hV hu

/-- The fundamental theorem of calculus along a physical trajectory. -/
lemma ec_phys_integral (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (j : Fin N) (Hs Wr : ℝ) (c : Phase)
    {s t : ℝ} (hs : s ∈ Icc 0 D.tf) (ht : t ∈ Icc 0 D.tf) (hst : s ≤ t) :
    ∫ u in s..t, ec_G Hs Wr c (Sparse.mark Hs 0 u (D.γ u j)) u (charge N • ∑ i ∈ Finset.univ.erase j,
        coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1)) =
      ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 t (D.γ t j) - c)) -
        ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 s (D.γ s j) - c)) := by
  have hX : ∀ u ∈ Icc 0 D.tf, HasDerivWithinAt (fun u => (D.γ u j).1) ((D.γ u j).2) (Icc 0 D.tf) u :=
    fun u hu => hD.system.position j (Finset.mem_univ _) u hu
  have hV : ∀ u ∈ Icc 0 D.tf, HasDerivWithinAt (fun u => (D.γ u j).2) (charge N • ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1)) (Icc 0 D.tf) u :=
    fun u hu => (hD.system.velocity j (Finset.mem_univ _) u hu).congr_deriv (by simp)
  exact ec_integral_abs (X := fun u => (D.γ u j).1) (V := fun u => (D.γ u j).2)
    (a := fun u => charge N • ∑ i ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1))
    hX hV (rbv_force_cont hD hN j) hs ht hst

end ChaosF.Proofs
