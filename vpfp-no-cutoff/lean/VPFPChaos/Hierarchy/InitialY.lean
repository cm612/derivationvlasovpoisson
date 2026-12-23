module

public import VPFPChaos.Hierarchy.InitMarg

/-!
# Initial estimate: pair sums and the time-zero weight (blueprint I1, parts (a) and (b))

This file proves the first two parts of the blueprint's `initial_Y_bound` on the whole space:

* `pair_g_sum_whole`: on a retained configuration (`¬ Disc`), the pair sum
  `|(2/N) ∑_{i<j≤k} g(x_i - x_j)| ≤ 2 c (1 + |A_0|) k`, uniformly in `N ≥ k`. The proof uses
  `g(x) = ε c / |x|` (so `|g| = c/|x|`), the bound `1/r ≤ 1 + Q(r)` for `r > D²` (`D = Dd N`), and the row
  bound `∑_j Q(r_ij) = N Q_i < N A_0` from `¬ Disc`.
* `wk_zero_le_whole`: at `t = 0` the weight `w_k = ω e^{λ_0 H_k}` is bounded by
  `|ω| e^{λ_0 ∑|v_i|²} e^{λ_0 · 2c(1+|A_0|) k}` on retained configurations.

Not in this file (not proved): the torus pair-sum bound (part (c)), the representation of the density of
`initMarg` and the Minkowski step in `(x, v)` (part (d)), and hence `initial_Y_bound` itself.
-/

@[expose] public section

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology VPFPChaos.Dynkin VPFPChaos
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Hierarchy

/-- On the whole space the distance `rd` is the Euclidean norm of the difference. -/
theorem rd_whole_norm (x y : Pos) : rd Geometry.whole x y = ‖x - y‖ := by
  simp [rd, Geometry.periods, Metric.infDist_singleton, dist_eq_norm]

/-- `1/r ≤ 1 + Q(r)` for `r > D²`, `D = Dd N`. -/
theorem inv_le_one_add_Qf (N : ℕ) [NeZero N] {r : ℝ} (hr : Dd N ^ 2 < r) :
    r⁻¹ ≤ 1 + Qf N r := by
  have hDpos := Dd_pos N
  have hrpos : 0 < r := lt_of_le_of_lt (sq_nonneg _) hr
  have hmpos : 0 < max r (Dd N) := lt_of_lt_of_le hrpos (le_max_left _ _)
  have hQ : Qf N r = ((max r (Dd N)) ^ 2)⁻¹ := by
    unfold Qf
    rw [Real.rpow_neg hmpos.le, Real.rpow_two]
  have hQnn : 0 ≤ Qf N r := Qf_nonneg N r
  rcases le_total r 1 with h1 | h1
  · have hm2 : (max r (Dd N)) ^ 2 ≤ r := by
      rcases le_total r (Dd N) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; nlinarith
    have hinv : r⁻¹ ≤ ((max r (Dd N)) ^ 2)⁻¹ := inv_anti₀ (by positivity) hm2
    rw [hQ]; linarith
  · have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith

/-- The pair-sum of `g` over the first `k` particles on the retained set is at most
`2 c (1 + |A_0|) k` on the whole space (uniform in `N`, `k ≤ N`, and the configuration). -/
theorem pair_g_sum_whole (I : Interaction) (hI : I.geom = .whole) (A0 : ℝ) (N : ℕ) [NeZero N]
    (z : Config N) (hz : ¬ Disc I.geom N A0 z) {k : ℕ} (hk : k ≤ N) :
    |(2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (Fin.castLE hk i)).1 - (z (Fin.castLE hk j)).1) else 0)| ≤
      2 * I.c * (1 + |A0|) * k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hc := I.c_pos
  have hdisc : ∀ a b : Fin N, a ≠ b → Dd N ^ 2 < rd I.geom (z a).1 (z b).1 := by
    intro a b hab
    by_contra h
    push_neg at h
    exact hz (Or.inr ⟨a, b, hab, h⟩)
  have hQi : ∀ a : Fin N, Qi I.geom N z a < A0 := by
    intro a
    by_contra h
    push_neg at h
    exact hz (Or.inl ⟨a, h⟩)
  have hgabs : ∀ a b : Fin N, a ≠ b →
      |I.g ((z a).1 - (z b).1)| = I.c * (rd I.geom (z a).1 (z b).1)⁻¹ := by
    intro a b hab
    have hrn : rd I.geom (z a).1 (z b).1 = ‖(z a).1 - (z b).1‖ := by
      rw [hI]; exact rd_whole_norm _ _
    have hpos : 0 < ‖(z a).1 - (z b).1‖ := by
      rw [← hrn]; exact lt_of_le_of_lt (sq_nonneg _) (hdisc a b hab)
    have hx : (z a).1 - (z b).1 ≠ 0 := norm_pos_iff.mp hpos
    rw [I.g_whole hI _ hx, hrn]
    rcases I.ε_eq with he | he <;> simp [he, abs_div, abs_of_pos hc, div_eq_mul_inv]
  set a : Fin k → Fin N := fun i => Fin.castLE hk i with ha
  set Q : Fin k → Fin k → ℝ := fun i j => Qf N (rd I.geom (z (a i)).1 (z (a j)).1) with hQdef
  have hterm : ∀ i j : Fin k,
      |(if i < j then I.g ((z (a i)).1 - (z (a j)).1) else 0)| ≤ I.c + I.c * Q i j := by
    intro i j
    have hQ0 : 0 ≤ Q i j := Qf_nonneg N _
    split_ifs with hij
    · have hne : a i ≠ a j := fun h => (ne_of_lt hij) (Fin.castLE_injective hk h)
      rw [hgabs _ _ hne]
      have := inv_le_one_add_Qf N (hdisc _ _ hne)
      have h2 : I.c * (rd I.geom (z (a i)).1 (z (a j)).1)⁻¹ ≤ I.c * (1 + Qf N (rd I.geom (z (a i)).1 (z (a j)).1)) :=
        mul_le_mul_of_nonneg_left this hc.le
      linarith [h2]
    · simp only [abs_zero]
      nlinarith
  -- row sums of Q over the first k labels are at most N |A_0|
  have hrow : ∀ i : Fin k, ∑ j : Fin k, Q i j ≤ N * |A0| := by
    intro i
    have hF : ∀ x : Fin N, 0 ≤ Qf N (rd I.geom (z (a i)).1 (z x).1) := fun x => Qf_nonneg N _
    calc ∑ j : Fin k, Q i j
        = ∑ x ∈ Finset.univ.image (Fin.castLE hk),
            Qf N (rd I.geom (z (a i)).1 (z x).1) := by
          rw [Finset.sum_image (fun x _ y _ h => Fin.castLE_injective hk h)]
      _ ≤ ∑ x : Fin N, Qf N (rd I.geom (z (a i)).1 (z x).1) :=
          Finset.sum_le_univ_sum_of_nonneg (fun x => hF x)
      _ = N * Qi I.geom N z (a i) := by
          unfold Qi
          rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
      _ ≤ N * |A0| := mul_le_mul_of_nonneg_left ((hQi (a i)).le.trans (le_abs_self _)) hN.le
  have hS : |∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (a i)).1 - (z (a j)).1) else 0)| ≤
      k * k * I.c + I.c * (k * (N * |A0|)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
    have hsum : ∑ i : Fin k, ∑ j : Fin k, (I.c + I.c * Q i j) =
        (k : ℝ) * (k * I.c) + I.c * ∑ i : Fin k, ∑ j : Fin k, Q i j := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    have hQtot : ∑ i : Fin k, ∑ j : Fin k, Q i j ≤ k * (N * |A0|) := by
      refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
      simp
    nlinarith [hQtot, hc]
  have hfin : (2 / (N : ℝ)) * (k * k * I.c + I.c * (k * (N * |A0|))) ≤
      2 * I.c * (1 + |A0|) * k := by
    have hXle : (k : ℝ) * k * I.c + I.c * (k * (N * |A0|)) ≤ I.c * (k * N) * (1 + |A0|) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_le_mul_of_nonneg_left hkN (mul_nonneg hk0 hc.le), abs_nonneg A0]
    calc (2 / (N : ℝ)) * (k * k * I.c + I.c * (k * (N * |A0|)))
        ≤ (2 / (N : ℝ)) * (I.c * (k * N) * (1 + |A0|)) :=
          mul_le_mul_of_nonneg_left hXle (by positivity)
      _ = 2 * I.c * (1 + |A0|) * k := by
          field_simp
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))]
  calc 2 / (N : ℝ) * |∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (a i)).1 - (z (a j)).1) else 0)|
      ≤ 2 / (N : ℝ) * (k * k * I.c + I.c * (k * (N * |A0|))) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ 2 * I.c * (1 + |A0|) * k := hfin


/-- **Weight at time zero (whole space).** On a retained configuration, the weight
`w_k(0) = ω e^{l_0 H_k}` of the first `k` particles is at most
`|ω| e^{l_0 ∑|v_i|²} e^{l_0 · 2c(1+|A_0|) k}`. -/
theorem wk_zero_le_whole (I : Interaction) (hI : I.geom = .whole) (A0 : ℝ) (N : ℕ) [NeZero N]
    (z : Config N) (hz : ¬ Disc I.geom N A0 z) {k : ℕ} (hk : k ≤ N) (hk0 : 0 < k)
    (l0 κ : ℝ) (hl0 : 0 ≤ l0) :
    wk I N hk0 l0 κ 0 (fun i => z (Fin.castLE hk i)) ≤
      |omegaFac I.geom hk0 (fun i => z (Fin.castLE hk i))| *
        Real.exp (l0 * ∑ i : Fin k, ‖(z (Fin.castLE hk i)).2‖ ^ 2) *
        Real.exp (l0 * (2 * I.c * (1 + |A0|) * k)) := by
  have hP := (abs_le.mp (pair_g_sum_whole I hI A0 N z hz hk)).2
  have hlam : lam l0 κ 0 = l0 := by simp [lam]
  have hexp : Real.exp (lam l0 κ 0 * Hk I N (fun i => z (Fin.castLE hk i))) ≤
      Real.exp (l0 * ∑ i : Fin k, ‖(z (Fin.castLE hk i)).2‖ ^ 2) *
        Real.exp (l0 * (2 * I.c * (1 + |A0|) * k)) := by
    rw [← Real.exp_add, hlam]
    apply Real.exp_le_exp.mpr
    have h2 := mul_le_mul_of_nonneg_left hP hl0
    unfold Hk
    nlinarith [h2]
  unfold wk
  calc omegaFac I.geom hk0 (fun i => z (Fin.castLE hk i)) *
        Real.exp (lam l0 κ 0 * Hk I N (fun i => z (Fin.castLE hk i)))
      ≤ |omegaFac I.geom hk0 (fun i => z (Fin.castLE hk i))| *
          Real.exp (lam l0 κ 0 * Hk I N (fun i => z (Fin.castLE hk i))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ |omegaFac I.geom hk0 (fun i => z (Fin.castLE hk i))| *
          (Real.exp (l0 * ∑ i : Fin k, ‖(z (Fin.castLE hk i)).2‖ ^ 2) *
            Real.exp (l0 * (2 * I.c * (1 + |A0|) * k))) :=
        mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ = _ := by ring

end VPFPChaos.Hierarchy
