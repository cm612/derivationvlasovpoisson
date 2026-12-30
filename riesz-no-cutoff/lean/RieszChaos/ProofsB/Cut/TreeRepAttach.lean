module

public import RieszChaos.ProofsB.Cut.TreeRepSquare

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal

/-- Attach other blocks to a repeated actual prediction by estimating the
joint first moment of each shell with the attached blocks still present. -/
theorem cut_tree_rep_attach (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (i j : Fin N) (hij : i ≠ j)
    (μ : Measure (Config N)) (W : Config N → ℝ≥0∞) (hW : Measurable W)
    (B : ℝ≥0∞) (A : ℝ) (hA : 0 ≤ A) :
    let I := Finset.range (Nat.log 2 N + 2)
    let R := signRstar D.row N
    let h := signH D.row N
    let r := fun k : ℕ => R/(2:ℝ)^k
    let d : ℝ := D.row.d
    let K := fun k Z => ∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z
    (∀ᵐ Z ∂μ, ∀ k ∈ I, K k Z ≤ A * (r k)^(-1+d)) →
    (∀ k ∈ I, (∫⁻ Z, ENNReal.ofReal (K k Z) * W Z ∂μ) ≤
      ENNReal.ofReal (h * (r k)^(1+d)) * B) →
    (∫⁻ Z, ENNReal.ofReal ((∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|)^2) * W Z ∂μ) ≤
      ENNReal.ofReal ((I.card:ℝ)^2 * A * h * R^(2*d)) * B := by
  intro I R h r d K hg hmass
  have hK (k : ℕ) (_ : k ∈ I) : Measurable (K k) :=
    cut_tree_shell_impulse_meas D n N s i j (r k) hN
  have hR := signRstar_pos D.row hN
  have hh := (signH_pos D.row hN).le
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  let c := fun k => A*(r k)^(-1+d)
  have hc (k : ℕ) : 0 ≤ c k := by dsimp [c]; positivity
  have hKn (k : ℕ) (Z : Config N) : 0 ≤ K k Z :=
    intervalIntegral.integral_nonneg hh (fun u _ => by unfold cut_tree_shell_raw; split <;> positivity)
  let Q := fun k Z => ENNReal.ofReal (c k) * (ENNReal.ofReal (K k Z) * W Z)
  have hQ (k) (hk : k ∈ I) : Measurable (Q k) :=
    measurable_const.mul ((hK k hk).ennreal_ofReal.mul hW)
  calc
    _ ≤ ∫⁻ Z, ENNReal.ofReal (I.card:ℝ) * (∑ k ∈ I, Q k Z) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hg] with Z hZ
      have hz := ENNReal.ofReal_le_ofReal (cut_tree_rep_square D n N s hN hs i j hij Z A hZ)
      refine (mul_le_mul' hz le_rfl).trans_eq ?_
      change ENNReal.ofReal ((I.card:ℝ)*∑ k ∈ I, c k*K k Z) * W Z = _
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun k _ =>
        mul_nonneg (hc k) (hKn k Z)), mul_assoc, Finset.sum_mul]
      simp only [Q, ENNReal.ofReal_mul (hc _), mul_assoc]
    _ = ENNReal.ofReal (I.card:ℝ) * ∑ k ∈ I, ∫⁻ Z, Q k Z ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ hQ),lintegral_finsetSum _ hQ]
    _ ≤ ENNReal.ofReal (I.card:ℝ) *
        ∑ _k ∈ I, ENNReal.ofReal (A*h*R^(2*d)) * B := by
      gcongr with k hk
      have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
      have hr' : r k ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
      dsimp only [Q]
      have hw : Measurable (fun Z => ENNReal.ofReal (K k Z) * W Z) :=
        (hK k hk).ennreal_ofReal.mul hW
      rw [lintegral_const_mul _ hw]
      refine (mul_le_mul' le_rfl (hmass k hk)).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hc k)]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have heq : c k * (h * r k^(1+d)) = A*h*r k^(2*d) := by
        dsimp [c]
        rw [show 2*d = (-1+d)+(1+d) by ring, Real.rpow_add (hr k) (-1+d) (1+d)]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hr k).le hr' (by positivity)) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast I.card,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (I.card:ℝ)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end RieszChaos.ProofsB
