module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S3Product.Parameter
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import CoulombCutoff.Short.S4Average.VisitH
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Short.S4Average.WeightDerivAux2
public import CoulombCutoff.Short.S4Average.WeightDerivAux3

/-!
# Derivative of the weights

Realises rev4 L636-645 (node A.S4.14; R4.4.14): with parameter `A`, `max_i |v_i| ≲_A p` (exponential
moment), and
`|𝔇_N w_i| ≲ τ⁻¹ + τ p M/r₀ + p/m ≲ N^{0.474}` ("translation and integration by parts in `I` cost
`O(I/τ)`, differentiating in velocity costs `C τ log²N/r₀` times `I`, the spatial term in `H` has
logarithmic gradient `≤ C/m`; by `eq:force`").
Lean form: along any particle flow `Φ` of `K_ε`, outside a set of parameter `A`, every `w_i` has a
derivative along the flow (`HasDNDerivAt`) bounded by `C_A (log N)^κ (τ⁻¹ + τ p M/r₀ + p/m)`;
the comparison `τ⁻¹ + τ p M/r₀ + p/m ≲ N^{0.474}` is `averaging_exponent_inequalities`
(A.S4.24).  `𝔇_N w_i = 0` where `w_i ∈ {0,1}` is a separate deterministic statement
(`DN_weight_eq_zero`), used in A.S4.23.
Differs from the paper: existence of the derivative is asserted (the paper's "understood almost
everywhere" is not needed for `w_i`, which is `C¹` in `Z` since `E ∈ C²_b`).

Main declarations: `DN_weight_le`, `DN_weight_eq_zero`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `χ` is quadratically flat at its extremal values: there is `K` with
`|χ x - χ x₀| ≤ K (x - x₀)²` whenever `χ x₀ ∈ {0, 1}` (such `x₀` is a global extremum of the
non-increasing profile with values in `[0,1]`, so `χ'(x₀) = 0`; `χ'` is `C¹` with compact support,
hence Lipschitz; mean value theorem). -/
theorem profile_quadratic_at {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x₀ : ℝ, (χ x₀ = 0 ∨ χ x₀ = 1) → ∀ x : ℝ, |χ x - χ x₀| ≤ K * (x - x₀) ^ 2 := by
  have hd : Differentiable ℝ χ := hχ.contDiff.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv χ) := by
    have := (contDiff_succ_iff_deriv (n := 1) (𝕜 := ℝ) (f := χ)).1 (by norm_num; exact hχ.contDiff)
    exact this.2.2
  have hsupp : HasCompactSupport (deriv χ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun x hx => ?_
    rcases not_and_or.1 (show ¬ (1 ≤ x ∧ x ≤ 2) from hx) with h | h
    · have hx1 : x < 1 := not_le.1 h
      have : χ =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx1) fun y hy => hχ.eq_one y (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have hx2 : 2 < x := not_le.1 h
      have : χ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx2) fun y hy => hχ.eq_zero y (le_of_lt hy)
      rw [this.deriv_eq]; simp
  obtain ⟨L, hL⟩ := hd1.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have h0 : ∀ y, 0 ≤ χ y := fun y => by
    by_cases h : y ≤ 2
    · have := hχ.antitone h
      rwa [hχ.eq_zero 2 le_rfl] at this
    · exact (hχ.eq_zero y (by linarith)).symm ▸ le_rfl
  have h1 : ∀ y, χ y ≤ 1 := fun y => by
    by_cases h : y ≤ 1
    · rw [hχ.eq_one y h]
    · have := hχ.antitone (not_le.mp h).le
      rwa [hχ.eq_one 1 le_rfl] at this
  refine ⟨L, L.coe_nonneg, fun x₀ hx₀ x => ?_⟩
  have hder0 : deriv χ x₀ = 0 := by
    rcases hx₀ with h | h
    · have hmin : IsLocalMin χ x₀ :=
        Filter.Eventually.of_forall fun y => by simp only [h]; exact h0 y
      exact hmin.deriv_eq_zero
    · have hmax : IsLocalMax χ x₀ :=
        Filter.Eventually.of_forall fun y => by simp only [h]; exact h1 y
      exact hmax.deriv_eq_zero
  have hbound : ∀ ξ ∈ Set.uIcc x₀ x, ‖deriv χ ξ‖ ≤ L * |x - x₀| := by
    intro ξ hξ
    have h1 : ‖deriv χ ξ - deriv χ x₀‖ ≤ L * ‖ξ - x₀‖ := by
      have := hL.dist_le_mul ξ x₀
      simpa [dist_eq_norm] using this
    rw [hder0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [Real.norm_eq_abs]
    rcases le_total x₀ x with hle | hle
    · rw [Set.uIcc_of_le hle] at hξ
      rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg (by linarith [hξ.1, hξ.2])]
      linarith [hξ.2]
    · rw [Set.uIcc_of_ge hle] at hξ
      rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos (by linarith [hξ.1, hξ.2])]
      linarith [hξ.1]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := χ) (f' := deriv χ)
    (s := Set.uIcc x₀ x) (C := L * |x - x₀|) (fun ξ _ => (hd ξ).hasDerivAt.hasDerivWithinAt)
    hbound (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |χ x - χ x₀| ≤ L * |x - x₀| * |x - x₀| := this
    _ = L * (x - x₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- A function that is Lipschitz at `0` composed with `χ (D⁻¹ ·)` has derivative `0` at `0` when
`χ (D⁻¹ g 0) ∈ {0, 1}` (`profile_quadratic_at`: the increment is `O(s²) = o(s)`). -/
theorem hasDerivAt_profile_comp_flat {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (g : ℝ → ℝ) (D L δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ s : ℝ, |s| < δ → |g s - g 0| ≤ L * |s|)
    (h0 : χ (D⁻¹ * g 0) = 0 ∨ χ (D⁻¹ * g 0) = 1) :
    HasDerivAt (fun s => χ (D⁻¹ * g s)) 0 0 := by
  obtain ⟨K, hK0, hK⟩ := profile_quadratic_at hχ
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℝ => χ (D⁻¹ * g (0 + h)) - χ (D⁻¹ * g 0) - h • (0 : ℝ)) =O[nhds 0]
      fun h : ℝ => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (K * (D⁻¹ * L) ^ 2) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [zero_add, smul_zero, sub_zero, Real.norm_eq_abs]
    have h1 := hK _ h0 (D⁻¹ * g s)
    have h2 : |D⁻¹ * g s - D⁻¹ * g 0| ≤ |D⁻¹ * L| * |s| := by
      calc |D⁻¹ * g s - D⁻¹ * g 0| = |D⁻¹| * |g s - g 0| := by rw [← mul_sub, abs_mul]
        _ ≤ |D⁻¹| * (|L| * |s|) := mul_le_mul_of_nonneg_left
            ((hg s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)))
            (abs_nonneg _)
        _ = |D⁻¹ * L| * |s| := by rw [abs_mul]; ring
    refine h1.trans ?_
    have h3 : (D⁻¹ * g s - D⁻¹ * g 0) ^ 2 ≤ (|D⁻¹ * L| * |s|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc K * (D⁻¹ * g s - D⁻¹ * g 0) ^ 2 ≤ K * (|D⁻¹ * L| * |s|) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hK0
      _ = K * (D⁻¹ * L) ^ 2 * |s ^ 2| := by
          have : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
          rw [this, mul_pow, sq_abs, sq_abs]; ring
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

section FlowLip

open Set

/-- Joint Lipschitz bound of the characteristics in target time, start time and start point
(`dist_le_stab`, `comp_aux`, `continuous_aux`). -/
theorem char_joint_lip {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (h : IsVlasovCharacteristic ω f φ) {B ρ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (-B) B, ∀ r' ∈ Icc (-B) B, ∀ a ∈ Icc (-B) B, ∀ b ∈ Icc (-B) B,
      ∀ w z : Phase, ‖w‖ ≤ ρ → ‖z‖ ≤ ρ →
      dist (φ r a w) (φ r' b z) ≤ M * (dist w z + |a - b| + |r - r'|) := by
  obtain ⟨M₁, hM₁⟩ := h.dist_le_stab hf hB hρ
  -- norm bound on `φ r b z`
  have hcont := h.continuous_aux hf
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ r ∈ Icc (-B) B, ∀ b ∈ Icc (-B) B, ‖φ r b 0‖ ≤ K := by
    have hc : IsCompact ((Icc (-B) B) ×ˢ (Icc (-B) B) : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => φ p.1 p.2 0)
      (hcont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2, (0 : Phase)))).continuousOn
    exact ⟨K, fun r hr b hb => hK (r, b) ⟨hr, hb⟩⟩
  set ρ' : ℝ := |M₁| * ρ + |K| with hρ'
  have hρ'0 : 0 ≤ ρ' := by positivity
  obtain ⟨M₂, hM₂⟩ := h.dist_le_stab hf hB hρ'0
  have hnorm : ∀ r ∈ Icc (-B) B, ∀ b ∈ Icc (-B) B, ∀ z : Phase, ‖z‖ ≤ ρ → ‖φ r b z‖ ≤ ρ' := by
    intro r hr b hb z hz
    have := hM₁ r hr b hb b hb z 0 hz (by simp; exact hρ)
    simp only [dist_eq_norm, sub_zero, sub_self, abs_zero, add_zero] at this
    have h2 : ‖φ r b z‖ ≤ ‖φ r b 0‖ + ‖φ r b z - φ r b 0‖ := by
      have := norm_add_le (φ r b 0) (φ r b z - φ r b 0); simpa using this
    have h3 : M₁ * ‖z‖ ≤ |M₁| * ρ := (mul_le_mul (le_abs_self _) hz (norm_nonneg _) (abs_nonneg _))
    have h4 := hK r hr b hb
    have h5 : K ≤ |K| := le_abs_self K
    linarith
  refine ⟨|M₁| + |M₂|, by positivity, ?_⟩
  intro r hr r' hr' a ha b hb w z hw hz
  have d1 := hM₁ r hr a ha b hb w z hw hz
  have hx := hnorm r hr b hb z hz
  have e : φ r' b z = φ r' r (φ r b z) := (h.comp_aux hf r' r b z).symm
  have d2 : dist (φ r b z) (φ r' b z) ≤ M₂ * |r - r'| := by
    have := hM₂ r' hr' r hr r' hr' (φ r b z) (φ r b z) hx hx
    rw [e]
    have e2 : φ r' r' (φ r b z) = φ r b z := h.self _ _
    rw [e2] at this
    simpa [dist_comm, h.self] using (by simpa [dist_comm] using this : dist (φ r' r (φ r b z)) (φ r b z) ≤ M₂ * |r - r'|)
  have t1 := dist_triangle (φ r a w) (φ r b z) (φ r' b z)
  have hD := dist_nonneg (x := w) (y := z)
  have ha' := abs_nonneg (a - b)
  have hr'' := abs_nonneg (r - r')
  have m1 : M₁ * (dist w z + |a - b|) ≤ |M₁| * (dist w z + |a - b| + |r - r'|) :=
    mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
  have m2 : M₂ * |r - r'| ≤ |M₂| * (dist w z + |a - b| + |r - r'|) :=
    mul_le_mul (le_abs_self _) (by linarith) hr'' (abs_nonneg _)
  nlinarith
/-- `u ↦ r² (r² + u²)^{-3/2}` is `3/r²`-Lipschitz. -/
theorem kernel_r0_lip {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    |r ^ 2 / (r ^ 2 + u ^ 2) ^ (3 / 2 : ℝ) - r ^ 2 / (r ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)| ≤
      3 / r ^ 2 * |u - v| := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => r ^ 2 / (r ^ 2 + u ^ 2) ^ (3 / 2 : ℝ))
      (-(r ^ 2) * ((3 / 2) * (r ^ 2 + u ^ 2) ^ (1 / 2 : ℝ) * (2 * u)) /
        ((r ^ 2 + u ^ 2) ^ (3 / 2 : ℝ)) ^ 2) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => r ^ 2 + u ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).const_add (r ^ 2))
    have hpos : r ^ 2 + u ^ 2 ≠ 0 := by positivity
    have h2 := h1.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos)
    have h3 := (hasDerivAt_const u (r ^ 2)).div h2 (by positivity)
    convert h3 using 1
    · norm_num; ring
  have hb : ∀ u : ℝ, ‖deriv (fun u : ℝ => r ^ 2 / (r ^ 2 + u ^ 2) ^ (3 / 2 : ℝ)) u‖ ≤ 3 / r ^ 2 := by
    intro u
    rw [(hd u).deriv, Real.norm_eq_abs]
    set q := r ^ 2 + u ^ 2 with hq
    have hq0 : r ^ 2 ≤ q := by rw [hq]; nlinarith [sq_nonneg u]
    have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq0
    have hu : |u| ≤ q ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg u])
    have e1 : (q ^ (3 / 2 : ℝ)) ^ 2 = q ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqp.le]; norm_num
    have e2 : q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) = q := by
      rw [← Real.rpow_add hqp]; norm_num
    have hqh : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hqp _
    rw [e1, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < r ^ 2),
      abs_of_pos (by positivity : (0:ℝ) < q ^ 3), abs_mul, abs_mul, abs_of_pos hqh]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ) * (2 * |u|) ≤ 3 * q := by
      nlinarith [mul_le_mul_of_nonneg_left hu hqh.le]
    have h5 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
    have h6 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    rw [h5, abs_mul, h6]
    have : r ^ 2 * ((3 / 2) * q ^ (1 / 2 : ℝ) * (2 * |u|)) ≤ r ^ 2 * (3 * q) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h7 : r ^ 2 * (3 * q) * r ^ 2 ≤ 3 * q ^ 3 := by
      have : r ^ 2 * r ^ 2 ≤ q * q := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 3 * q by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg r)]
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u : ℝ => r ^ 2 / (r ^ 2 + u ^ 2) ^ (3 / 2 : ℝ))
    (s := Set.univ) (C := 3 / r ^ 2) (fun x _ => (hd x).differentiableAt) (fun x _ => hb x)
    convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using this

/-- `I` is Lipschitz in `(t, z, z')` (uniformly on bounded sets), `|s| ≤ 1`. -/
theorem Iint_lip {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω)
    (adm : c.Admissible T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ, |s| ≤ 1 → ∀ w w' z z' : Phase,
      ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
      |c.Iint N (t + s) w w' - c.Iint N t z z'| ≤ L * (dist w z + dist w' z' + |s|) := by
  have hτ := tauScale_pos hN
  have hr0 := r0Scale_pos hN
  set W : ℝ := tauScale N * Real.log N ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  have hT : 0 ≤ |T| + 2 + W := by positivity
  obtain ⟨M, hM0, hM⟩ := char_joint_lip adm.sol adm.char hT hρ
  refine ⟨2 * W * (3 / r0Scale N ^ 2 * (4 * M)), by positivity, ?_⟩
  intro t ht s hs w w' z z' hw hw' hz hz'
  obtain ⟨hs1a, hs1b⟩ := abs_le.1 hs
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hTT : T ≤ |T| := le_abs_self T
  have hsig : ∀ σ ∈ Icc (-W) W, dist (c.pathAt (t + s) σ w) (c.pathAt t σ z) ≤
      M * (dist w z + |s| + |s|) ∧ dist (c.pathAt (t + s) σ w') (c.pathAt t σ z') ≤
      M * (dist w' z' + |s| + |s|) := by
    intro σ hσ
    have key : ∀ (w z : Phase), ‖w‖ ≤ ρ → ‖z‖ ≤ ρ →
        dist (c.pathAt (t + s) σ w) (c.pathAt t σ z) ≤ M * (dist w z + |s| + |s|) := by
      intro w z hw hz
      have := hM (t + s + σ) ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩ (t + σ)
        ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩ (t + s)
        ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩ t
        ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩ w z hw hz
      have e1 : |t + s - t| = |s| := by rw [add_sub_cancel_left]
      have e2 : |t + s + σ - (t + σ)| = |s| := by rw [show t + s + σ - (t + σ) = s by ring]
      rw [e1, e2] at this
      exact this
    exact ⟨key w z hw hz, key w' z' hw' hz'⟩
  set Fn : ℝ → Phase → Phase → ℝ → ℝ := fun t' w w' σ =>
    Real.exp (-|σ| / tauScale N) * r0Scale N ^ 2 /
      (r0Scale N ^ 2 + ‖c.relPos t' σ w w'‖ ^ 2) ^ (3 / 2 : ℝ) with hFn
  have hcont : ∀ (t' : ℝ) (w w' : Phase), Continuous (fun σ => Fn t' w w' σ) := by
    intro t' w w'
    have hj := AvgCtx.continuous_pathAt_joint hω hcω adm t'
    have hp1 : Continuous (fun σ : ℝ => c.pathAt t' σ w) := hj.comp (continuous_id.prodMk continuous_const)
    have hp2 : Continuous (fun σ : ℝ => c.pathAt t' σ w') := hj.comp (continuous_id.prodMk continuous_const)
    have h1 : Continuous (fun σ : ℝ => ‖c.relPos t' σ w w'‖) :=
      ((continuous_fst.comp hp1).sub (continuous_fst.comp hp2)).norm
    have h2 : Continuous (fun σ : ℝ => (r0Scale N ^ 2 + ‖c.relPos t' σ w w'‖ ^ 2) ^ (3 / 2 : ℝ)) :=
      (continuous_const.add (h1.pow 2)).rpow_const (fun q => Or.inr (by norm_num))
    have h3 : Continuous (fun σ : ℝ => Real.exp (-|σ| / tauScale N) * r0Scale N ^ 2) :=
      (Real.continuous_exp.comp ((continuous_id.abs.neg).div_const _)).mul continuous_const
    exact h3.div h2 (fun q => by beta_reduce; positivity)
  have hI : ∀ (t' : ℝ) (w w' : Phase), c.Iint N t' w w' = ∫ σ in (-W)..W, Fn t' w w' σ := fun _ _ _ => rfl
  rw [hI, hI, ← intervalIntegral.integral_sub
    ((hcont _ _ _).intervalIntegrable _ _) ((hcont _ _ _).intervalIntegrable _ _)]
  have hbd : ∀ σ ∈ Set.uIoc (-W) W, ‖Fn (t + s) w w' σ - Fn t z z' σ‖ ≤
      3 / r0Scale N ^ 2 * (4 * M) * (dist w z + dist w' z' + |s|) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hσ' : σ ∈ Icc (-W) W := ⟨hσ.1.le, hσ.2⟩
    obtain ⟨d1, d2⟩ := hsig σ hσ'
    have hnorm : |‖c.relPos (t + s) σ w w'‖ - ‖c.relPos t σ z z'‖| ≤
        M * (dist w z + |s| + |s|) + M * (dist w' z' + |s| + |s|) := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e : c.relPos (t + s) σ w w' - c.relPos t σ z z' =
          ((c.pathAt (t + s) σ w).1 - (c.pathAt t σ z).1) -
            ((c.pathAt (t + s) σ w').1 - (c.pathAt t σ z').1) := by
        unfold AvgCtx.relPos; abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖(c.pathAt (t + s) σ w).1 - (c.pathAt t σ z).1‖
            = ‖(c.pathAt (t + s) σ w - c.pathAt t σ z).1‖ := rfl
          _ ≤ ‖c.pathAt (t + s) σ w - c.pathAt t σ z‖ := norm_fst_le _
          _ ≤ _ := by rw [← dist_eq_norm]; exact d1
      · calc ‖(c.pathAt (t + s) σ w').1 - (c.pathAt t σ z').1‖
            = ‖(c.pathAt (t + s) σ w' - c.pathAt t σ z').1‖ := rfl
          _ ≤ ‖c.pathAt (t + s) σ w' - c.pathAt t σ z'‖ := norm_fst_le _
          _ ≤ _ := by rw [← dist_eq_norm]; exact d2
    have hD1 := dist_nonneg (x := w) (y := z)
    have hD2 := dist_nonneg (x := w') (y := z')
    have hs0 := abs_nonneg s
    have hex : Real.exp (-|σ| / tauScale N) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg σ]) hτ.le
    have hex0 := Real.exp_pos (-|σ| / tauScale N)
    have e : Fn (t + s) w w' σ - Fn t z z' σ = Real.exp (-|σ| / tauScale N) *
        (r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos (t + s) σ w w'‖ ^ 2) ^ (3 / 2 : ℝ) -
          r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t σ z z'‖ ^ 2) ^ (3 / 2 : ℝ)) := by
      simp only [hFn]; ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hex0]
    have hk := kernel_r0_lip hr0 ‖c.relPos (t + s) σ w w'‖ ‖c.relPos t σ z z'‖
    have hk' : 0 ≤ 3 / r0Scale N ^ 2 := by positivity
    calc Real.exp (-|σ| / tauScale N) * |_| ≤ 1 * (3 / r0Scale N ^ 2 *
          |‖c.relPos (t + s) σ w w'‖ - ‖c.relPos t σ z z'‖|) :=
          mul_le_mul hex hk (abs_nonneg _) zero_le_one
      _ ≤ 3 / r0Scale N ^ 2 * (M * (dist w z + |s| + |s|) + M * (dist w' z' + |s| + |s|)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hnorm hk'
      _ ≤ 3 / r0Scale N ^ 2 * ((4 * M) * (dist w z + dist w' z' + |s|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hk'
          nlinarith [mul_nonneg hM0 hD1, mul_nonneg hM0 hD2, mul_nonneg hM0 hs0]
      _ = _ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  rw [show |W - -W| = 2 * W by rw [abs_of_nonneg (by linarith)]; ring]
  nlinarith [mul_nonneg hW0 (mul_nonneg (by positivity : (0:ℝ) ≤ 3 / r0Scale N ^ 2) hM0),
    add_nonneg (add_nonneg (dist_nonneg (x := w) (y := z)) (dist_nonneg (x := w') (y := z'))) (abs_nonneg s)]

/-- `y ↦ y⁻²` is `2`-Lipschitz on `[1,∞)`. -/
theorem inv_sq_lip {y y' : ℝ} (hy : 1 ≤ y) (hy' : 1 ≤ y') :
    |(y ^ 2)⁻¹ - (y' ^ 2)⁻¹| ≤ 2 * |y - y'| := by
  have h0 : 0 < y := by linarith
  have h0' : 0 < y' := by linarith
  rw [inv_sub_inv (by positivity) (by positivity), abs_div, abs_of_pos (by positivity : 0 < y ^ 2 * y' ^ 2),
    div_le_iff₀ (by positivity)]
  have : y' ^ 2 - y ^ 2 = (y' - y) * (y' + y) := by ring
  rw [this, abs_mul, abs_of_pos (by linarith : 0 < y' + y), abs_sub_comm]
  have g1 : 1 ≤ y ^ 2 := by nlinarith
  have g2 : 1 ≤ y' ^ 2 := by nlinarith
  have g3 : y ≤ y ^ 2 := by nlinarith
  have g4 : y' ≤ y' ^ 2 := by nlinarith
  have g5 : y ^ 2 ≤ y ^ 2 * y' ^ 2 := by nlinarith
  have g6 : y' ^ 2 ≤ y ^ 2 * y' ^ 2 := by nlinarith
  have h1 : y' + y ≤ 2 * (y ^ 2 * y' ^ 2) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (y - y'))]

/-- `H` is Lipschitz in `(t, z, z')` (uniformly on bounded sets), `|s| ≤ 1`. -/
theorem Hvisit_lip {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω)
    (adm : c.Admissible T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ, |s| ≤ 1 → ∀ w w' z z' : Phase,
      ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
      |c.Hvisit N (t + s) w w' - c.Hvisit N t z z'| ≤ L * (dist w z + dist w' z' + |s|) := by
  obtain ⟨LI, hLI0, hLI⟩ := Iint_lip hω hcω adm hN hρ
  have hm := mScale_pos hN
  refine ⟨LI + 8 * ρ / mScale N ^ 2, by positivity, ?_⟩
  intro t ht s hs w w' z z' hw hw' hz hz'
  have hI := hLI t ht s hs w w' z z' hw hw' hz hz'
  have hI1 := c.Iint_nonneg N (t + s) w w'
  have hI2 := c.Iint_nonneg N t z z'
  have hD1 := dist_nonneg (x := w) (y := z)
  have hD2 := dist_nonneg (x := w') (y := z')
  have hs0 := abs_nonneg s
  unfold AvgCtx.Hvisit
  set a := c.Iint N (t + s) w w'
  set b := c.Iint N t z z'
  have p1 : |a / (1 + a) - b / (1 + b)| ≤ |a - b| := by
    have : a / (1 + a) - b / (1 + b) = (a - b) / ((1 + a) * (1 + b)) := by field_simp; ring
    rw [this, abs_div, abs_of_pos (by positivity : 0 < (1 + a) * (1 + b)), div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (a - b), mul_nonneg hI1 hI2]
  -- second part
  set u := ‖w.1 - w'.1‖
  set v := ‖z.1 - z'.1‖
  have hu : u ≤ 2 * ρ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_fst_le w; have := norm_fst_le w'; linarith
  have hv : v ≤ 2 * ρ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_fst_le z; have := norm_fst_le z'; linarith
  have huv : |u - v| ≤ dist w z + dist w' z' := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : w.1 - w'.1 - (z.1 - z'.1) = (w - z).1 - (w' - z').1 := by simp; abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_fst_le _).trans (by rw [← dist_eq_norm])
    · exact (norm_fst_le _).trans (by rw [← dist_eq_norm])
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have p2 : |(1 + u ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) - (1 + v ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)| ≤
      8 * ρ / mScale N ^ 2 * (dist w z + dist w' z') := by
    have h1 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-2 : ℝ) = ((1 + x) ^ 2)⁻¹ := by
      intro x hx
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
    rw [h1 _ (by positivity), h1 _ (by positivity)]
    have hx1 : 0 ≤ u ^ 2 / mScale N ^ 2 := by positivity
    have hx2 : 0 ≤ v ^ 2 / mScale N ^ 2 := by positivity
    refine (inv_sq_lip (by linarith) (by linarith)).trans ?_
    have e : 1 + u ^ 2 / mScale N ^ 2 - (1 + v ^ 2 / mScale N ^ 2) = (u - v) * (u + v) / mScale N ^ 2 := by
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < mScale N ^ 2), abs_of_nonneg (by linarith : 0 ≤ u + v)]
    have h2 : |u - v| * (u + v) ≤ (dist w z + dist w' z') * (4 * ρ) :=
      mul_le_mul huv (by linarith) (by linarith) (by positivity)
    have h3 : 2 * (|u - v| * (u + v)) ≤ 8 * ρ * (dist w z + dist w' z') := by nlinarith
    calc 2 * (|u - v| * (u + v) / mScale N ^ 2) = 2 * (|u - v| * (u + v)) / mScale N ^ 2 := by ring
      _ ≤ 8 * ρ * (dist w z + dist w' z') / mScale N ^ 2 :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have hsum : |a / (1 + a) + (1 + u ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) -
      (b / (1 + b) + (1 + v ^ 2 / mScale N ^ 2) ^ (-2 : ℝ))| ≤
      |a / (1 + a) - b / (1 + b)| + |(1 + u ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) -
        (1 + v ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)| := by
    have := abs_add_le (a / (1 + a) - b / (1 + b)) ((1 + u ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) -
        (1 + v ^ 2 / mScale N ^ 2) ^ (-2 : ℝ))
    convert this using 2; ring
  refine hsum.trans ?_
  have : 8 * ρ / mScale N ^ 2 * (dist w z + dist w' z') ≤ 8 * ρ / mScale N ^ 2 * (dist w z + dist w' z' + |s|) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_nonneg hLI0 (add_nonneg (add_nonneg hD1 hD2) hs0)]

end FlowLip

/-- **Row sum along the flow is Lipschitz at `0`** (`C¹`-regularity in `s` of
`s ↦ ∑_{k≠i} H_{ik}(t+s, Φ_s Z)`; used only qualitatively in `DN_weight_eq_zero`).
Hint: for `|s| < 1`, `t + s ∈ [-1, T+1]` so `VPBounds` hold; (i) `s ↦ Φ_s Z` is Lipschitz near
`0` (`IsParticleFlow.deriv`, `particleField` continuous hence locally bounded; mean value
inequality); (ii) `(s, σ, z) ↦ φ(t+s+σ, t+s, z)` is locally Lipschitz with constant uniform in
`σ ∈ [-τ log²N, τ log²N]` (`IsVlasovCharacteristic.dist_le_stab`, `field_lipschitz_of_vpBounds`
and boundedness of `E_t`: the group law `comp_aux` turns the shift in the starting time into a
displacement of size `O(|s|)`); (iii) `u ↦ r₀²(r₀²+|u|²)^{-3/2}` is Lipschitz, so the integral
`Iint` is Lipschitz (finite interval, `e^{-|σ|/τ} ≤ 1`), `x ↦ x/(1+x)` is Lipschitz on `[0,∞)`,
and `(1+|x-x'|²/m²)^{-2}` is Lipschitz; sum over the `N-1` terms. -/
theorem rowH_flow_lipschitz {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 2 ≤ N) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (Z : Config N) (i : Fin N) :
    ∃ L δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ →
      |c.rowH N (t + s) (Φ s Z) i - c.rowH N t Z i| ≤ L * |s| := by
  have hN1 : 1 ≤ N := by omega
  -- the flow is Lipschitz at `0`
  have hd := hΦ.deriv Z 0
  have hlo := hd.isLittleO.def (c := 1) one_pos
  rw [Filter.eventually_iff, Metric.mem_nhds_iff] at hlo
  obtain ⟨δ₁, hδ₁, hball⟩ := hlo
  set d := particleField (maxCutoffKernel ω (shortCutoff N)) (Φ 0 Z) with hdd
  have hΦlip : ∀ s : ℝ, |s| < δ₁ → ‖Φ s Z - Z‖ ≤ (‖d‖ + 1) * |s| := by
    intro s hs
    have := hball (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
    simp only [Set.mem_setOf_eq, zero_add, sub_zero, hΦ.zero, Real.norm_eq_abs, one_mul] at this
    have h2 : ‖Φ s Z - Z‖ ≤ ‖Φ s Z - Z - s • d‖ + ‖s • d‖ := by
      have := norm_add_le (Φ s Z - Z - s • d) (s • d); simpa using this
    rw [norm_smul, Real.norm_eq_abs] at h2
    nlinarith [abs_nonneg s, norm_nonneg d]
  obtain ⟨L, hL0, hL⟩ := Hvisit_lip hω hc.2.1 hc.2.2 hN1 (ρ := ‖Z‖ + (‖d‖ + 1) + 1)
    (by positivity)
  refine ⟨N * (L * (2 * (‖d‖ + 1) + 1)), min δ₁ 1, lt_min hδ₁ one_pos, ?_⟩
  intro s hs
  have hs1 : |s| < δ₁ := lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : |s| ≤ 1 := (lt_of_lt_of_le hs (min_le_right _ _)).le
  have hd1 := hΦlip s hs1
  have hcomp : ∀ k : Fin N, dist ((Φ s Z) k) (Z k) ≤ (‖d‖ + 1) * |s| := fun k => by
    rw [dist_eq_norm]
    exact (norm_le_pi_norm (Φ s Z - Z) k).trans hd1
  have hZn : ∀ k : Fin N, ‖Z k‖ ≤ ‖Z‖ + (‖d‖ + 1) + 1 := fun k => by
    have := norm_le_pi_norm Z k
    nlinarith [norm_nonneg d, norm_nonneg Z]
  have hΦn : ∀ k : Fin N, ‖(Φ s Z) k‖ ≤ ‖Z‖ + (‖d‖ + 1) + 1 := fun k => by
    have h1 := hcomp k
    rw [dist_eq_norm] at h1
    have h2 : ‖(Φ s Z) k‖ ≤ ‖Z k‖ + ‖(Φ s Z) k - Z k‖ := by
      have := norm_add_le (Z k) ((Φ s Z) k - Z k); simpa [add_comm] using this
    have := norm_le_pi_norm Z k
    nlinarith [norm_nonneg d, norm_nonneg Z, abs_nonneg s, mul_le_mul_of_nonneg_left hs2 (by positivity : (0:ℝ) ≤ ‖d‖ + 1)]
  unfold AvgCtx.rowH
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.univ.erase i,
      |c.Hvisit N (t + s) ((Φ s Z) i) ((Φ s Z) k) - c.Hvisit N t (Z i) (Z k)| ≤
        L * (2 * (‖d‖ + 1) + 1) * |s| := by
    intro k _
    refine (hL t ht s hs2 _ _ _ _ (hΦn i) (hΦn k) (hZn i) (hZn k)).trans ?_
    have := hcomp i; have := hcomp k
    have h0 := abs_nonneg s
    nlinarith [mul_nonneg hL0 h0]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le _ _
  have : 0 ≤ L * (2 * (‖d‖ + 1) + 1) * |s| := by positivity
  nlinarith

/-- Markov bound for the velocity tail from the exponential moment (`VPBounds.exp_moment`). -/
theorem vlasovMeasure_vel_tail_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : VPBounds ω f t c' C) (hc' : 0 < c') (R : ℝ) :
    vlasovMeasure f t {z | R < ‖z.2‖} ≤ ENNReal.ofReal (Real.exp (-(c' * R)) * C) := by
  have hmeas : MeasurableSet {z : Phase | R < ‖z.2‖} :=
    measurableSet_lt measurable_const (measurable_snd.norm)
  unfold vlasovMeasure
  rw [withDensity_apply _ hmeas]
  calc ∫⁻ z in {z : Phase | R < ‖z.2‖}, ENNReal.ofReal (f t z)
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-(c' * R))) *
          ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) := by
        rw [← lintegral_indicator hmeas]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ {z : Phase | R < ‖z.2‖}
        · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ Real.exp (-(c' * R)) * Real.exp (c' * ‖z.2‖) := by
            rw [← Real.exp_add]; apply Real.one_le_exp
            have : R < ‖z.2‖ := hz
            nlinarith
          have := h.pos z
          nlinarith
        · rw [Set.indicator_of_notMem hz]; exact bot_le
    _ = ENNReal.ofReal (Real.exp (-(c' * R))) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-(c' * R))) * ENNReal.ofReal C :=
        mul_le_mul' le_rfl h.exp_moment
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Velocity tail** (first clause of A.S4.14): "with parameter `A` we have `max_i |v_i| ≲_A p`
by the exponential moment" (`VPBounds.exp_moment`, Markov, union over `i`, `log N ≤ 8p`). -/
theorem velocity_tail_exceptional :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t) {Z | ¬ ∀ i, ‖(Z i).2‖ ≤ C_A * pScale N} := by
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  set K : ℝ := Real.log (max C 1) with hK
  have hK0 : 0 ≤ K := Real.log_nonneg (le_max_right _ _)
  refine ⟨(A + 8 + K) / c', 1, ?_⟩
  intro N hN c hc t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := hc.2.2.bounds t hmem
  have hprob := vlasovMeasure_isProbability hb
  have hp1 := one_le_pScale hN
  have hlog := log_le_eight_mul_pScale hN
  set R := (A + 8 + K) / c' * pScale N with hR
  have hset : {Z : Config N | ¬ ∀ i, ‖(Z i).2‖ ≤ R} = ⋃ i : Fin N,
      (fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖} := by
    ext Z; simp
  unfold ParamExceptional
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hone : ∀ i : Fin N, Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)
      ((fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖}) =
      vlasovMeasure c.f t {z | R < ‖z.2‖} := fun i =>
    (measurePreserving_eval (fun _ : Fin N => vlasovMeasure c.f t) i).measure_preimage
      (measurableSet_lt measurable_const measurable_snd.norm).nullMeasurableSet
  simp only [hone]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul' le_rfl (vlasovMeasure_vel_tail_le hb hc' R)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hNpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hCK : C ≤ Real.exp K := by
    rw [hK, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]; exact le_max_left _ _
  have hNe : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNpos).symm
  have hcR : c' * R = (A + 8 + K) * pScale N := by rw [hR]; field_simp
  have hexp : (N : ℝ) * (Real.exp (-(c' * R)) * Real.exp K) ≤ Real.exp (-(A * pScale N)) := by
    rw [hNe, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hcR]
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hp1)]
  calc (N : ℝ) * (Real.exp (-(c' * R)) * C) ≤ N * (Real.exp (-(c' * R)) * Real.exp K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCK (Real.exp_pos _).le) hNpos.le
    _ ≤ _ := hexp

/-- **Chain rule for the weight along the flow** (deterministic part of A.S4.14).
If `s ↦ ∑_{k≠i} H_{ik}(t+s, Φ_s Z)` has derivative `dH` at `0`, then `w_i` has the derivative
`χ'(D₀⁻¹ ∑ H) D₀⁻¹ dH`, bounded by `K_χ D₀⁻¹ |dH|` and equal to `0` unless `∑ H ∈ [D₀, 2D₀]`
(`χ'` is bounded and supported in `[1,2]`). -/
theorem weight_hasDNDerivAt_of_rowH {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ Kχ : ℝ, 0 ≤ Kχ ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (c : AvgCtx), c.χ = χ →
    ∀ (Φ : ℝ → Config N → Config N) (t : ℝ) (Z : Config N) (i : Fin N) (dH : ℝ),
      HasDerivAt (fun s : ℝ => c.rowH N (t + s) (Φ s Z) i) dH 0 → (Φ 0 Z = Z) →
      ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
        |d| ≤ Kχ * (D0Scale N)⁻¹ * |dH| ∧
        ((c.rowH N t Z i < D0Scale N ∨ 2 * D0Scale N < c.rowH N t Z i) → d = 0) := by
  obtain ⟨M, hM0, hM⟩ := profile_lipschitz hχ
  have hd : Differentiable ℝ χ := hχ.contDiff.differentiable (by norm_num)
  have hbd : ∀ x, |deriv χ x| ≤ M := by
    intro x
    have hL : LipschitzWith (Real.toNNReal M) χ := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM0]; exact hM a b
    have := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (f := χ) (x₀ := x) hL
    simpa [Real.norm_eq_abs, Real.coe_toNNReal _ hM0] using this
  have hzero : ∀ x : ℝ, (x < 1 ∨ 2 < x) → deriv χ x = 0 := by
    intro x hx
    rcases hx with hx1 | hx2
    · have : χ =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx1) fun y hy => hχ.eq_one y (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have : χ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx2) fun y hy => hχ.eq_zero y (le_of_lt hy)
      rw [this.deriv_eq]; simp
  refine ⟨M, hM0, fun N hN c hcχ Φ t Z i dH hdH hΦ0 => ?_⟩
  have hD0 : 0 < D0Scale N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  set x₀ := (D0Scale N)⁻¹ * c.rowH N t Z i with hx₀
  have hcomp : HasDerivAt (fun s : ℝ => χ ((D0Scale N)⁻¹ * c.rowH N (t + s) (Φ s Z) i))
      (deriv χ ((D0Scale N)⁻¹ * c.rowH N (t + 0) (Φ 0 Z) i) * ((D0Scale N)⁻¹ * dH)) 0 := by
    have h1 := (hdH.const_mul (D0Scale N)⁻¹)
    exact HasDerivAt.comp (0 : ℝ) (hd _).hasDerivAt h1
  have hpt : (D0Scale N)⁻¹ * c.rowH N (t + 0) (Φ 0 Z) i = x₀ := by rw [add_zero, hΦ0]
  rw [hpt] at hcomp
  refine ⟨deriv χ x₀ * ((D0Scale N)⁻¹ * dH), ?_, ?_, ?_⟩
  · show HasDerivAt (fun s : ℝ => c.weight N (t + s) (Φ s Z) i) _ 0
    unfold AvgCtx.weight
    simpa [hcχ] using hcomp
  · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hD0)]
    calc |deriv χ x₀| * ((D0Scale N)⁻¹ * |dH|) ≤ M * ((D0Scale N)⁻¹ * |dH|) :=
          mul_le_mul_of_nonneg_right (hbd _) (by positivity)
      _ = _ := by ring
  · intro h
    have : x₀ < 1 ∨ 2 < x₀ := by
      rw [hx₀]
      rcases h with h | h
      · left; rw [inv_mul_lt_iff₀ hD0]; linarith
      · right; rw [lt_inv_mul_iff₀ hD0]; linarith
    rw [hzero x₀ this, zero_mul]

/-- **Differentiability of `∑_{k≠i} H_{ik}` along the flow.**
`H = I/(1+I) + (1+|x-x'|²/m²)^{-2}`, `I = ∫_{-τlog²N}^{τlog²N} e^{-|σ|/τ} r₀² (r₀²+|R_σ|²)^{-3/2} dσ`,
`R_σ = x_σ - x'_σ`, `(x_σ, v_σ) = φ(t+s+σ, t+s, Φ_s Z_·)`.
Proof: (a) local `C¹` data of the characteristics on the window
`[-(τ log²N + 1), T + τ log²N + 1]` (`charC1Data_local`: the window may leave `[-1, T+1]`, so the
time-clamped field is also cut off smoothly in space; `FlowTools` variation equation);
(b) differentiation under the `σ`-integral and (c) the chain rule along the moving characteristic
(`AvgCtx.hasDerivAt_rowH_flow`). -/
theorem rowH_flow_hasDerivAt :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (Z : Config N) (i : Fin N),
      ∃ dH : ℝ, HasDerivAt (fun s : ℝ => c.rowH N (t + s) (Φ s Z) i) dH 0 := by
  intro χ hχ ω hω T hT c' hc' C Ψ N hN c hc Φ hΦ t ht Z i
  have hN1 : 1 ≤ N := by omega
  have hf := hc.2.2.sol
  have hφ := hc.2.2.char
  rw [← hc.2.1] at hΦ
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = tauScale N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; have := tauScale_pos hN1; positivity
  have hΦc : Continuous fun s => Φ s Z :=
    continuous_iff_continuousAt.2 fun s => (hΦ.deriv Z s).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hΦc.continuousOn
  have hρ : ∀ s : ℝ, |s| ≤ 1 → ∀ j, ‖(Φ s Z) j‖ < M + 1 := fun s hs j =>
    lt_of_le_of_lt ((norm_le_pi_norm (Φ s Z) j).trans (hM s (abs_le.1 hs))) (by linarith)
  obtain ⟨B, hC1⟩ := charC1Data_local hf hφ (a := -(W + 1)) (b := T + W + 1)
    (by linarith [ht.1, ht.2]) (M + 1)
  exact ⟨_, c.hasDerivAt_rowH_flow hf hφ hN1 hC1 one_pos (by rw [← hW]; linarith [ht.1])
    (by rw [← hW]; linarith [ht.2]) hΦ Z i hρ⟩

/-- **Quantitative bound on `d/ds ∑_{k≠i} H_{ik}` on the velocity-good event**.
For `D₀ ≤ ∑ H ≤ 2D₀`: `|dH| ≤ C_A (log N)^κ D₀ (τ⁻¹ + τ p M/r₀ + p/m)` outside a set of parameter `A`.
Decomposition of `dH = ∑_{k≠i} d/ds H_{ik}`: (i) time translation of `I`: `d/ds` of the
window integrand integrates by parts in `σ`, costing `O(I/τ)` plus `e^{-log²N}` endpoint terms
(⇒ `∑_k |·| ≲ τ⁻¹ ∑_k I_{ik} ≲ τ⁻¹ D₀ log N` by `Hvisit_row_le` / `Iint_row_bound`, valid
because `∑ H ≤ 2 D₀`); (ii) the velocity variation of `R_σ` is `≤ C|σ| ≤ C τ log²N` times the
relative acceleration; the particle acceleration is `forceDefect` + `E_t` and is `≲ p M` through
`force_row_bound` (`eq:force`, parameter `A`) on the event `‖v_i‖ ≤ Cv p`; this gives
`|∂ I| ≲ τ log²N · p M · I / r₀`; (iii) the spatial part of `(1+|x-x'|²/m²)^{-2}` has gradient
`≲ 1/m` times the relative velocity `≲ p`; sum over `k` with `∑_k (1+|x_i-x_k|²/m²)^{-2} ≤ ∑ H ≤ 2D₀`.
The derivative is identified by `AvgCtx.hasDerivAt_rowH_flow_of_char`; the estimate is
`AvgCtx.abs_rowDeriv_le` on the window `[-1, T+1]` (`τ log²N ≤ 1/2`, `‖∇E‖ ≤ C` there), with
`|ΔF_k| ≤ ∑_j |C_kj| ≤ C_F p M` from `force_row_bound`; endpoint terms `N r₀⁻¹ e^{-log²N} ≤ 1`
(`log N ≥ 2`); `C_A = 3 + 6 e^{1+|C|} |C_F| + 16 |C_v|`, `κ = 2` (`rowDeriv_arith`). -/
theorem rowH_flow_deriv_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ Cv : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | (∀ i, ‖(Z i).2‖ ≤ Cv * pScale N) ∧
          ¬ ∀ i, ∀ dH : ℝ, HasDerivAt (fun s : ℝ => c.rowH N (t + s) (Φ s Z) i) dH 0 →
            D0Scale N ≤ c.rowH N t Z i → c.rowH N t Z i ≤ 2 * D0Scale N →
            |dH| ≤ C_A * Real.log N ^ κ * D0Scale N *
              ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
                pScale N / mScale N)} := by
  intro χ hχ ω hω T hT c' hc' C Ψ Cv A hA
  obtain ⟨N₁, C_F, hF⟩ := force_row_bound c' C hc' ω hω A hA
  have hX : Filter.Tendsto (fun N : ℕ => Real.log N ^ (2 : ℝ) * tauScale N) Filter.atTop
      (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 2 / 15)
      (by norm_num)).tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp, tauScale, div_eq_mul_inv]
    rw [← Real.rpow_neg h0.le]
  obtain ⟨NX, hNX⟩ := Filter.eventually_atTop.1
    (hX.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2)
  refine ⟨3 + 6 * Real.exp (1 + |C|) * |C_F| + 16 * |Cv|, 2, max (max N₁ NX) (max NL 2), ?_⟩
  intro N hN c hc Φ hΦ t ht
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNX' : NX ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNL' : NL ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hf := hc.2.2.sol
  have hφ := hc.2.2.char
  have hcω : c.ω = ω := hc.2.1
  have hW : tauScale N * Real.log N ^ 2 ≤ 1 / 2 := by
    have := hNX N hNX'
    rw [Real.rpow_two] at this
    linarith [mul_comm (tauScale N) (Real.log N ^ 2)]
  have hlog : 2 ≤ Real.log N := hNL N hNL'
  have hτ0 := tauScale_pos hN1
  have hW0 : 0 ≤ tauScale N * Real.log N ^ 2 := by positivity
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsb := AvgCtx.slicedBounds_of_fits hc ht'
  rw [hcω] at hsb
  have hexc := hF N hN₁ c.f t hsb
  unfold ParamExceptional at hexc ⊢
  refine le_trans (measure_mono ?_) hexc
  intro Z hZ
  obtain ⟨hv, hnot⟩ := hZ
  by_contra hcon
  apply hnot
  have hcon' : ∀ k, ∑ j, (‖Cik ω c.f t Z k j‖ + ‖Cik ω c.f t Z j k‖) ≤
      C_F * pScale N * Mscale N := fun k => not_lt.1 fun h => hcon ⟨k, h⟩
  intro i dH hdH hlo hhi
  have hΦ' : IsParticleFlow (maxCutoffKernel c.ω (shortCutoff N)) Φ := by rw [hcω]; exact hΦ
  rw [hdH.unique (c.hasDerivAt_rowH_flow_of_char hf hφ hN1 hΦ' t Z i)]
  have hK : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
      ‖fderiv ℝ (selfField c.ω c.f τ) x‖ ≤ C := fun τ hτ x =>
    (hc.2.2.bounds τ hτ).fderiv_field_le x
  have hFk : ∀ k, ‖forceDefect c.ω c.f t Z k‖ ≤ C_F * pScale N * Mscale N := by
    intro k
    rw [forceDefect_eq_sum_Cik c.ω c.f hN2 t Z k]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase k, ‖Cik c.ω c.f t Z k j‖ ≤ ∑ j, ‖Cik c.ω c.f t Z k j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => norm_nonneg _
      _ ≤ ∑ j, (‖Cik c.ω c.f t Z k j‖ + ‖Cik c.ω c.f t Z j k‖) :=
          Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C_F * pScale N * Mscale N := by rw [hcω]; exact hcon' k
  have hrow := c.abs_rowDeriv_le hf hφ hN1 hK (by linarith [ht.1]) (by linarith [ht.2]) Z i
    hFk hv
  refine hrow.trans ?_
  rw [Real.rpow_two]
  have hp0 : 0 ≤ pScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM0 : 0 ≤ Mscale N := by unfold Mscale; positivity
  have hD1 : 1 ≤ D0Scale N := Real.one_le_rpow hNr (by norm_num)
  have hτ1 : tauScale N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num)
  exact rowDeriv_arith hNr hlog hτ0 hτ1 (r0Scale_pos hN1) (inv_r0Scale_le hN1) hp0 hM0
    (mScale_pos hN1) hD1 (Finset.sum_nonneg fun k _ => c.Hvisit_nonneg N t _ _) hhi hW le_rfl
    le_rfl (exp_neg_log_sq_le (by linarith) hlog)

/-- **Derivative of the weights on the velocity-good event** (second clause of A.S4.14).
Hint: `w_i = χ(D₀⁻¹ ∑_{k≠i} H_{ik})`, `χ ∈ C²`; `s ↦ H_{ik}(t+s, Φ_s Z)`: `H = I/(1+I) + (1+|x-x'|²/m²)^{-2}`.
(i) Time translation of `I` (the characteristic through `Φ_s Z` at time `t+s` re-based at time
`t`): `d/ds` of the window `[-τ log²N, τ log²N]` of `e^{-|σ|/τ} r₀² (r₀²+|R_σ|²)^{-3/2}`
integrates by parts in `σ` and costs `O(I/τ)` plus `e^{-log²N}` endpoint terms; (ii) velocity
derivative of `R_σ` is `≤ C σ ≤ C τ log²N`, giving `|∂_v I| ≲ τ log²N I / r₀`; the particle moves
with velocity `≲ p` (hypothesis) and acceleration `≲ ΔF`-row (`force_row_bound`, `eq:force`:
`∑_k (|C_ik|+|C_ki|) ≲ pM` with parameter `A`); (iii) spatial term of the second part of `H`
has gradient `≲ 1/m` times relative velocity `≲ p`; (iv) `∑_k I_{ik} ≲ D₀ log N` on the event
`w_i > 0` (`Hvisit_row_le`), so after dividing by `D₀`, `|d| ≲ (log N)^κ (τ⁻¹ + τ p M/r₀ + p/m)`.
Existence of the derivative: `H`, hence `w_i`, is `C¹` along the flow since `I` is a smooth
integral of `φ`, which is `C¹` in the starting time/point (`E ∈ C²_b`), and `x ↦ x/(1+x)`. -/
theorem weight_deriv_bound_on_good :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ Cv : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | (∀ i, ‖(Z i).2‖ ≤ Cv * pScale N) ∧
          ¬ ∀ i, ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
            |d| ≤ C_A * Real.log N ^ κ *
              ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
                pScale N / mScale N)} := by
  intro χ hχ ω hω T hT c' hc' C Ψ Cv A hA
  obtain ⟨Kχ, hK0, hKχ⟩ := weight_hasDNDerivAt_of_rowH hχ
  obtain ⟨C_A, κ, N₀, hbd⟩ := rowH_flow_deriv_bound χ hχ ω hω T hT c' hc' C Ψ Cv A hA
  refine ⟨Kχ * |C_A|, κ, max N₀ 2, ?_⟩
  intro N hN c hc Φ hΦ t ht
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  refine (measure_mono ?_).trans (hbd N ((le_max_left _ _).trans hN) c hc Φ hΦ t ht)
  intro Z hZ
  refine ⟨hZ.1, fun hall => hZ.2 fun i => ?_⟩
  obtain ⟨dH, hdH⟩ := rowH_flow_hasDerivAt χ hχ ω hω T hT c' hc' C Ψ N hN2 c hc Φ hΦ t ht Z i
  obtain ⟨d, hd, hdb, hd0⟩ := hKχ N hN1 c hc.1 Φ t Z i dH hdH (hΦ.zero Z)
  refine ⟨d, hd, ?_⟩
  have hD0 : 0 < D0Scale N := Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
  have hpos : 0 ≤ (tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N := by
    have := tauScale_pos hN1; have := r0Scale_pos hN1; have := mScale_pos hN1
    have hM : 0 < Mscale N := by
      unfold Mscale; have := shortCutoff_pos hN1; positivity
    have := one_le_pScale hN1
    have hp : 0 < pScale N := by linarith
    positivity
  have hlog : 0 ≤ Real.log N ^ κ := Real.rpow_nonneg (Real.log_natCast_nonneg N) _
  have hlogD : 0 ≤ Real.log N ^ κ * D0Scale N *
      ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N) := by
    positivity
  by_cases hin : D0Scale N ≤ c.rowH N t Z i ∧ c.rowH N t Z i ≤ 2 * D0Scale N
  · have h1 := hall i dH hdH hin.1 hin.2
    have h2 : C_A * Real.log N ^ κ * D0Scale N *
        ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N) ≤
        |C_A| * (Real.log N ^ κ * D0Scale N *
        ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N)) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self C_A) hlogD
      nlinarith [this]
    refine hdb.trans ?_
    calc Kχ * (D0Scale N)⁻¹ * |dH| ≤ Kχ * (D0Scale N)⁻¹ * (|C_A| * (Real.log N ^ κ * D0Scale N *
          ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by field_simp
  · have : c.rowH N t Z i < D0Scale N ∨ 2 * D0Scale N < c.rowH N t Z i := by
      by_contra h; push Not at h; exact hin ⟨h.1, h.2⟩
    rw [hd0 this, abs_zero]
    positivity

/-- **Derivative of the weights** (A.S4.14; R4.4.14): the union of the velocity-tail event
(`velocity_tail_exceptional`) and the derivative event on the velocity-good set
(`weight_deriv_bound_on_good`), each with parameter `A + 1`. -/
theorem DN_weight_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ((∀ i, ‖(Z i).2‖ ≤ C_A * pScale N) ∧
          ∀ i, ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
            |d| ≤ C_A * Real.log N ^ κ *
              ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
                pScale N / mScale N))} := by
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  obtain ⟨Ca, Na, ha⟩ := velocity_tail_exceptional χ hχ ω hω T hT c' hc' C Ψ (A + 1) (by linarith)
  obtain ⟨Cb, κ, Nb, hb⟩ := weight_deriv_bound_on_good χ hχ ω hω T hT c' hc' C Ψ Ca (A + 1)
    (by linarith)
  refine ⟨max Ca Cb, κ, max (max Na Nb) 1, ?_⟩
  intro N hN c hc Φ hΦ t ht
  have hNa : Na ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNb : Nb ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have h1 := ha N hNa c hc t ht
  have h2 := hb N hNb c hc Φ hΦ t ht
  have hp1 : (1 : ℝ) ≤ pScale N := one_le_pScale hN1
  unfold ParamExceptional at h1 h2 ⊢
  have htwo : ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) +
      ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) ≤
      ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
    have h0 := (Real.exp_pos (-((A + 1) * pScale N))).le
    rw [← ENNReal.ofReal_add h0 h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-((A + 1) * pScale N)) =
        Real.exp (-(A * pScale N)) * Real.exp (-pScale N) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : Real.exp (-pScale N) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-1 : ℝ) * 2 ≤ 1 := by
      rw [Real.exp_neg]; rw [inv_mul_le_iff₀ (Real.exp_pos 1)]; linarith
    rw [e]
    nlinarith [Real.exp_pos (-(A * pScale N)), Real.exp_pos (-pScale N)]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans htwo))
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨h1', h2'⟩ := hcon
  apply hZ
  refine ⟨fun i => (h1' i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)), ?_⟩
  intro i
  have h2'' : ∀ i, ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
      |d| ≤ Cb * Real.log N ^ κ *
        ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N) := by
    by_contra hB
    exact h2' ⟨h1', hB⟩
  obtain ⟨d, hd, hdb⟩ := h2'' i
  refine ⟨d, hd, hdb.trans ?_⟩
  have hL : 0 ≤ Real.log N ^ κ := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) _
  have hP : 0 ≤ (tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N := by
    have := tauScale_pos hN1; have := r0Scale_pos hN1; have := mScale_pos hN1
    have := one_le_Mscale hN1
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hP

/-- `𝔇_N w_i = 0` where `w_i ∈ {0, 1}` (`χ' = 0` on `(-∞,1] ∪ [2,∞)`; A.S4.14, A.S4.23). -/
theorem DN_weight_eq_zero :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, ∀ i, (c.weight N t Z i = 0 ∨ c.weight N t Z i = 1) →
      HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z 0 := by
  intro χ hχ ω hω T hT c' hc' C Ψ N hN c hc Φ hΦ t ht Z i hw
  obtain ⟨L, δ, hδ, hL⟩ := rowH_flow_lipschitz hχ hω hN hc hΦ ht Z i
  have hD : 0 < D0Scale N := by
    unfold D0Scale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hg := hasDerivAt_profile_comp_flat hχ (fun s => c.rowH N (t + s) (Φ s Z) i)
    (D0Scale N)⁻¹⁻¹ L δ hδ (fun s hs => by simpa [hΦ.zero] using hL s hs) (by
      simpa [AvgCtx.weight, hc.1, hΦ.zero] using hw)
  unfold HasDNDerivAt
  simpa [AvgCtx.weight, hc.1, inv_inv] using hg

end CoulombCutoff
