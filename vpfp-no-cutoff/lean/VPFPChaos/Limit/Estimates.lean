module

public import VPFPChaos.Limit.KernelLemma

/-!
# Group G, part 5: the estimates (E1) and (E2) for the free shear semigroup

(E1) `‖S_τ h‖_B ≤ C ‖h‖_B` for `0 < τ ≤ 1` (kernel `gam`, moments of `gam_moments` with `m = n = 0`).
(E2) `‖S_τ ∇_v·g‖_B ≤ C τ^{-1/2} ‖g‖_B` for `0 < τ ≤ 1` (kernel `gamD`, with
`‖gamD‖ ≤ τ^{-1/2} gam (3|u|/σ + |w|/(2σ))`, `u = (a - τb/2)/τ^{3/2}`, `w = b/τ^{1/2}`).

The translation estimates (E3), (E4) of `S_estimates` are not proved in this file.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The weighted moment integrand of `gam_moments`, with the exponents `m, n` as parameters. -/
noncomputable def momI (σ τ : ℝ) (m n : ℕ) (q : Pos × Pos) : ℝ :=
  (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ)) ^ m * (‖q.2‖ / τ ^ (1 / 2 : ℝ)) ^ n
    * jb q.2 ^ 4 * gam σ τ q

theorem gam_measurable (σ τ : ℝ) : Measurable (gam σ τ) := by
  have e : gam σ τ = fun q : Pos × Pos =>
      gamA σ τ (q.1 - (τ / 2) • q.2) * gamB σ τ q.2 := funext (gam_eq σ τ)
  rw [e]
  unfold gamA gamB
  fun_prop

theorem gamD_measurable (σ τ : ℝ) : Measurable (gamD σ τ) := by
  have hV : Measurable (fun q : Pos × Pos =>
      (3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2) := by
    fun_prop
  unfold gamD
  exact (gam_measurable σ τ).neg.smul hV

/-- Algebra of the scaling of `gamD`: with `τ = e²`. -/
theorem alg_gamD (σ τ e n1 n2 : ℝ) (hσ : 0 < σ) (he : 0 < e) (hτ : τ = e ^ 2) :
    3 / (σ * τ ^ 2) * n1 + 1 / (2 * σ * τ) * n2
      = e⁻¹ * ((3 / σ) * (n1 / (τ * e)) + (1 / (2 * σ)) * (n2 / e)) := by
  subst hτ
  have h1 := hσ.ne'
  have h2 := he.ne'
  field_simp

/-- **(E1)** The free semigroup is bounded on `B`, uniformly for `0 < τ ≤ 1`. -/
theorem Sfree_normB_le (G : Geometry) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ h : Phase → ℝ, Measurable h →
      (∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) →
      normB G (Sfree σ τ h) ≤ ENNReal.ofReal C * normB G h := by
  obtain ⟨C0, hC0, hM⟩ := gam_moments σ hσ 0 0
  refine ⟨4 * C0, by linarith, fun τ hτ h hh hper => ?_⟩
  have hτp : 0 < τ := hτ.1
  have habs : (fun q : Pos × Pos => |gam σ τ q| * jb q.2 ^ 4)
      = fun q => jb q.2 ^ 4 * gam σ τ q := by
    funext q
    rw [abs_of_nonneg (gam_nonneg σ τ hσ hτp q)]
    ring
  have hint : Integrable (fun q : Pos × Pos => |gam σ τ q| * jb q.2 ^ 4) := by
    rw [habs]
    simpa using (hM τ hτ).1
  have hbound : ∫ q, |gam σ τ q| * jb q.2 ^ 4 ≤ C0 := by
    rw [habs]
    simpa using (hM τ hτ).2
  have hS : Sfree σ τ h = shearOp τ (gam σ τ) h := by
    unfold Sfree
    rw [if_pos hτp]
  rw [hS]
  calc normB G (shearOp τ (gam σ τ) h)
      ≤ 4 * ENNReal.ofReal (∫ q, |gam σ τ q| * jb q.2 ^ 4) * normB G h :=
        shearOp_normB_le G τ (gam_measurable σ τ) hint hh hper
    _ = ENNReal.ofReal (4 * ∫ q, |gam σ τ q| * jb q.2 ^ 4) * normB G h := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (4 * C0) * normB G h :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) (by positivity)

/-- **(E2)** `‖S_τ ∇_v · g‖_B ≤ C τ^{-1/2} ‖g‖_B` for `0 < τ ≤ 1`. -/
theorem SdivV_normB_le (G : Geometry) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ))) * normB G g := by
  obtain ⟨C1, hC1, hM1⟩ := gam_moments σ hσ 1 0
  obtain ⟨C2, hC2, hM2⟩ := gam_moments σ hσ 0 1
  have h3 : 0 ≤ 3 / σ := div_nonneg (by norm_num) hσ.le
  have h2 : 0 ≤ 1 / (2 * σ) := div_nonneg zero_le_one (by linarith)
  have hK : 0 ≤ 4 * ((3 / σ) * C1 + (1 / (2 * σ)) * C2) := by
    have := mul_nonneg h3 hC1
    have := mul_nonneg h2 hC2
    linarith
  refine ⟨4 * ((3 / σ) * C1 + (1 / (2 * σ)) * C2), hK, fun τ hτ g hg hper => ?_⟩
  have hτp : 0 < τ := hτ.1
  have hI1 : Integrable (momI σ τ 1 0) := (hM1 τ hτ).1
  have hI2 : Integrable (momI σ τ 0 1) := (hM2 τ hτ).1
  have hJ1 : ∫ q, momI σ τ 1 0 q ≤ C1 := (hM1 τ hτ).2
  have hJ2 : ∫ q, momI σ τ 0 1 q ≤ C2 := (hM2 τ hτ).2
  -- the scaling identities
  have he : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτp _
  have hτe : τ = (τ ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτp.le]
    norm_num
  have hd : τ ^ (3 / 2 : ℝ) = τ * τ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτp, Real.rpow_one]
  have hc : τ ^ (-(1 / 2 : ℝ)) = (τ ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hτp.le _
  -- the pointwise bound of the kernel
  have hpt : ∀ q : Pos × Pos,
      ‖gamD σ τ q‖ * jb q.2 ^ 4
        ≤ τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * momI σ τ 1 0 q + (1 / (2 * σ)) * momI σ τ 0 1 q) := by
    intro q
    have hA : 0 ≤ 3 / (σ * τ ^ 2) := div_nonneg (by norm_num) (mul_nonneg hσ.le (sq_nonneg _))
    have hB : 0 ≤ 1 / (2 * σ * τ) :=
      div_nonneg zero_le_one (mul_nonneg (mul_nonneg two_pos.le hσ.le) hτp.le)
    have hn : ‖gamD σ τ q‖ ≤ gam σ τ q *
        (3 / (σ * τ ^ 2) * ‖q.1 - (τ / 2) • q.2‖ + 1 / (2 * σ * τ) * ‖q.2‖) := by
      unfold gamD
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (gam_nonneg σ τ hσ hτp q)]
      refine mul_le_mul_of_nonneg_left ?_ (gam_nonneg σ τ hσ hτp q)
      calc ‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2‖
          ≤ ‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2)‖ + ‖(1 / (2 * σ * τ)) • q.2‖ :=
            norm_add_le _ _
        _ = 3 / (σ * τ ^ 2) * ‖q.1 - (τ / 2) • q.2‖ + 1 / (2 * σ * τ) * ‖q.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hA, Real.norm_of_nonneg hB]
    have h2 : 3 / (σ * τ ^ 2) * ‖q.1 - (τ / 2) • q.2‖ + 1 / (2 * σ * τ) * ‖q.2‖
        = τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ))
            + (1 / (2 * σ)) * (‖q.2‖ / τ ^ (1 / 2 : ℝ))) := by
      rw [hd, hc]
      exact alg_gamD σ τ (τ ^ (1 / 2 : ℝ)) _ _ hσ he hτe
    have hjb : 0 ≤ jb q.2 ^ 4 := by positivity
    calc ‖gamD σ τ q‖ * jb q.2 ^ 4
        ≤ gam σ τ q * (3 / (σ * τ ^ 2) * ‖q.1 - (τ / 2) • q.2‖ + 1 / (2 * σ * τ) * ‖q.2‖)
            * jb q.2 ^ 4 := mul_le_mul_of_nonneg_right hn hjb
      _ = gam σ τ q * (τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ))
            + (1 / (2 * σ)) * (‖q.2‖ / τ ^ (1 / 2 : ℝ)))) * jb q.2 ^ 4 := by rw [h2]
      _ = τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * momI σ τ 1 0 q + (1 / (2 * σ)) * momI σ τ 0 1 q) := by
            unfold momI
            ring
  have hD : Integrable (fun q : Pos × Pos =>
      τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * momI σ τ 1 0 q + (1 / (2 * σ)) * momI σ τ 0 1 q)) :=
    ((hI1.const_mul (3 / σ)).add (hI2.const_mul (1 / (2 * σ)))).const_mul _
  have hmeas : AEStronglyMeasurable (fun q : Pos × Pos => ‖gamD σ τ q‖ * jb q.2 ^ 4)
      (volume : Measure (Pos × Pos)) :=
    ((gamD_measurable σ τ).norm.mul ((measurable_jb.comp measurable_snd).pow_const 4)).aestronglyMeasurable
  have hκi : Integrable (fun q : Pos × Pos => ‖gamD σ τ q‖ * jb q.2 ^ 4) := by
    refine Integrable.mono' hD hmeas (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    exact hpt q
  have hIbound : ∫ q, ‖gamD σ τ q‖ * jb q.2 ^ 4
      ≤ τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * C1 + (1 / (2 * σ)) * C2) := by
    calc ∫ q, ‖gamD σ τ q‖ * jb q.2 ^ 4
        ≤ ∫ q, τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * momI σ τ 1 0 q + (1 / (2 * σ)) * momI σ τ 0 1 q) :=
          integral_mono hκi hD hpt
      _ = τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * (∫ q, momI σ τ 1 0 q) + (1 / (2 * σ)) * (∫ q, momI σ τ 0 1 q)) := by
          rw [integral_const_mul, integral_add (hI1.const_mul _) (hI2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * C1 + (1 / (2 * σ)) * C2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_left hJ1 h3, mul_le_mul_of_nonneg_left hJ2 h2]
  calc normB G (SdivV σ τ g) = normB G (shearOpD τ (gamD σ τ) g) := rfl
    _ ≤ 4 * ENNReal.ofReal (∫ q, ‖gamD σ τ q‖ * jb q.2 ^ 4) * normB G g :=
        shearOpD_normB_le G τ (gamD_measurable σ τ) hκi hg hper
    _ = ENNReal.ofReal (4 * ∫ q, ‖gamD σ τ q‖ * jb q.2 ^ 4) * normB G g := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (4 * ((3 / σ) * C1 + (1 / (2 * σ)) * C2) * τ ^ (-(1 / 2 : ℝ))) * normB G g := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        calc 4 * ∫ q, ‖gamD σ τ q‖ * jb q.2 ^ 4
            ≤ 4 * (τ ^ (-(1 / 2 : ℝ)) * ((3 / σ) * C1 + (1 / (2 * σ)) * C2)) := by
              linarith [hIbound]
          _ = 4 * ((3 / σ) * C1 + (1 / (2 * σ)) * C2) * τ ^ (-(1 / 2 : ℝ)) := by ring

end VPFPChaos
