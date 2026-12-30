module

public import RieszChaos.ProofsB.M3.SymCutoff
public import RieszChaos.ProofsB.Cut.CutSymbolMeas

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Function
open scoped ContDiff InnerProductSpace

theorem cut_repeat_sym_clamped_meas {T : ℝ} (hT : 0 < T)
    {a : ℝ → Phase → Pos}
    (ha : ContinuousOn (uncurry a) (profileTimeInterval T ×ˢ (univ : Set Phase))) :
    Measurable (uncurry (fun t => a (flowClamp T t))) := by
  let g : ℝ × Phase → ℝ × Phase := fun p => (max 0 (min (T + 1) p.1), p.2)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hm : MapsTo g univ (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    intro p _
    exact ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, mem_univ _⟩
  have heq : uncurry (fun t => a (flowClamp T t)) = uncurry a ∘ g := by
    funext p
    rfl
  rw [heq]
  exact (continuousOn_univ.mp (ha.comp hg.continuousOn hm)).measurable

/-- Smooth truncation has the required uniform size and Lipschitz bounds
with any prescribed positive power loss. -/
theorem cut_repeat_sym_truncated_bounds {T : ℝ} (hT : 0 < T)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      let R := (N : ℝ) ^ τ
      let aN := fun t => mthree_truncated_symbol χ R a (flowClamp T t)
      Measurable (uncurry aN) ∧
      (∀ t z, ‖aN t z‖ ≤ C * (N : ℝ) ^ η) ∧
      (∀ t z z', ‖aN t z - aN t z'‖ ≤ C * (N : ℝ) ^ η * phaseDist z z') := by
  obtain ⟨τ, hτ, C, hC, hj⟩ := mthree_truncated_symbol_power_jets ha hχ 1 hη
  refine ⟨τ, hτ, C, hC, ?_⟩
  intro N hN R aN
  have hcl (t : ℝ) : flowClamp T t ∈ profileTimeInterval T := by
    change 0 ≤ max 0 (min (T + 1) t) ∧ max 0 (min (T + 1) t) ≤ T + 1
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨?_, ?_, ?_⟩
  · apply cut_repeat_sym_clamped_meas hT
    exact ((mthree_symbol_cutoff_smooth hχ R).continuous.comp continuous_snd).continuousOn.smul
      ha.continuous
  · intro t z
    simpa only [aN, R, norm_iteratedFDeriv_zero] using
      hj N hN (flowClamp T t) (hcl t) z 0 (by omega)
  · intro t z z'
    have hd (y : Phase) : DifferentiableAt ℝ (aN t) y :=
      (mthree_truncated_symbol_smooth ha hχ R _ (hcl t)).differentiable (by norm_num) y
    have hb (y : Phase) : ‖fderiv ℝ (aN t) y‖ ≤ C * (N : ℝ) ^ η := by
      simpa only [aN, R, norm_iteratedFDeriv_one] using
        hj N hN (flowClamp T t) (hcl t) y 1 le_rfl
    have hD : ‖z - z'‖ ≤ phaseDist z z' := by
      unfold phaseDist phaseNorm phaseNormSq
      rw [Prod.norm_def, max_le_iff]
      constructor <;> rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)] <;> nlinarith [sq_nonneg ‖(z-z').1‖, sq_nonneg ‖(z-z').2‖]
    exact ((convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun y _ => hb y) (mem_univ z') (mem_univ z)).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))

theorem cut_repeat_sym_amplitude {α T : ℝ} {f : ℝ → Phase → ℝ}
    {a : ℝ → Phase → Pos} (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (u : ℝ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (Z : Config N)
    (hscore : ∀ z ∈ ({predictedPath α χ row flow.Φ n s N i j i u Z, predictedPath α χ row flow.Φ n s N i j j u Z} : Set Phase), ‖a (s + u) z‖ ≤ Cψ)
    :
    |cutPredictedSymbol a χ row flow n s i j u Z| ≤
      2 * Cψ * (signA row N) ^ (-α) := by
  unfold cutPredictedSymbol
  set Zi : Phase := predictedPath α χ row flow.Φ n s N i j i u Z
  set Zj : Phase := predictedPath α χ row flow.Φ n s N i j j u Z
  have hdiff : ‖a (s + u) Zi - a (s + u) Zj‖ ≤ 2 * Cψ := by
    calc
      ‖a (s + u) Zi - a (s + u) Zj‖
          ≤ ‖a (s + u) Zi‖ + ‖a (s + u) Zj‖ :=
              norm_sub_le _ _
      _ ≤ Cψ + Cψ := add_le_add (hscore Zi (by simp [Zi])) (hscore Zj (by simp [Zj]))
      _ = 2 * Cψ := by ring
  have hF := norm_predictionForce_le hα hχ hrow hN (position Zi - position Zj)
  have hApos : 0 < signA row N := signA_pos row hN
  have hApow_nonneg : 0 ≤ (signA row N) ^ (-α) := le_of_lt (Real.rpow_pos_of_pos hApos _)
  have hval :
      |⟪a (s + u) Zi - a (s + u) Zj,
          predictionForce α χ row N (position Zi - position Zj)⟫_ℝ| ≤
        2 * Cψ * (signA row N) ^ (-α) := by
    calc
      |⟪a (s + u) Zi - a (s + u) Zj,
          predictionForce α χ row N (position Zi - position Zj)⟫_ℝ|
          ≤ ‖a (s + u) Zi - a (s + u) Zj‖ *
              ‖predictionForce α χ row N (position Zi - position Zj)‖ :=
              abs_real_inner_le_norm _ _
      _ ≤ (2 * Cψ) * (signA row N) ^ (-α) :=
              mul_le_mul hdiff hF (norm_nonneg _) (by positivity)
  have hcut : |1 - χ (‖velocity Zi - velocity Zj‖ / signW row N)| ≤ 1 := by
    have hw : 0 < signW row N := signW_pos row hN
    have hb := smoothCutoff_nonneg_le_one hχ
      (div_nonneg (norm_nonneg (velocity Zi - velocity Zj)) hw.le)
    exact abs_le.mpr ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  have hmul := mul_le_mul hval hcut (abs_nonneg _)
    (mul_nonneg (by positivity) hApow_nonneg)
  calc
    |cutPredictedSymbol a χ row flow n s i j u Z|
        = |⟪a (s + u) Zi - a (s + u) Zj,
            predictionForce α χ row N (position Zi - position Zj)⟫_ℝ| *
            |1 - χ (‖velocity Zi - velocity Zj‖ / signW row N)| := by
              rw [cutPredictedSymbol, abs_mul]
    _ ≤ (2 * Cψ * (signA row N) ^ (-α)) * 1 := hmul
    _ = 2 * Cψ * (signA row N) ^ (-α) := mul_one _

end RieszChaos.ProofsB
