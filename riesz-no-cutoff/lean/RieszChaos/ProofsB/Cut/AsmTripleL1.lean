module

public import RieszChaos.ProofsB.Cut.AsmVisitRates

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- A positive bound for the second norm also bounds the first norm
on a probability space. -/
theorem cut_asm_l1_of_square {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} {B : ℝ} (hB : 0 < B)
    (hF : Integrable (fun x => F x^2) μ) (hF' : (∫ x, F x^2 ∂μ) ≤ B^2) :
    (∫ x, |F x| ∂μ) ≤ B := by
  have ha : AEStronglyMeasurable (fun x => |F x|) μ := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable
  let G (x : X) := B/2+F x^2/(2*B)
  have hG : Integrable G μ := (integrable_const _).add (hF.div_const _)
  have hle (x : X) : |F x| ≤ G x := by
    have h : 2*B*|F x| ≤ B^2+F x^2 := by
      nlinarith [sq_nonneg (|F x|-B),sq_abs (F x)]
    calc
      _ ≤ (B^2+F x^2)/(2*B) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
      _ = _ := by dsimp [G]; field_simp [hB.ne'] <;> ring
  have hi : Integrable (fun x => |F x|) μ := hG.mono' ha (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs,abs_abs] using hle x)
  calc
    _ ≤ ∫ x, G x ∂μ := integral_mono hi hG hle
    _ = B/2+(∫ x, F x^2 ∂μ)/(2*B) := by
      dsimp [G]
      rw [integral_add (integrable_const _) (hF.div_const _),integral_const,integral_div]
      simp
    _ ≤ B/2+B^2/(2*B) := add_le_add_right (div_le_div_of_nonneg_right hF' (by positivity)) _
    _ = B := by field_simp [hB.ne'] <;> ring

/-- The E5 second-moment estimate gives the exact ordered triple statistic
a first-norm bound at the E6b scale. -/
theorem cut_asm_triple_l1 (hE5 : cut_E5) (D : CutTrial) :
    cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
      ∀ β : ℝ → ℝ, Measurable β → (∀ u, |β u| ≤ 1) →
      ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
      (∀ z z', |Θ z z'| ≤ switchS D.row N z z') →
      configL1Norm (D.F N) s (cut_triple D n N s β Θ) ≤ B := by
  unfold cut_uniform
  filter_upwards [hE5 D] with n hn
  intro η hη
  obtain ⟨C,hC,HC⟩ := hn (2*η) (by positivity)
  refine ⟨3*(Real.sqrt C+1),by positivity,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N hN₀ hN
  intro s hs β hβ hβ' Θ hΘ hΘ'
  let G := cut_asm_gain_scale D.row N
  let A := 3*(Real.sqrt C+1)*(N:ℝ)^η*G
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hG : 0 < G := by
    unfold G cut_asm_gain_scale S11.transcostHscale
    split_ifs <;> positivity [signH_pos D.row hN]
  have hA : 0 < A := by positivity
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
  obtain ⟨hi,hbound⟩ := hN₀ s hs β hβ hβ' Θ hΘ hΘ'
  refine cut_asm_l1_of_square hA hi (hbound.trans ?_)
  calc
    _ ≤ C * (N:ℝ)^(2*η) * (9*G^2) := by
      exact mul_le_mul_of_nonneg_left (cut_asm_triple_visit_rate D.row D.hrow hN) (by positivity)
    _ ≤ (Real.sqrt C+1)^2 * (N:ℝ)^(2*η) * (9*G^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [Real.sq_sqrt hC,Real.sqrt_nonneg C]
    _ = _ := by
      change (Real.sqrt C+1)^2 * (N:ℝ)^(2*η) * (9*G^2) = (3*(Real.sqrt C+1)*(N:ℝ)^η*G)^2
      rw [show 2*η = η*(2:ℝ) by ring,Real.rpow_mul hN'.le,Real.rpow_two]
      ring

end RieszChaos.ProofsB
