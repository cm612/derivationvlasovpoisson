module

public import RieszChaos.ProofsB.Cut.ForestSymbolEnvelope
public import RieszChaos.ProofsB.Cut.ForestVisitGood

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- Fourth moment at each fixed offset, uniform in base time and iteration. -/
theorem cut_forest_symbol_fourth (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g)
    (ha : ∀ N, UniformPolynomialSymbolBounds D.T (D.a N))
    (ha0 : ∃ a, ∀ N, D.a N = a) :
    ∃ A e : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Icc 0 (signH D.row N),
      let P := cut_raw D n N s i j u
      let μ := productLaw (D.F N) s N
      Integrable (fun Z => P Z ^ 2) μ ∧ MemLp (fun Z => P Z ^ 2) (ENNReal.ofReal 2) μ ∧
      (∫ Z, P Z ^ 4 ∂μ) ≤ A * (N : ℝ) ^ e := by
  obtain ⟨k, A, e, hA, henv⟩ := cut_forest_symbol_envelope D hf ha ha0
  obtain ⟨C, hC, hC'⟩ := cut_repeat_sym_mark_moment hf (4 * k)
  refine ⟨16 * A ^ 4 * C, 4 * e, by positivity, ?_⟩
  intro N hN s hs n hn i j hij u hu P μ
  have hs' := profileTimeInterval_subset hs
  let _ := hf.isProbabilityMeasure_vlasovMeasure D.frame hs'
  have hμ : μ = productLaw D.g s N := by simp [μ, hF N]
  let _ : IsFiniteMeasure μ := by rw [hμ, productLaw_eq_pi]; infer_instance
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let U := A * (N : ℝ) ^ e
  have hU : 0 ≤ U := by positivity
  let g := fun l (Z : Config N) => japaneseBracket (Z l) ^ (4 * k)
  have hbound := henv N hN s hs n hn i j hij u hu
  have hm : Measurable P := cut_visit_fixed_meas D n N hN s u i j
  have hi (l : Fin N) : Integrable (g l) μ := by
    rw [hμ]
    exact cut_repeat_sym_integrable_eval hf hs' N l _
  have hi' (l : Fin N) : (∫ Z, g l Z ∂μ) ≤ C := by
    rw [hμ]
    rw [show (fun Z => g l Z) = fun Z => japaneseBracket (Z l) ^ (4 * k) from rfl,
      cut_repeat_sym_moment_eval (T := D.T)]
    exact hC' s hs'
  have hpoint (Z : Config N) : P Z ^ 4 ≤ (8 * U ^ 4) * (g i Z + g j Z) := by
    rw [← pow_abs_two_mul (n := 2) (P Z)]
    have hni : 0 ≤ japaneseBracket (Z i) ^ k := pow_nonneg (japaneseBracket_pos _).le _
    have hnj : 0 ≤ japaneseBracket (Z j) ^ k := pow_nonneg (japaneseBracket_pos _).le _
    calc
      _ ≤ (U * (japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (hbound Z) 4
      _ ≤ U ^ 4 * ((2 : ℝ) ^ (4 - 1 : ℕ) * ((japaneseBracket (Z i) ^ k) ^ 4 +
          (japaneseBracket (Z j) ^ k) ^ 4)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (add_pow_le hni hnj 4) (by positivity)
      _ = _ := by simp only [g, pow_mul, Nat.mul_comm 4 k]; ring
  have hdom := ((hi i).add (hi j)).const_mul (8 * U ^ 4)
  have h4 : Integrable (fun Z => P Z ^ 4) μ :=
    hdom.mono' (hm.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun Z => by rw [Real.norm_of_nonneg (by positivity)]; exact hpoint Z)
  have h2lp : MemLp (fun Z => P Z ^ 2) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2
    simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using h4
  refine ⟨h2lp.integrable (by norm_num), h2lp, ?_⟩
  calc
    _ ≤ ∫ Z, (8 * U ^ 4) * (g i Z + g j Z) ∂μ :=
      integral_mono h4 hdom hpoint
    _ = (8 * U ^ 4) * ((∫ Z, g i Z ∂μ) + ∫ Z, g j Z ∂μ) := by
      rw [integral_const_mul, integral_add (hi i) (hi j)]
    _ ≤ (8 * U ^ 4) * (C + C) :=
      mul_le_mul_of_nonneg_left (add_le_add (hi' i) (hi' j)) (by positivity)
    _ = _ := by
      dsimp [U]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ)^e) 4, ← Real.rpow_mul hN₀.le,
        show e * ((4 : ℕ) : ℝ) = 4 * e by norm_num [mul_comm]]
      ring

end RieszChaos.ProofsB
