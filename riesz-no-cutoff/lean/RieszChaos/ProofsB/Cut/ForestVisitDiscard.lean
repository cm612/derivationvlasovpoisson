module

public import RieszChaos.ProofsB.Cut.ForestSymbolDiscard
public import RieszChaos.ProofsB.Cut.ForestVisitTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_forest_visit_discard {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : ∀ x, g x ≤ 4) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hm : μ univ ≤ ENNReal.ofReal R)
    (hb : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) ≤ ENNReal.ofReal (C * R)) :
    (∫⁻ x, ENNReal.ofReal (|f x| * g x) ∂μ) ≤ ENNReal.ofReal ((C+1)*4 * R) := by
  let F := fun x => ENNReal.ofReal ((f x)^2)
  have hF : Measurable F := (hf.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, (F x + 1) * ENNReal.ofReal 4 ∂μ := by
      refine lintegral_mono fun x => ?_
      have h : |f x| ≤ (f x)^2 + 1 := by nlinarith [sq_abs (f x),sq_nonneg (|f x|-1)]
      have H := (mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h (by norm_num))
      refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_one]
    _ ≤ (ENNReal.ofReal (C*R) + ENNReal.ofReal R) * ENNReal.ofReal 4 := by
      have hmF : Measurable (fun x => F x + 1) := hF.add measurable_const
      rw [lintegral_mul_const _ hmF,lintegral_add_left hF,lintegral_const,
        one_mul]
      exact mul_le_mul' (add_le_add hb hm) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) hR,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem cut_visit_symbol_tail (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    (heq : ∀ N, D.a N = a) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j k l : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N),
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal (|cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z)
        ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal (K * (N:ℝ)^(-P)) := by
  obtain ⟨K,hK,H⟩ := cut_forest_symbol_second_tail D hf hF ha heq hδ P
  refine ⟨(K+1)*4,by positivity,?_⟩
  filter_upwards [H,cut_tri_ordinary_tail_probability D hf hF hδ P,
    eventually_ge_atTop (1:ℕ)] with N H hp hN
  intro s hs n hn i j k l hij u hu
  refine cut_forest_visit_discard _ (cut_visit_fixed_meas D n N hN s u i j)
    (cut_visit_block_le_four D.row i j k l) hK (by positivity) ?_ (H s hs n hn i j hij u hu)
  rw [Measure.restrict_apply_univ]
  exact hp s hs

end RieszChaos.ProofsB
