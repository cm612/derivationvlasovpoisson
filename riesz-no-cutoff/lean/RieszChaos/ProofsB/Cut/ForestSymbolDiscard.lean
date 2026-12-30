module

public import RieszChaos.ProofsB.Cut.ForestSymbolTail
public import RieszChaos.ProofsB.Cut.TriOrdinaryTail
public import RieszChaos.ProofsB.Cut.RepPolyTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_forest_symbol_second_tail (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    (heq : ∀ N, D.a N = a) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N),
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal ((cut_raw D n N s i j u Z)^2) ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (K * (N:ℝ)^(-P)) := by
  obtain ⟨C,e,hC,H⟩ := cut_forest_symbol_fourth D hf hF (fun N => by rw [heq N]; exact ha)
    ⟨a,heq⟩
  refine ⟨C ^ (1 / 2 : ℝ),Real.rpow_nonneg hC _,?_⟩
  filter_upwards [cut_tri_ordinary_tail_probability D hf hF hδ (e+2*P),
    eventually_ge_atTop (1:ℕ)] with N hT hN
  intro s hs n hn i j hij u hu
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hi : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s ⟨hs.1,by linarith [hs.2]⟩
  have hp : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have ht : μ.real Gᶜ ≤ (N:ℝ)^(-(e+2*P)) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hT s hs)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨hint,hlp,hm⟩ := H N hN s hs n hn i j hij u hu
  have hb := cut_repeat_poly_tail (P := cut_raw D n N s i j u)
    (cut_tri_good_marks_measurable D hf s hs N δ).compl hlp hN' hC hm ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ fun Z => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb

end RieszChaos.ProofsB
