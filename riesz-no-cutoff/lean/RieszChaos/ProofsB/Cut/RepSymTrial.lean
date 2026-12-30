module

public import RieszChaos.ProofsB.Cut.RepSymGood
public import RieszChaos.ProofsB.Cut.RepSymMoment
public import RieszChaos.ProofsB.Cut.RepTailLaw
public import RieszChaos.ProofsB.Cut.RepPolyTail
public import RieszChaos.ProofsB.Cut.ChartDecay

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- E1 for a polynomial symbol under the ordinary sampling law. -/
theorem cut_repeat_polynomial_trial (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds D.T a) (haeq : ∀ N, D.a N = a) :
    cut_uniform D (fun N => signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)))
      fun n N s B => ∀ i j : Fin N, i ≠ j →
        let X := fun Z => (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2
        Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B := by
  obtain ⟨C, hC, hW⟩ := cut_chart_ordinary_weight D hf hF
  let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
  let _ : IsFiniteMeasure ν := cut_chart_weight_finite C
  let Q := (ν univ * 64).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hco : ENNReal.ofReal Q = ν univ * 64 := ENNReal.ofReal_toReal
    (ENNReal.mul_ne_top (measure_ne_top ν _) (by norm_num))
  obtain ⟨A,e,hA,hfourth⟩ := cut_repeat_sym_fourth D hf hF
    (fun N => (haeq N).symm ▸ ha) ⟨a,haeq⟩
  unfold cut_uniform
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hchart : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Ioc 0 (signH D.row N),
        ((productLaw D.g s N).restrict
          {Z : Config N | PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}).map
            (fun Z => position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
              position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)) ≤
          ENNReal.ofReal Q • (volume : Measure Pos) := by
    filter_upwards [cut_chart_trial D hf] with N hN
    intro s hs i j hij u hu
    rw [hco]
    have hc := (hN s hs n hn (cut_chart_weight C) (cut_chart_weight_meas C)
      (hW N s hs) i j hij u (Ioc_subset_Icc_self hu)).1
    rwa [hF N] at hc
  intro η hη
  obtain ⟨σ,hσ,K,hK,hgood⟩ := cut_repeat_sym_good D.hα hf D.frame D.hχ D.hrow D.hd
    hn ha hQ hchart hη
  let c := (D.row.h : ℝ) + (D.row.Rstar : ℝ) * (2 * (D.row.d : ℝ))
  let b := e + 2 * c + 1
  refine ⟨K + A ^ (1 / 2 : ℝ), by positivity, ?_⟩
  filter_upwards [hgood, cut_repeat_mark_tail_eventually hf D.frame hσ b,
    prediction_good_probability_row_uniform D.hα D.hrow D.hd hf D.frame D.hχ b,
    eventually_ge_atTop (2 : ℕ)] with N hg hmark hbad hN
  intro s hs i j hij P
  let μ := productLaw (D.F N) s N
  let G := {Z : Config N | PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}
  let E := {Z : Config N | ∀ k : Fin N, japaneseBracket (Z k) < (N : ℝ) ^ σ}
  let B := E ∩ G
  let M := signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ))
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  let _ : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN1 s (profileTimeInterval_subset hs)
  let _ : IsFiniteMeasure μ := by dsimp [μ]; rw [productLaw_eq_pi]; infer_instance
  have hG : MeasurableSet G := cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N
  have hE : MeasurableSet E := by
    have hj : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    have heq : E = ⋂ k : Fin N, {Z : Config N | japaneseBracket (Z k) < (N : ℝ) ^ σ} := by
      ext Z
      simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun k : Fin N =>
      measurableSet_lt (hj.measurable.comp (measurable_pi_apply k)) measurable_const
  have hB : MeasurableSet B := hE.inter hG
  have hi := hfourth N hN1 s hs n hn i j hij
  have hgood' : (∫ Z in B, P Z ∂μ) ≤ K * (N : ℝ)^η * M := by
    have hh := hg s hs i j hij
    dsimp only at hh
    change (∫ Z, P Z ∂μ.restrict B) ≤ _
    rw [show μ.restrict B = ((productLaw D.g s N).restrict G).restrict E by
      rw [Measure.restrict_restrict hE]; simp [μ,hF N,B]]
    simpa only [P, cut_raw, haeq N] using hh
  have htE : μ.real Eᶜ ≤ (N : ℝ) ^ (-b) := by
    rw [show Eᶜ = {Z : Config N | ∃ k : Fin N, (N : ℝ)^σ ≤ japaneseBracket (Z k)} by
      ext Z; simp [E, not_lt]]
    simpa only [μ,hF N] using hmark s hs
  have htG : μ.real Gᶜ ≤ (N : ℝ) ^ (-b) := by
    simpa only [μ,hF N,G,Set.compl_ofPred] using hbad s hs
  have htB : μ.real Bᶜ ≤ (N : ℝ) ^ (-(e + 2 * c)) := calc
    _ ≤ μ.real Eᶜ + μ.real Gᶜ := by rw [show Bᶜ = Eᶜ ∪ Gᶜ from compl_inter E G]; exact measureReal_union_le _ _
    _ ≤ 2 * (N : ℝ) ^ (-b) := by linarith
    _ ≤ (N : ℝ) * (N : ℝ) ^ (-b) := mul_le_mul_of_nonneg_right hN2 (by positivity)
    _ = _ := by
      calc
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-b) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hNp]; congr 1; dsimp [b]; ring
  have ht := cut_repeat_poly_tail hB.compl hi.2.1 hNp hA hi.2.2 htB
  have hM : M = (N : ℝ)^(-c) := by
    dsimp [M,c,signH,signRstar,lengthScale]
    rw [show -((D.row.h : ℝ) + (D.row.Rstar : ℝ) * (2 * (D.row.d : ℝ))) =
      -(D.row.h : ℝ) + (-(D.row.Rstar : ℝ)) * (2 * (D.row.d : ℝ)) by ring,
      Real.rpow_add hNp, Real.rpow_mul hNp.le]
  have hpow : 1 ≤ (N : ℝ)^η := Real.one_le_rpow (by linarith) hη.le
  refine ⟨hi.1, ?_⟩
  rw [← integral_add_compl hB hi.1]
  calc
    _ ≤ K * (N : ℝ)^η * M + A ^ (1 / 2 : ℝ) * M := add_le_add hgood' (by simpa only [hM] using ht)
    _ ≤ K * (N : ℝ)^η * M + A ^ (1 / 2 : ℝ) * (N : ℝ)^η * M := by
      have hmono := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Real.rpow_nonneg hA (1 / 2 : ℝ)) hpow)
        (show 0 ≤ M by rw [hM]; positivity)
      exact add_le_add le_rfl hmono
    _ = _ := by ring

end RieszChaos.ProofsB
