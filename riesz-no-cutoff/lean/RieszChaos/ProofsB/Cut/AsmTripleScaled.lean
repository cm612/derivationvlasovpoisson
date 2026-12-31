module

public import RieszChaos.ProofsB.Cut.AsmTripleL1
public import RieszChaos.ProofsB.Cut.TrpRepeated
public import RieszChaos.ProofsB.Cut.TripleIndex
public import RieszChaos.ProofsB.S11Scale

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped BigOperators

/-- The first norm and integrability of the ordered triple statistic,
rescaled for arbitrary positive bounds on the two multipliers. -/
theorem cut_asm_triple_scaled_l1 (E5 : cut_E5) (D : CutTrial) :
    cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
      ∀ (β : ℝ → ℝ) (Θ : Phase → Phase → ℝ) (A K : ℝ),
      0 < A → 0 < K → Measurable β → Measurable (Function.uncurry Θ) →
      (∀ u ∈ Ioc (20*signm D.row N) (signH D.row N), |β u| ≤ A) →
      (∀ z w, |Θ z w| ≤ K*switchS D.row N z w) →
      Integrable (cut_triple D n N s β Θ) (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s (cut_triple D n N s β Θ) ≤ A*K*B := by
  have HL := cut_asm_triple_l1 E5 D
  have HI := E5 D
  unfold cut_uniform
  filter_upwards [HL,HI] with n hl hi
  intro η hη
  obtain ⟨C,hC,HC⟩ := hl η hη
  obtain ⟨C',hC',HC'⟩ := hi η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,HC',eventually_ge_atTop (1:ℕ),
    S11.eventually_forty_m_le_h D.row D.hrow] with N HL HI hN h₀
  intro s hs β Θ A K hA hK hβ hΘ hβb hΘb
  let l := 20*signm D.row N
  let h := signH D.row N
  let μ := productLaw (D.F N) s N
  have hm := signm_pos D.row hN
  have hlh : l ≤ h := by dsimp [l,h]; linarith only [h₀,hm]
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  let β' := (Ioc l h).indicator (fun u => β u/A)
  let Θ' (z w : Phase) := Θ z w/K
  have hβ'm : Measurable β' := (hβ.div_const _).indicator measurableSet_Ioc
  have hΘ'm : Measurable (Function.uncurry Θ') := hΘ.div_const _
  have hβ'b (u : ℝ) : |β' u| ≤ 1 := by
    by_cases hu : u ∈ Ioc l h
    · dsimp only [β']
      rw [indicator_of_mem hu,abs_div,abs_of_pos hA,div_le_one hA]
      exact hβb u hu
    · dsimp only [β']
      rw [indicator_of_notMem hu,abs_zero]
      exact zero_le_one
  have hΘ'b (z w : Phase) : |Θ' z w| ≤ switchS D.row N z w := by
    unfold Θ'
    rw [abs_div,abs_of_pos hK,div_le_iff₀ hK,mul_comm]
    exact hΘb z w
  let P := cut_triple D n N s β Θ
  let P' := cut_triple D n N s β' Θ'
  have heP (Z : Config N) : P Z = (A*K)*P' Z := by
    have hpair (i j k : Fin N) :
        (∫ u in l..h, β u*cut_raw D n N s i j u Z*Θ (Z i) (Z k)) =
          (A*K)*(∫ u in l..h, β' u*cut_raw D n N s i j u Z*Θ' (Z i) (Z k)) := by
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [intervalIntegral.integral_of_le hlh]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      dsimp only [β',Θ']
      rw [indicator_of_mem hu]
      field_simp [hA.ne',hK.ne']
    unfold P P' cut_triple
    calc
      _ = ((N:ℝ)*signm D.row N)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ predictionIndexSet i j,
            (A*K)*(∫ u in l..h, β' u*cut_raw D n N s i j u Z*Θ' (Z i) (Z k))) :=
        congrArg (((N:ℝ)*signm D.row N)⁻¹ * ·) (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hpair i j k)
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        dsimp [l,h]
        ring
  obtain ⟨hP₂,_⟩ := HI s hs β' hβ'm hβ'b Θ' hΘ'm hΘ'b
  have hPm : Measurable P' := by
    have he : P' = fun Z => ((N:ℝ)*signm D.row N)⁻¹ *
        ∑ a : CutTripleIndex N, cut_triple_piece D n N s β' Θ' a Z :=
      funext (cut_triple_index_sum D n N s β' Θ')
    rw [he]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun a _ =>
      cut_triple_piece_measurable D n N hN s hlh a β' hβ'm Θ' hΘ'm)
  have hPi : Integrable P' μ := by
    refine ((integrable_const (1:ℝ)).add hP₂).mono' hPm.aestronglyMeasurable ?_
    exact ae_of_all _ fun Z => by
      change ‖P' Z‖ ≤ 1+P' Z^2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|P' Z|-1),sq_abs (P' Z),sq_nonneg (P' Z)]
  refine ⟨(hPi.const_mul (A*K)).congr (ae_of_all _ fun Z => (heP Z).symm),?_⟩
  have hPL := HL s hs β' hβ'm hβ'b Θ' hΘ'm hΘ'b
  unfold configL1Norm at hPL ⊢
  have heP' : ∀ Z : Config N, |P Z| = (A*K)*|P' Z| := by
    intro Z
    rw [heP,abs_mul,abs_of_pos (mul_pos hA hK)]
  calc
    _ = ∫ Z, (A*K)*|P' Z| ∂μ := integral_congr_ae (ae_of_all _ heP')
    _ = A*K*(∫ Z, |P' Z| ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hPL (by positivity)

end RieszChaos.ProofsB
