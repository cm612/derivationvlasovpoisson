module
public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ChaosF.Proofs
universe u

theorem row_mgf {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω→ℝ) (hX : Measurable X) (h01 : ∀ ω,0≤X ω ∧ X ω≤1)
    (l : ℝ) (hl : 0≤ l) :
    mgf X P l ≤ Real.exp ((Real.exp l-1)*∫ ω,X ω ∂P) := by
  have hXi : Integrable X P := Integrable.of_bound hX.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (h01 ω).1];exact (h01 ω).2)
  have hEi : Integrable (fun ω=>Real.exp (l*X ω)) P :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable
      (Real.exp l) (Filter.Eventually.of_forall fun ω=>by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (h01 ω).2 hl]))
  have hLi : Integrable (fun ω=>1+(Real.exp l-1)*X ω) P :=
    (integrable_const (1:ℝ)).add (hXi.const_mul _)
  have hmono := integral_mono hEi hLi (fun ω=>by
    have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ l) (show 0≤1-X ω by linarith [(h01 ω).2])
      (h01 ω).1 (by ring : 1-X ω+X ω=1)
    simp at h
    rw [mul_comm l]
    linarith)
  have he : (∫ ω,1+(Real.exp l-1)*X ω ∂P)=1+(Real.exp l-1)*∫ ω,X ω ∂P := by
    rw [integral_add (integrable_const _) (hXi.const_mul _),integral_const_mul]
    simp
  calc mgf X P l = ∫ ω,Real.exp (l*X ω) ∂P := rfl
    _ ≤ _ := hmono
    _ = _ := he
    _ ≤ _ := by simpa [add_comm] using (Real.add_one_le_exp ((Real.exp l-1)*∫ ω,X ω ∂P))

theorem row_sum_tail_proof {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hm : ∀ l, Measurable (X l)) (h01 : ∀ l ω, 0 ≤ X l ω ∧ X l ω ≤ 1)
    (hind : iIndepFun X P) {m t : ℝ} (hmean : ∑ l, ∫ ω, X l ω ∂P ≤ m) (ht : Real.exp 1 * m ≤ t) :
    P {ω | t ≤ ∑ l, X l ω} ≤ ENNReal.ofReal ((Real.exp 1 * m / t) ^ t) := by
  classical
  have hXi (i : Fin n) : Integrable (X i) P := Integrable.of_bound (hm i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (h01 i ω).1];exact (h01 i ω).2)
  have hX0 (i : Fin n) : 0≤∫ ω,X i ω ∂P := integral_nonneg (fun ω=>(h01 i ω).1)
  have hm0 : 0≤ m := (Finset.sum_nonneg fun i _=>hX0 i).trans hmean
  have ht0 : 0≤ t := (mul_nonneg (Real.exp_pos _).le hm0).trans ht
  by_cases ht' : t=0
  · subst t
    simp only [Real.rpow_zero,ENNReal.ofReal_one]
    simpa using (measure_mono (μ:=P) (Set.subset_univ {ω | (0:ℝ) ≤ ∑ l,X l ω}))
  by_cases hm' : m=0
  · subst m
    have hzero (i : Fin n) : (∫ ω,X i ω ∂P)=0 := le_antisymm
      ((Finset.single_le_sum (f:=fun i=>∫ ω,X i ω ∂P) (fun j _=>hX0 j) (Finset.mem_univ i)).trans hmean) (hX0 i)
    have hae (i : Fin n) : ∀ᵐ ω ∂P, X i ω=0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω=>(h01 i ω).1) (hXi i)).mp (hzero i)
    have hh : ∀ᵐ ω ∂P,∀ i,X i ω=0 := ae_all_iff.mpr hae
    have hn : P {ω | t ≤ ∑ i,X i ω}=0 := by
      have hna : ∀ᵐ ω ∂P, ¬ t ≤ ∑ i,X i ω := by
        filter_upwards [hh] with ω hω
        simp [hω,show ¬ t≤0 from not_le.mpr (lt_of_le_of_ne ht0 (Ne.symm ht'))]
      simpa only [not_not] using ae_iff.mp hna
    simp [hn]
  have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm')
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht')
  let l := Real.log (t/m)
  have hratio : Real.exp 1 ≤ t/m := (le_div_iff₀ hmpos).mpr ht
  have he1 : (1:ℝ)≤Real.exp 1 := by simpa using Real.exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num)
  have h1 : 1≤ t/m := he1.trans hratio
  have hl : 0≤ l := Real.log_nonneg h1
  have hel : Real.exp l=t/m := Real.exp_log (by positivity)
  have habs : ∀ i, ∀ᵐ ω ∂P, |X i ω|≤1 := fun i=>Filter.Eventually.of_forall fun ω=>by
    rw [abs_of_nonneg (h01 i ω).1];exact (h01 i ω).2
  refine (CoulombCutoff.bernstein_chernoff_sum P X 1 hm hind habs l hl
    (fun i=>(Real.exp l-1)*∫ ω,X i ω ∂P) (fun i=>row_mgf P (X i) (hm i) (h01 i) l hl) t).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hcoef : 0≤Real.exp l-1 := by rw [hel];linarith
  have hs : ∑ i,(Real.exp l-1)*∫ ω,X i ω ∂P≤ t-m := by
    rw [←Finset.mul_sum]
    calc _ ≤ (Real.exp l-1)*m := mul_le_mul_of_nonneg_left hmean hcoef
      _ = _ := by rw [hel];field_simp
  have he : (Real.exp 1*m/t)^t=Real.exp (t*(1-l)) := by
    rw [Real.rpow_def_of_pos (by positivity),Real.log_div (by positivity) ht',
      Real.log_mul (Real.exp_pos _).ne' hm',Real.log_exp]
    congr 1
    dsimp [l]
    rw [Real.log_div ht' hm']
    ring
  rw [he]
  apply Real.exp_le_exp.mpr
  nlinarith

end ChaosF.Proofs
