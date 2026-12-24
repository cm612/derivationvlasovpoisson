module
public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory ProbabilityTheory Set CoulombCutoff
open scoped ENNReal
universe u

/-- Exact one-sided Chernoff optimization for positive variance and confidence. -/
theorem scalar_bernstein_one_side {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (X : Fin n→Ω→ℝ)
    (b V t : ℝ) (hb : 0≤b) (hV : 0<V) (ht : 0<t)
    (hm : ∀ i,Measurable (X i)) (hind : iIndepFun X P)
    (hcent : ∀ i,∫ ω,X i ω ∂P=0)
    (hcap : ∀ i,∀ᵐ ω ∂P,|X i ω|≤b)
    (hvar : ∑ i,∫ ω,(X i ω)^2 ∂P≤V) :
    P {ω|Real.sqrt (2*V*t)+b*t/3≤∑ i,X i ω}≤ENNReal.ofReal (Real.exp (-t)) := by
  let r := Real.sqrt (2*V*t)
  let k := b/3
  let D := V+k*r
  let l := r/D
  have hr : 0<r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2=2*V*t := Real.sq_sqrt (by positivity)
  have hk : 0≤k := by dsimp [k];positivity
  have hD : 0<D := by dsimp [D];positivity
  have hl : 0≤l := by dsimp [l];positivity
  have he : 1-l*b/3=V/D := by
    dsimp [l,k,D]
    field_simp
    <;> ring
  have hpos : 0<1-l*b/3 := by rw [he];positivity
  have hl3 : l*b<3 := by linarith
  let A := l^2/(2*(1-l*b/3))
  have hA : 0≤A := by dsimp [A];positivity
  have hchern := bernstein_chernoff_sum P X b hm hind hcap l hl
    (fun i=>A*∫ ω,(X i ω)^2 ∂P)
    (fun i=>bernstein_mgf_le_of_centred P (X i) b hb (hm i) (hcent i) (hcap i) l hl hl3)
    (r+b*t/3)
  refine hchern.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [←Finset.mul_sum]
  have hvar' := mul_le_mul_of_nonneg_left hvar hA
  have hid : -l*(r+b*t/3)+A*V= -t := by
    dsimp [A]
    rw [he]
    dsimp [l,D,k]
    field_simp
    nlinarith only [hr2,congrArg (fun x:ℝ=>b*r*x) hr2,congrArg (fun x:ℝ=>V*x) hr2]
  linarith

theorem scalar_bernstein_signed_precise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (X : Fin n→Ω→ℝ)
    (b V t : ℝ) (hb : 0≤b) (ht : 0≤t)
    (hm : ∀ i,Measurable (X i)) (hind : iIndepFun X P)
    (hcent : ∀ i,∫ ω,X i ω ∂P=0)
    (hcap : ∀ i,∀ᵐ ω ∂P,|X i ω|≤b)
    (hvar : ∑ i,∫ ω,(X i ω)^2 ∂P≤V) :
    P {ω|Real.sqrt (2*V*t)+b*t/3< |∑ i,X i ω| }≤ENNReal.ofReal (2*Real.exp (-t)) := by
  have hs (i : Fin n) : 0≤∫ ω,(X i ω)^2 ∂P := integral_nonneg fun _=>sq_nonneg _
  have hV0 : 0≤V := (Finset.sum_nonneg fun i _=>hs i).trans hvar
  by_cases ht0 : t=0
  · subst t
    calc _ ≤ 1 := prob_le_one
      _ ≤ _ := by norm_num
  by_cases hVeq : V=0
  · subst V
    have hint (i : Fin n) : Integrable (fun ω=>(X i ω)^2) P := by
      apply Integrable.of_bound ((hm i).pow_const 2).aestronglyMeasurable (b^2)
      filter_upwards [hcap i] with ω hω
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have hzero (i : Fin n) : (∫ ω,(X i ω)^2 ∂P)=0 := le_antisymm
      ((Finset.single_le_sum (f:=fun j=>∫ ω,(X j ω)^2 ∂P) (fun j _=>hs j) (Finset.mem_univ i)).trans hvar) (hs i)
    have hae (i : Fin n) : ∀ᵐ ω ∂P,X i ω=0 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun ω=>sq_nonneg (X i ω))) (hint i)).mp (hzero i)
      filter_upwards [h] with ω hω
      exact sq_eq_zero_iff.mp (by simpa using hω)
    have hh : ∀ᵐ ω ∂P,∀ i,X i ω=0 := ae_all_iff.mpr hae
    have hn : P {ω|Real.sqrt (2*(0:ℝ)*t)+b*t/3< |∑ i,X i ω| }=0 := by
      have hp : ∀ᵐ ω ∂P,¬(Real.sqrt (2*(0:ℝ)*t)+b*t/3< |∑ i,X i ω|) := by
        filter_upwards [hh] with ω hω
        simp [hω,not_lt.mpr (show 0≤b*t/3 by positivity)]
      simpa only [not_not] using ae_iff.mp hp
    rw [hn];exact zero_le
  have hVpos : 0<V := lt_of_le_of_ne hV0 (Ne.symm hVeq)
  have htpos : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
  let R := Real.sqrt (2*V*t)+b*t/3
  have h1 := scalar_bernstein_one_side P X b V t hb hVpos htpos hm hind hcent hcap hvar
  have h2 := scalar_bernstein_one_side P (fun i ω=>-X i ω) b V t hb hVpos htpos
    (fun i=>(hm i).neg) (hind.comp (fun _=>fun x : ℝ=>-x) (fun _=>measurable_neg))
    (fun i=>by simp [integral_neg,hcent i])
    (fun i=>by simpa only [abs_neg] using hcap i) (by simpa using hvar)
  have hsub : {ω|R< |∑ i,X i ω| }⊆{ω|R≤∑ i,X i ω}∪{ω|R≤∑ i,-X i ω} := by
    intro ω hω
    simp only [mem_setOf_eq,mem_union,Finset.sum_neg_distrib] at hω⊢
    rcases le_abs'.mp hω.le with h|h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  change P {ω|R< |∑ i,X i ω| }≤_
  calc _≤P ({ω|R≤∑ i,X i ω}∪{ω|R≤∑ i,-X i ω}) := measure_mono hsub
    _≤_ := measure_union_le _ _
    _≤ENNReal.ofReal (Real.exp (-t))+ENNReal.ofReal (Real.exp (-t)) := add_le_add h1 h2
    _=_ := by rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le];ring_nf

theorem scalar_bernstein_independent_proof {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (Y : Fin n → α → ℝ) (hY : ∀ e, Measurable (Y e)) {c V t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hcap : ∀ e z, |Y e z - ∫ z', Y e z' ∂μ| ≤ c)
    (hV : ∑ e, ∫ z, (Y e z - ∫ z', Y e z' ∂μ) ^ 2 ∂μ ≤ V) :
    (Measure.pi fun _ : Fin n => μ)
        {ω | Real.sqrt (2 * V * t) + c * t / 3 < |∑ e, Y e (ω e) - ∑ e, ∫ z', Y e z' ∂μ| } ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  let m (i : Fin n) := ∫ z,Y i z ∂μ
  let f (i : Fin n) (z : α) := Y i z-m i
  have hf (i : Fin n) : Measurable (f i) := (hY i).sub measurable_const
  have hfi (i : Fin n) : Integrable (f i) μ := Integrable.of_bound (hf i).aestronglyMeasurable c
    (Filter.Eventually.of_forall fun z=>by simpa [f,m,Real.norm_eq_abs] using hcap i z)
  have hYi (i : Fin n) : Integrable (Y i) μ := by
    have he : Y i=fun z=>f i z+m i := by funext z;dsimp [f];ring
    rw [he]
    exact (hfi i).add (integrable_const _)
  have hfc (i : Fin n) : ∫ z,f i z ∂μ=0 := by
    unfold f
    rw [integral_sub (hYi i) (integrable_const _)]
    simp [m]
  let P := Measure.pi (fun _ : Fin n=>μ)
  let X (i : Fin n) (ω : Fin n→α) := f i (ω i)
  have hInt (i : Fin n) (g : α→ℝ) (hg : Measurable g) :
      ∫ ω,g (ω i) ∂P=∫ z,g z ∂μ := by
    have hm := measurePreserving_eval (fun _ : Fin n=>μ) i
    have he := integral_map (μ:=P) (φ:=Function.eval i) hm.measurable.aemeasurable (f:=g)
      (by rw [show P.map (Function.eval i)=μ from hm.map_eq];exact hg.aestronglyMeasurable)
    rw [show P.map (Function.eval i)=μ from hm.map_eq] at he
    exact he.symm
  have hXm (i : Fin n) : Measurable (X i) := (hf i).comp (measurable_pi_apply i)
  have hind : iIndepFun X P := iIndepFun_pi (μ:=fun _ : Fin n=>μ) (fun i=>(hf i).aemeasurable)
  have hcent (i : Fin n) : ∫ ω,X i ω ∂P=0 := (hInt i (f i) (hf i)).trans (hfc i)
  have hbd (i : Fin n) : ∀ᵐ ω ∂P,|X i ω|≤c := Filter.Eventually.of_forall fun ω=>hcap i (ω i)
  have hvar : ∑ i,∫ ω,(X i ω)^2 ∂P≤V := by
    calc _=∑ i,∫ z,(f i z)^2 ∂μ := Finset.sum_congr rfl fun i _=>hInt i _ ((hf i).pow_const 2)
      _≤_ := hV
  have H := scalar_bernstein_signed_precise P X c V t hc ht hXm hind hcent hbd hvar
  have he (ω : Fin n→α) : ∑ i,X i ω=∑ i,Y i (ω i)-∑ i,m i := by
    simp only [X,f,Finset.sum_sub_distrib]
  simpa only [he,m,P] using H
end ChaosF.Proofs
