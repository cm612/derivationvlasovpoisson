module
public import ChaosF.Section5.Proofs.MidFibreFinite
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def midBoolLaw : Measure Bool := uniformOn Set.univ

theorem mid_bool_law_eq : midBoolLaw=(2:ℝ≥0∞)⁻¹ • Measure.count := by
  unfold midBoolLaw uniformOn ProbabilityTheory.cond
  rw [Measure.restrict_univ,←(Finset.coe_univ (α:=Bool)),Measure.count_apply_finset,Finset.card_univ]
  norm_num

theorem mid_bool_law_int (a : ℝ) :
    (∫ x, (if x then a else -a) ∂midBoolLaw)=0 ∧
    (∫ x, (if x then a else -a)^2 ∂midBoolLaw)=a^2 := by
  rw [mid_bool_law_eq,integral_smul_measure,integral_smul_measure,integral_count,integral_count]
  simp

/-- A fixed row of real coordinates has a subexponential
Rademacher tail at the square-root row energy, with every possible
colour included. The proof uses the existing signed product test. -/
theorem mid_colour_sign_tail {N : ℕ} (a : Fin N→ℝ) (σ L : ℝ) (hσ : 0<σ)
    (hs : ∑ k,a k^2≤σ^2) :
    ((univ.filter (fun c : Fin N→Bool=>L*σ≤|∑ k,if c k then a k else -a k|)).card:ℝ)≤
      (2:ℝ)^N*(2*Real.exp (2-L)) := by
  let μ := midBoolLaw
  letI : IsProbabilityMeasure μ := by unfold μ midBoolLaw; infer_instance
  let X := fun k (x : Bool)=>if x then a k else -a k
  have hX (k : Fin N) : Integrable (X k) μ ∧ Integrable (fun x=>(X k x)^2) μ ∧ (∫ x,X k x ∂μ)=0 := by
    have hm : Measurable (X k) := measurable_of_finite (X k)
    refine ⟨?_,?_,?_⟩
    · exact (integrable_const (|a k|)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x=>by cases x <;> simp [X,Real.norm_eq_abs])
    · exact (integrable_const ((a k)^2)).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x=>by cases x <;> simp [X,Real.norm_eq_abs])
    · exact (mid_bool_law_int (a k)).1
  have hvar : (∑ k,∫ x,(X k x)^2 ∂μ)≤σ^2 := by
    simp_rw [show ∀ k,(∫ x,(X k x)^2 ∂μ)=a k^2 from fun k=>(mid_bool_law_int (a k)).2]
    exact hs
  have hcap (k : Fin N) (x : Bool) : |σ⁻¹*X k x|≤1 := by
    have hk : (a k)^2≤σ^2 := (single_le_sum (f:=fun j=>a j^2) (fun j _=>sq_nonneg _) (mem_univ k)).trans hs
    have hka : |a k|≤σ := by nlinarith only [sq_abs (a k),abs_nonneg (a k),hk,hσ]
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hσ.le)]
    have he : |X k x|=|a k| := by cases x <;> simp [X]
    rw [he]
    exact (mul_le_mul_of_nonneg_left hka (inv_nonneg.mpr hσ.le)).trans_eq (inv_mul_cancel₀ hσ.ne')
  have htail := mid_signed_tail_fintype (fun _ : Fin N=>μ) X σ⁻¹ (L*σ) (inv_nonneg.mpr hσ.le) hX
  have hset : {Z : Fin N→Bool | (∀ i,|σ⁻¹*X i (Z i)|≤1) ∧ L*σ≤|∑ i,X i (Z i)|}=
      (univ.filter (fun c : Fin N→Bool=>L*σ≤|∑ k,if c k then a k else -a k|):Set (Fin N→Bool)) := by
    ext c
    constructor
    · intro hc; exact mem_filter.mpr ⟨mem_univ _,hc.2⟩
    · intro hc; exact ⟨fun i=>hcap i (c i),(mem_filter.mp hc).2⟩
  rw [hset] at htail
  have he : (Measure.pi (fun _ : Fin N=>μ))=uniformOn (Set.univ : Set (Fin N→Bool)) := by
    have h := (uniformOn_pi (f:=fun _ : Fin N=>(Set.univ:Set Bool))).symm
    have hu : Set.univ.pi (fun _ : Fin N=>(Set.univ:Set Bool))=(Set.univ:Set (Fin N→Bool)) := by ext x; simp
    rwa [hu] at h
  rw [he,uniformOn_univ,Measure.count_apply_finset'] at htail
  swap
  · exact (univ.filter _).measurableSet
  have htail' := htail.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    have h := mul_le_mul_of_nonneg_left hvar (show 0≤2*(σ⁻¹)^2 by positivity)
    have he : 2*(σ⁻¹)^2*σ^2-σ⁻¹*(L*σ)=2-L := by field_simp
    exact (sub_le_sub_right h _).trans_eq (by rw [he])))) (by positivity : 0≤(2:ℝ≥0∞)))
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) htail'
  rw [ENNReal.toReal_div,ENNReal.toReal_mul] at hr
  simp only [ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Real.exp_pos _).le,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hr
  exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^N)).mp hr |>.trans_eq (by ring)

end ChaosF.Proofs
