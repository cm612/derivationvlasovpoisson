module
public import ThermalChaos.Paths.Force.VarianceProduct

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem iid_chebyshev {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α→ℝ) (hf : AEStronglyMeasurable f μ) (hB : ∀ x,|f x|≤1) (N : ℕ) (hN : 1≤N)
    (ε : ℝ) (hε : 0<ε) :
    (Measure.pi fun _ : Fin N=>μ) {X|ε/2 < |q N*∑ i,f (X i)-(∫ x,f x ∂μ)|}≤
      ENNReal.ofReal (4/(ε^2*N)) := by
  let ν := Measure.pi (fun _ : Fin N=>μ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>μ)))
  let S := fun X : Fin N→α=>∑ i,f (X i)
  let Y := fun X : Fin N→α=>q N*S X
  have hf2 : MemLp f 2 μ := MemLp.of_bound hf 1 (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using hB x)
  have hp (i : Fin N) : MeasurePreserving (fun X : Fin N→α=>X i) ν μ := measurePreserving_eval _ i
  have hSm : AEStronglyMeasurable S ν := by
    have hh := Finset.aestronglyMeasurable_sum Finset.univ (f:=fun i : Fin N=>fun X : Fin N→α=>f (X i))
      (fun i _=>hf.comp_measurePreserving (hp i))
    have he : (∑ i : Fin N,fun X : Fin N→α=>f (X i))=S := by funext X;simp [S,Finset.sum_apply]
    rwa [he] at hh
  have hSb (X : Fin N→α) : ‖S X‖≤N := by
    unfold S
    calc
      _≤∑ i,‖f (X i)‖ := norm_sum_le _ _
      _≤∑ _i : Fin N,(1:ℝ) := Finset.sum_le_sum fun i _=>by simpa only [Real.norm_eq_abs] using hB (X i)
      _=_ := by simp
  have hS2 : MemLp S 2 ν := MemLp.of_bound hSm _ (ae_of_all _ hSb)
  have hY2 : MemLp Y 2 ν := hS2.const_mul _
  have hn : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  have hSmean : ∫ X,S X ∂ν=(N:ℝ)*(∫ x,f x ∂μ) := by
    unfold S
    have hi (i : Fin N) : Integrable (fun X : Fin N→α=>f (X i)) ν := (hp i).integrable_comp_of_integrable (hf2.integrable (by norm_num))
    rw [integral_finsetSum _ (fun i _=>hi i)]
    have he (i : Fin N) : (∫ X,f (X i) ∂ν)=∫ x,f x ∂μ := by
      have hh := integral_map (μ:=ν) (φ:=fun X : Fin N→α=>X i) (f:=f) (hp i).measurable.aemeasurable
        (by rw [(hp i).map_eq];exact hf)
      rw [(hp i).map_eq] at hh
      exact hh.symm
    simp_rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmean : ∫ X,Y X ∂ν=∫ x,f x ∂μ := by unfold Y;rw [integral_const_mul,hSmean,←mul_assoc,hNq,one_mul]
  have hvarS : variance S ν=(N:ℝ)*variance f μ := by
    have hh := variance_sum_pi (μ:=fun _ : Fin N=>μ) (X:=fun _=>f) (fun _=>hf2)
    have he : (∑ i : Fin N,fun X : Fin N→α=>f (X i))=S := by funext X;simp [S,Finset.sum_apply]
    rw [he] at hh
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  have hvarf : variance f μ≤1 := by
    have hi : Integrable (fun x=>f x^2) μ := by
      simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hf).mp hf2
    calc
      _≤∫ x,f x^2 ∂μ := variance_le_expectation_sq hf
      _≤∫ _x : α,(1:ℝ) ∂μ := integral_mono hi (integrable_const _) fun x=>by nlinarith [hB x,sq_abs (f x),abs_nonneg (f x)]
      _=_ := by simp
  have hvarY : variance Y ν≤q N := by
    unfold Y
    rw [variance_const_mul,hvarS]
    calc
      _≤(q N)^2*((N:ℝ)*1) := by gcongr
      _=_ := by rw [mul_one,pow_two,mul_assoc,hNq,mul_one]
  have hh := meas_ge_le_variance_div_sq hY2 (c:=ε/2) (by positivity)
  rw [hmean] at hh
  have hsub : {X : Fin N→α|ε/2 < |Y X-(∫ x,f x ∂μ)|}⊆{X |ε/2≤|Y X-(∫ x,f x ∂μ)|} := by
    intro X hx
    change ε/2≤ |Y X-(∫ x,f x ∂μ)|
    exact le_of_lt (show ε/2 < |Y X-(∫ x,f x ∂μ)| from hx)
  calc
    _≤ν {X|ε/2≤|Y X-(∫ x,f x ∂μ)|} := measure_mono hsub
    _≤_ := hh.trans (ENNReal.ofReal_le_ofReal (by
      refine (div_le_div_of_nonneg_right hvarY (sq_nonneg _)).trans_eq ?_
      unfold q
      field_simp
      ring))

theorem ep_chebyshev (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g → ℝ) (Φ : (ℝ → LiftPhase) → ℝ)
    (hΦ : ∀ γ, |Φ γ| ≤ 1) (hm : AEStronglyMeasurable (fun z : Phase g => Φ (refPath g s ρ z)) (phaseLaw g β ρ))
    (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) [IsProbabilityMeasure (phaseLaw g β ρ)] :
    initialLaw g β ρ N {Z | ε / 2 < |(q N * ∑ i, Φ (refPath g s ρ (Z i))) -
        ∫ z, Φ (refPath g s ρ z) ∂phaseLaw g β ρ|} ≤ ENNReal.ofReal (4 / (ε^2 * N)) :=
  iid_chebyshev (phaseLaw g β ρ) _ hm (fun z=>hΦ _) N hN ε hε

end ThermalChaos.PathsProofs
