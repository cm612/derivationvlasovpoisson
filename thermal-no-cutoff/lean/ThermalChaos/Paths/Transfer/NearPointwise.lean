module
public import ThermalChaos.Paths.Transfer.Fluct
public import ThermalChaos.Stop.Velocity.Integral

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem Yforce_meas_all (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ)
    (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (d : ℝ) :
    Measurable (fun X : Fin N→Position g=>Yforce g ρ d X) := by
  let F := forceKernel g d
  have hF := forceKernel_meas g d
  have hm : Measurable (fun x : Position g=>gradient (potential g ρ) x.val) := by
    have he (x : Position g) : gradient (potential g ρ) x.val = ∫ y,gradient (green g) (x.val-y.val) ∂mu g ρ :=
      (gradPotential_eq g hg Cρ hCρ ρ hρ x.val).gradient
    simp_rw [he]
    letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
    have hK : Measurable (fun z : Position g×Position g=>gradient (green g) (z.1.val-z.2.val)) :=
      (FlowProofs.fe_gradient_meas (green g)).comp ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))
    exact hK.stronglyMeasurable.integral_prod_right'.measurable
  have hrow (i : Fin N) : Measurable (fun X : Fin N→Position g=>
      ‖q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))-gradient (potential g ρ) (X i).val‖) := by
    have hs := pair_sum_meas N F hF i
    have hqs : Measurable (fun X : Fin N→Position g=>q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))) :=
      (measurable_const : Measurable (fun _ : Fin N→Position g=>q N)).smul hs
    exact (hqs.sub (hm.comp (measurable_pi_apply i))).norm
  exact (Finset.measurable_sum _ fun i _=>hrow i).const_mul _

theorem row_abs_diff {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (Q : ℝ) (hQ : 0≤Q) (F H : ι→E) (u : E) :
    |‖Q • (∑ j∈s,F j)-u‖-‖Q • (∑ j∈s,H j)-u‖|≤Q*(∑ j∈s,‖F j-H j‖) := by
  calc
    _≤‖(Q • (∑ j∈s,F j)-u)-(Q • (∑ j∈s,H j)-u)‖ := abs_norm_sub_norm_le _ _
    _=‖Q • (∑ j∈s,(F j-H j))‖ := by
      congr 1;rw [Finset.sum_sub_distrib,smul_sub];abel
    _≤_ := by rw [norm_smul,Real.norm_of_nonneg hQ];exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hQ

theorem nearForce_difference (g : Geometry) (ρ : Position g→ℝ) (N : ℕ) (hN : 2≤N)
    (X : Fin N→Position g) :
    |Yforce g ρ 0 X-Yforce g ρ (q N) X|≤
      (q N)^2*∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>j≠i),nearForce g 0 (q N) (X i) (X j) := by
  have hQ : 0<q N := by unfold q;positivity
  let Q := q N
  let F := forceKernel g 0
  let H := forceKernel g Q
  let U := fun i : Fin N=>gradient (potential g ρ) (X i).val
  let f := fun i : Fin N=>‖Q • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))-U i‖
  let h := fun i : Fin N=>‖Q • (∑ j∈Finset.univ.filter (fun j=>j≠i),H (X i) (X j))-U i‖
  change |Q*∑ i,f i-Q*∑ i,h i|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg hQ.le,←Finset.sum_sub_distrib]
  calc
    _≤Q*(∑ i : Fin N,|f i-h i|) := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hQ.le
    _≤Q*(∑ i : Fin N,Q*(∑ j∈Finset.univ.filter (fun j=>j≠i),nearForce g 0 Q (X i) (X j))) := by
      apply mul_le_mul_of_nonneg_left _ hQ.le
      apply Finset.sum_le_sum
      intro i hi
      have hh := row_abs_diff (Finset.univ.filter (fun j : Fin N=>j≠i)) Q hQ.le (fun j=>F (X i) (X j)) (fun j=>H (X i) (X j)) (U i)
      simpa only [F,H,near_kernel_diff g 0 Q hQ.le] using hh
    _=_ := by rw [←Finset.mul_sum,←mul_assoc,←pow_two]

theorem transfer_S_eq_of_close (g : Geometry) (N : ℕ) (hN : 2≤N)
    (X : Fin N→Position g) (hT : ¬TwoClosePairs g X) (i j : Fin N) (hij : i<j)
    (hr0 : 0<pairDist g X i j) (hr : pairDist g X i j<q N) :
    Sfun g X=q N/pairDist g X i j := by
  let v := q N/pairDist g X i j
  have hv : 1<v := (one_lt_div hr0).mpr hr
  have hv0 : 0≤v := by linarith
  unfold Sfun
  apply le_antisymm
  · apply max_le (by linarith)
    refine Real.iSup_le (fun k=>Real.iSup_le (fun l=>?_) hv0) hv0
    split_ifs with hkl
    · by_cases hc : 1<q N/pairDist g X k l
      · have hdist := StopProofs.one_lt_div_lt_q N _ (StopProofs.pairDist_nonneg g X k l) hc
        have hq : 0<q N := by unfold q;positivity
        have he : i=k∧j=l := by
          by_contra hn
          push_neg at hn
          exact hT ⟨i,j,k,l,hij,hkl,(by tauto),by linarith,by linarith⟩
        obtain ⟨rfl,rfl⟩ := he
        exact le_rfl
      · exact (le_of_not_gt hc).trans hv.le
    · exact hv0
  · apply le_trans _ (le_max_right _ _)
    refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
    refine le_ciSup_of_le (Set.finite_range _).bddAbove j ?_
    rw [if_pos hij]

end ThermalChaos.PathsProofs
