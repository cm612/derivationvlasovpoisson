module
public import ThermalChaos.Paths.Force.FarAssembly
public import ThermalChaos.Paths.Force.Bias

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem near_kernel_diff (g : Geometry) (Q b : ℝ) (hqb : Q≤b) (x y : Position g) :
    ‖forceKernel g Q x y-forceKernel g b x y‖=nearForce g Q b x y := by
  unfold forceKernel nearForce
  by_cases hb : b≤distance g x.val y.val
  · rw [if_pos (hqb.trans hb),if_pos hb,sub_self,norm_zero,if_neg (fun h=>not_lt_of_ge hb h.2)]
  · by_cases hq : Q≤distance g x.val y.val
    · rw [if_pos hq,if_neg hb,sub_zero,if_pos ⟨hq,lt_of_not_ge hb⟩]
    · rw [if_neg hq,if_neg hb,sub_self,norm_zero,if_neg (fun h=>hq h.1)]

theorem row_split_norm {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (Q : ℝ) (hQ : 0≤Q)
    (F H : ι→E) (R : ι→ℝ) (m u : E) (hh : ∀ j,‖F j-H j‖=R j) :
    ‖Q • (∑ j∈s,F j)-u‖≤Q*(∑ j∈s,R j)+‖Q • (∑ j∈s,H j)-m‖+‖m-u‖ := by
  have hs : ‖Q • (∑ j∈s,F j) - Q • (∑ j∈s,H j)‖≤Q*∑ j∈s,R j := by
    rw [←smul_sub,←Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg hQ]
    apply mul_le_mul_of_nonneg_left _ hQ
    simpa only [hh] using (norm_sum_le s (fun j=>F j-H j))
  have he : Q • (∑ j∈s,F j)-u =
    (Q • (∑ j∈s,F j)-Q • (∑ j∈s,H j))+(Q • (∑ j∈s,H j)-m)+(m-u) := by abel
  rw [he]
  calc
    _ ≤ ‖(Q • (∑ j∈s,F j)-Q • (∑ j∈s,H j))+(Q • (∑ j∈s,H j)-m)‖+‖m-u‖ := norm_add_le _ _
    _ ≤ (‖Q • (∑ j∈s,F j)-Q • (∑ j∈s,H j)‖+‖Q • (∑ j∈s,H j)-m‖)+‖m-u‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hs le_rfl) le_rfl

set_option maxHeartbeats 700000 in
theorem force_row_split (g : Geometry) (ρ : Position g→ℝ) (N : ℕ) (hN : 2≤N)
    (b : ℝ) (hqb : q N≤b) (X : Fin N→Position g) (i : Fin N) :
    ‖q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),forceKernel g (q N) (X i) (X j)) -
      gradient (potential g ρ) (X i).val‖ ≤
    q N * (∑ j∈Finset.univ.filter (fun j=>j≠i),nearForce g (q N) b (X i) (X j)) +
    ‖q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),forceKernel g b (X i) (X j)) -
      ∫ y,forceKernel g b (X i) y ∂mu g ρ‖ +
    ‖(∫ y,forceKernel g b (X i) y ∂mu g ρ)-gradient (potential g ρ) (X i).val‖ := by
  exact row_split_norm (Finset.univ.filter (fun j : Fin N=>j≠i)) (q N) (by unfold q;positivity)
    (fun j=>forceKernel g (q N) (X i) (X j)) (fun j=>forceKernel g b (X i) (X j))
    (fun j=>nearForce g (q N) b (X i) (X j)) (∫ y,forceKernel g b (X i) y ∂mu g ρ)
    (gradient (potential g ρ) (X i).val) (fun j=>near_kernel_diff g (q N) b hqb (X i) (X j))

theorem pair_sum_meas {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] (N : ℕ) (F : α→α→E)
    (hF : Measurable (Function.uncurry F)) (i : Fin N) :
    Measurable (fun X : Fin N→α=>∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) := by
  apply Finset.measurable_sum
  intro j hj
  have hp : Measurable (fun X : Fin N→α=>(X i,X j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hF.comp hp

theorem mean_force_row_meas {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SFinite ν] (N : ℕ) (Q : ℝ) (F : α→α→Pos)
    (hF : Measurable (Function.uncurry F)) (i : Fin N) :
    Measurable (fun X : Fin N→α=>‖Q • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) -
      ∫ y,F (X i) y ∂ν‖) := by
  have hm : Measurable (fun x=>∫ y,F x y ∂ν) := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hs := pair_sum_meas N F hF i
  have hqs : Measurable (fun X : Fin N→α=>Q • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))) :=
    (measurable_const : Measurable (fun _ : Fin N→α=>Q)).smul hs
  exact (hqs.sub (hm.comp (measurable_pi_apply i))).norm

set_option maxHeartbeats 700000 in
theorem force_error_mean_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∫⁻ X, ENNReal.ofReal (Yforce g ρ (q N) X) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
        ENNReal.ofReal (C * (N:ℝ)^(-(1/3 : ℝ))) := by
  obtain ⟨A,hA,ha⟩ := fe_near g hg Cρ hCρ
  obtain ⟨B,hB,hbnd⟩ := fe_far g hg Cρ hCρ
  obtain ⟨D,hD,hd⟩ := far_bias g hg Cρ hCρ
  refine ⟨A+B+D,by positivity,?_⟩
  intro ρ hρ N hN
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let ν := Measure.pi (fun _ : Fin N=>mu g ρ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>mu g ρ)))
  let b := (N:ℝ)^(-(1/3:ℝ))
  obtain ⟨hb,hb1,hbq⟩ := force_scale N hN
  have hq : 0<q N := by unfold q;positivity
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  have hqb : q N≤b := by rw [←hbq];nlinarith [mul_nonneg hb.le (mul_nonneg hb.le (sub_nonneg.mpr hb1))]
  let R := fun (X : Fin N→Position g) i=>q N*∑ j∈Finset.univ.filter (fun j=>j≠i),nearForce g (q N) b (X i) (X j)
  let S := fun (X : Fin N→Position g) i=>‖q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),forceKernel g b (X i) (X j)) - ∫ y,forceKernel g b (X i) y ∂mu g ρ‖
  let Rtot := fun X=>q N*∑ i,R X i
  let Stot := fun X=>q N*∑ i,S X i
  have hR (X) : 0≤Rtot X := mul_nonneg hq.le (Finset.sum_nonneg fun i _=>mul_nonneg hq.le (Finset.sum_nonneg fun j _=>nearForce_nonneg _ _ _ _ _))
  have hS (X) : 0≤Stot X := mul_nonneg hq.le (Finset.sum_nonneg fun _ _=>norm_nonneg _)
  have hpt (X : Fin N→Position g) : Yforce g ρ (q N) X≤Rtot X+Stot X+D*b := by
    unfold Yforce Rtot Stot
    calc
      _≤q N*∑ i : Fin N,(R X i+S X i+D*b) := by
        apply mul_le_mul_of_nonneg_left _ hq.le
        exact Finset.sum_le_sum fun i _=>(force_row_split g ρ N hN b hqb X i).trans (add_le_add le_rfl (hd ρ hρ b hb hb1 (X i)))
      _=_ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];rw [mul_add,mul_add,←mul_assoc,hNq,one_mul]
  have hRrow (i : Fin N) : Measurable (fun X=>R X i) :=
    (pair_sum_meas N (nearForce g (q N) b) (nearForce_meas g (q N) b) i).const_mul _
  have hRm : Measurable Rtot := (Finset.measurable_sum _ fun i _=>hRrow i).const_mul _
  have hSmrow (i : Fin N) : Measurable (fun X=>S X i) :=
    mean_force_row_meas (mu g ρ) N (q N) (forceKernel g b) (forceKernel_meas g b) i
  have hSm : Measurable Stot := (Finset.measurable_sum _ fun i _=>hSmrow i).const_mul _
  calc
    _≤∫⁻ X,ENNReal.ofReal (Rtot X+Stot X+D*b) ∂ν := lintegral_mono fun X=>ENNReal.ofReal_le_ofReal (hpt X)
    _= (∫⁻ X,ENNReal.ofReal (Rtot X) ∂ν)+(∫⁻ X,ENNReal.ofReal (Stot X) ∂ν)+ENNReal.ofReal (D*b) := by
      have he (X) : ENNReal.ofReal (Rtot X+Stot X+D*b)=ENNReal.ofReal (Rtot X)+ENNReal.ofReal (Stot X)+ENNReal.ofReal (D*b) := by
        rw [ENNReal.ofReal_add (add_nonneg (hR X) (hS X)) (by positivity),ENNReal.ofReal_add (hR X) (hS X)]
      simp_rw [he]
      have hRS : Measurable (fun X=>ENNReal.ofReal (Rtot X)+ENNReal.ofReal (Stot X)) := hRm.ennreal_ofReal.add hSm.ennreal_ofReal
      rw [lintegral_add_left hRS _,lintegral_add_left hRm.ennreal_ofReal _,lintegral_const]
      simp
    _≤ENNReal.ofReal (A*b)+ENNReal.ofReal (B*b)+ENNReal.ofReal (D*b) := add_le_add (add_le_add (ha ρ hρ N hN) (hbnd ρ hρ N hN)) le_rfl
    _=_ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1;ring

end ThermalChaos.PathsProofs
