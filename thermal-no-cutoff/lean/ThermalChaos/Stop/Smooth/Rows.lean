module
public import ThermalChaos.Stop.Smooth.Derivative
public import ThermalChaos.Stop.Smooth.RowMGF

@[expose] public section
namespace ThermalChaos.StopSmoothProofs
open ThermalChaos MeasureTheory Set Filter ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

theorem row_centered (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (x : Position g) :
    ∫ y, (gradient (smoothGreen g a) (x.val-y.val) -
      gradient (smoothRowPotential g a ρ) x.val) ∂mu g ρ = 0 := by
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨B,hB,hbound⟩ := smooth_global_bounds g hg a ha
  have hc := smooth_grad_cont (GreenProofs.ge_smooth g hg a ha)
  have hi : Integrable (fun y : Position g => gradient (smoothGreen g a) (x.val-y.val)) (mu g ρ) :=
    (integrable_const B).mono' (hc.comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
      (Eventually.of_forall fun y => (hbound _).2)
  rw [integral_sub hi (integrable_const _),integral_const,
    (smoothRowPotential_gradient g hg Cρ a hCρ ha ρ hρ x.val).gradient]
  simp

theorem row_grad_bound (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ x y : Position g, ‖gradient (smoothGreen g a) (x.val-y.val) -
        gradient (smoothRowPotential g a ρ) x.val‖ ≤ B := by
  obtain ⟨B,hB,hbound⟩ := smooth_global_bounds g hg a ha
  refine ⟨2*B,by positivity,fun ρ hρ x y => ?_⟩
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hc := smooth_grad_cont (GreenProofs.ge_smooth g hg a ha)
  have hi : Integrable (fun y : Position g => gradient (smoothGreen g a) (x.val-y.val)) (mu g ρ) :=
    (integrable_const B).mono' (hc.comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
      (Eventually.of_forall fun y => (hbound _).2)
  have hgrad : ‖gradient (smoothRowPotential g a ρ) x.val‖ ≤ B := by
    rw [(smoothRowPotential_gradient g hg Cρ a hCρ ha ρ hρ x.val).gradient]
    exact (norm_integral_le_of_norm_le (integrable_const B) (Eventually.of_forall fun y => (hbound _).2)).trans_eq (by simp)
  exact (norm_sub_le _ _).trans (by linarith [(hbound (x.val-y.val)).2])

theorem dLvec_measurable (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (i : Fin N) :
    Measurable (fun X : Fin N → Position g => dLvec g a ρ X i) := by
  have hG := smooth_grad_cont (GreenProofs.ge_smooth g hg a ha)
  have hR := row_gradient_continuous g hg Cρ a hCρ ha ρ hρ
  have hx (j : Fin N) : Measurable (fun X : Fin N→Position g => (X j).val) :=
    measurable_subtypeVal.comp (measurable_pi_apply j)
  unfold dLvec
  exact (Finset.measurable_sum _ fun j _ => (hG.measurable.comp ((hx i).sub (hx j))).sub
    (hR.measurable.comp (hx i))).const_smul (q N)

theorem row_sum_remove {α : Type*} [AddCancelCommMonoid α] {n : ℕ} (i : Fin (n+1)) (f : Fin (n+1) → α) :
    (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), f j) = ∑ j : Fin n, f (i.succAbove j) := by
  have h := Fin.sum_univ_succAbove f i
  have h' := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  rw [show Finset.univ.filter (fun j=>j≠i) = Finset.univ.erase i by ext j; simp]
  exact add_left_cancel (by rw [add_comm (f i),h',h])

/-- Uniform squared exponential row estimate even if at most two positions
are prescribed; read the conditional product as a product with one coordinate removed.
The marked contribution is kept as a bounded bias, not falsely centred. -/
theorem row_marked_exponential (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, k ≤ 2 → ∀ x : Fin N → Position g, ∀ i : Fin N,
        ∫⁻ X, ENNReal.ofReal (Real.exp (c*N*‖dLvec g a ρ X i‖^2)) ∂markedLaw g ρ k x ≤ ENNReal.ofReal C := by
  obtain ⟨B,hB,hbound⟩ := row_grad_bound g hg Cρ a hCρ ha
  let c := 1/(8*B^2)
  refine ⟨c,Real.exp (1:ℝ)*(2:ℝ)^(3/2:ℝ),by dsimp [c];positivity,by positivity,?_⟩
  intro ρ hρ N hN k hk x i
  cases N with
  | zero => omega
  | succ n =>
    let N : ℕ := n+1
    letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
    let μ := fun j : Fin N => if (j:ℕ)<k then Measure.dirac (x j) else mu g ρ
    haveI : ∀ j, IsProbabilityMeasure (μ j) := by intro j;dsimp [μ];split_ifs <;> infer_instance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => Position g) i
    let Q := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    have hmp := measurePreserving_piFinSuccAbove μ i
    let G := fun z y : Position g => gradient (smoothGreen g a) (z.val-y.val) -
      gradient (smoothRowPotential g a ρ) z.val
    let F := fun z : Position g => fun j : Fin n => fun y : Position g =>
      if (i.succAbove j : ℕ) < k then (0:Pos) else G z y
    let A := fun z : Position g => fun X : Fin n→Position g =>
      ∑ j : Fin n,F z j (X j)
    let D := fun z : Position g => fun X : Fin n→Position g =>
      ∑ j : Fin n, if (i.succAbove j : ℕ) < k then G z (X j) else 0
    have hGm (z : Position g) : Measurable (G z) :=
      ((smooth_grad_cont (GreenProofs.ge_smooth g hg a ha)).measurable.comp
        (measurable_const.sub measurable_subtypeVal)).sub measurable_const
    have hFm (z : Position g) (j : Fin n) : Measurable (F z j) := by unfold F;split_ifs;exact measurable_const;exact hGm z
    have hFb (z : Position g) (j : Fin n) (y : Position g) : ‖F z j y‖ ≤ B := by
      unfold F
      split_ifs
      · simpa using hB.le
      · exact hbound ρ hρ z y
    have hFc (z : Position g) (j : Fin n) : ∫ y,F z j y ∂μ (i.succAbove j) = 0 := by
      unfold F μ
      split_ifs
      · exact integral_zero _ _
      · exact row_centered g hg Cρ a hCρ ha ρ hρ z
    have hD (z : Position g) (X : Fin n→Position g) : ‖D z X‖ ≤ 2*B := by
      unfold D
      simp only [← Finset.sum_filter]
      calc
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i.succAbove j : ℕ)<k), ‖G z (X j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i.succAbove j : ℕ)<k), B :=
          Finset.sum_le_sum fun _ _=>hbound ρ hρ z _
        _ ≤ 2*B := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hB.le
          exact_mod_cast (Finset.card_le_card_of_injOn (t:=Finset.range k) (fun j => (i.succAbove j : ℕ)) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun j _ l _ h => Fin.succAbove_right_injective (Fin.ext h))).trans (by simpa using hk)
    have hsum (z : Position g) (X : Fin n→Position g) : (∑ j : Fin n,G z (X j))=A z X+D z X := by
      unfold A D F
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _=>by split_ifs <;> simp
    have hpos : 0 < (N:ℝ) := by positivity
    have hsq : Real.sqrt (N:ℝ)^2 = N := Real.sq_sqrt hpos.le
    have hbnd (z : Position g) (X : Fin n→Position g) :
        c*N*‖q N • ∑ j : Fin n,G z (X j)‖^2 ≤
        (1/(4*B^2))*‖(Real.sqrt N)⁻¹ • A z X‖^2 + 1 := by
      rw [hsum]
      have hh : ‖A z X+D z X‖^2 ≤ 2*‖A z X‖^2+2*‖D z X‖^2 := by
        have h := norm_add_le (A z X) (D z X)
        nlinarith [sq_nonneg (‖A z X‖-‖D z X‖),mul_nonneg (norm_nonneg (A z X+D z X)) (sub_nonneg.mpr h)]
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ n+1 by omega)
      have hsqD : ‖D z X‖^2 ≤ (2*B)^2 := pow_le_pow_left₀ (norm_nonneg _) (hD z X) _
      simp only [q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,hsq]
      dsimp [c]
      field_simp
      nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hN1)]
    have h_cond (z : Position g) :
        ∫⁻ X, ENNReal.ofReal (Real.exp (c*N*‖q N • ∑ j : Fin n,G z (X j)‖^2)) ∂Q ≤
          ENNReal.ofReal (Real.exp (1:ℝ)*(2:ℝ)^(3/2:ℝ)) := by
      have hh := row_vector_square_mgf (fun j => μ (i.succAbove j)) (F z) (hFm z) B hB (hFb z) (hFc z) N
        (by dsimp [N];omega) (by dsimp [N];omega)
      calc
        _ ≤ ∫⁻ X, ENNReal.ofReal (Real.exp 1)*ENNReal.ofReal (Real.exp ((1/(4*B^2))*‖(Real.sqrt N)⁻¹ • A z X‖^2)) ∂Q :=
          lintegral_mono fun X=>by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,add_comm (1:ℝ)]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hbnd z X))
        _ ≤ _ := by
          rw [lintegral_const_mul _ (by unfold A;fun_prop),ENNReal.ofReal_mul (Real.exp_nonneg _)]
          gcongr
    have hrow (p : Position g × (Fin n→Position g)) :
        dLvec g a ρ (e.symm p) i = q N • ∑ j : Fin n,G p.1 (p.2 j) := by
      unfold dLvec
      rw [row_sum_remove]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [G,e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hm : Measurable (fun X : Fin N→Position g=>ENNReal.ofReal (Real.exp (c*N*‖dLvec g a ρ X i‖^2))) := by
      have hh : Measurable (fun _ : Fin N→Position g => c*N) := measurable_const
      exact (hh.mul ((dLvec_measurable g hg Cρ a hCρ ha ρ hρ i).norm.pow_const 2)).exp.ennreal_ofReal
    unfold markedLaw
    rw [← hmp.symm.lintegral_comp' hm.aemeasurable]
    change (∫⁻ p : Position g × (Fin n→Position g),
      ENNReal.ofReal (Real.exp (c*N*‖dLvec g a ρ (e.symm p) i‖^2)) ∂(μ i).prod Q) ≤ _
    simp_rw [hrow]
    have hm' : Measurable (fun p : Position g × (Fin n→Position g) =>
      ENNReal.ofReal (Real.exp (c*N*‖q N • ∑ j : Fin n,G p.1 (p.2 j)‖^2))) := by
      have he : (fun p : Position g × (Fin n→Position g) =>
          ENNReal.ofReal (Real.exp (c*N*‖q N • ∑ j : Fin n,G p.1 (p.2 j)‖^2))) =
          (fun X : Fin N→Position g=>ENNReal.ofReal (Real.exp (c*N*‖dLvec g a ρ X i‖^2))) ∘ e.symm := by
        funext p
        rw [Function.comp_apply,hrow p]
      rw [he]
      exact hm.comp e.symm.measurable
    rw [lintegral_prod _ hm'.aemeasurable]
    exact (lintegral_mono h_cond).trans_eq (by simp)

end ThermalChaos.StopSmoothProofs
