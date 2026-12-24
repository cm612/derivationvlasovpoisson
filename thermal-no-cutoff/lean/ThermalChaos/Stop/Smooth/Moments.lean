module
public import ThermalChaos.Stop.Smooth.Rows

@[expose] public section
namespace ThermalChaos.StopSmoothProofs
open ThermalChaos MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

theorem phaseLaw_prod (g : Geometry) (β Cρ : ℝ) (ρ : Position g → ℝ)
    (hβ : 0 < β) (hρ : probabilityDensity g Cρ ρ) :
    phaseLaw g β ρ = (mu g ρ).prod (volume.withDensity (fun v : Pos=>ENNReal.ofReal (maxwell β v))) := by
  unfold phaseLaw mu phaseMeasure
  rw [prod_withDensity hρ.1.ennreal_ofReal (maxwell_continuous β).measurable.ennreal_ofReal]
  congr 1
  funext z
  unfold thermalDensity
  rw [mul_comm,ENNReal.ofReal_mul (maxwell_nonneg _ hβ.le _),mul_comm]

theorem lg_jensen_of (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (c : ℝ) (hc : 0 ≤ c) (P : Measure (Fin N → Position g)) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (c * ∑ i, ‖dLvec g a ρ X i‖^2)) ∂P ≤
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal (Real.exp (c * N * ‖dLvec g a ρ X i‖^2)) ∂P := by
  have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  have hj (X : Fin N→Position g) :
      Real.exp (c*∑ i, ‖dLvec g a ρ X i‖^2) ≤ (N:ℝ)⁻¹*∑ i,Real.exp (c*N*‖dLvec g a ρ X i‖^2) := by
    have h := convexOn_exp.map_sum_le (t:= (Finset.univ : Finset (Fin N)))
      (w:=fun _ => (N:ℝ)⁻¹) (p:=fun i => c*N*‖dLvec g a ρ X i‖^2)
      (fun i _=>by positivity) (by simp [hN0]) (fun _ _=>mem_univ _)
    convert h using 1
    · congr 1
      simp only [smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      field_simp
    · simp [Finset.mul_sum,smul_eq_mul]
  calc
    _ ≤ ∫⁻ X, (N:ℝ≥0∞)⁻¹*∑ i, ENNReal.ofReal (Real.exp (c*N*‖dLvec g a ρ X i‖^2)) ∂P := by
      apply lintegral_mono
      intro X
      have hh := ENNReal.ofReal_le_ofReal (hj X)
      rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity : 0 < (N:ℝ)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _=>Real.exp_nonneg _)] at hh
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _=>by
        exact (measurable_const.mul ((dLvec_measurable g hg Cρ a hCρ ha ρ hρ i).norm.pow_const 2)).exp.ennreal_ofReal),
        lintegral_finsetSum _ (fun i _=>by
        exact (measurable_const.mul ((dLvec_measurable g hg Cρ a hCρ ha ρ hρ i).norm.pow_const 2)).exp.ennreal_ofReal)]

theorem lg_row (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ) (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ i : Fin N,
        ∫⁻ X, ENNReal.ofReal (Real.exp (c * N * ‖dLvec g a ρ X i‖^2))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C := by
  obtain ⟨c,C,hc,hC,h⟩ := row_marked_exponential g hg Cρ a hCρ ha
  refine ⟨c,C,hc,hC,2,fun ρ hρ N _ hN i=>?_⟩
  have x : Fin N → Position g := fun _=>wrap g 0
  simpa [markedLaw] using h ρ hρ N hN 0 (by omega) x i

theorem lg_marked (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ x : Fin N → Position g,
        ∫⁻ X, ENNReal.ofReal (∑ i, ‖dLvec g a ρ X i‖^2) ∂markedLaw g ρ 2 x ≤ ENNReal.ofReal C := by
  obtain ⟨c,C,hc,hC,h⟩ := row_marked_exponential g hg Cρ a hCρ ha
  refine ⟨C/c,by positivity,2,fun ρ hρ N _ hN x=>?_⟩
  let P := markedLaw g ρ 2 x
  have hj := lg_jensen_of g hg Cρ a hCρ ha ρ hρ N hN c hc.le P
  have he : ∫⁻ X, ENNReal.ofReal (Real.exp (c*∑ i, ‖dLvec g a ρ X i‖^2)) ∂P ≤ ENNReal.ofReal C := by
    apply hj.trans
    calc
      _ ≤ (N:ℝ≥0∞)⁻¹*∑ i : Fin N,ENNReal.ofReal C := by
        gcongr
        exact h ρ hρ N hN 2 le_rfl x _
      _ = _ := by simp [nsmul_eq_mul,←mul_assoc,ENNReal.inv_mul_cancel (by positivity : (N:ℝ≥0∞) ≠ 0) (by simp)]
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal (1/c)*ENNReal.ofReal (Real.exp (c*∑ i, ‖dLvec g a ρ X i‖^2)) ∂P := by
      apply lintegral_mono
      intro X
      change ENNReal.ofReal (∑ i,‖dLvec g a ρ X i‖^2) ≤ ENNReal.ofReal (1/c)*ENNReal.ofReal (Real.exp (c*∑ i,‖dLvec g a ρ X i‖^2))
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := Real.add_one_le_exp (c*∑ i,‖dLvec g a ρ X i‖^2)
      rw [one_div,mul_comm,← div_eq_mul_inv]
      apply (le_div_iff₀ hc).2
      linarith
    _ ≤ _ := by
      have hm : Measurable (fun X : Fin N→Position g => ENNReal.ofReal (Real.exp (c*∑ i,‖dLvec g a ρ X i‖^2))) :=
        (measurable_const.mul (Finset.measurable_sum _ fun i _=>(dLvec_measurable g hg Cρ a hCρ ha ρ hρ i).norm.pow_const 2)).exp.ennreal_ofReal
      rw [lintegral_const_mul _ hm,show C/c=(1/c)*C by ring,ENNReal.ofReal_mul (by positivity)]
      gcongr

theorem ldot_measurable (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Measurable (Ldot g a ρ : Config g N → ℝ) := by
  have hX : Measurable (configPos : Config g N → Fin N→Position g) :=
    measurable_pi_iff.2 (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hV (i : Fin N) : Measurable (fun Z : Config g N => (Z i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  unfold Ldot
  exact Finset.measurable_sum _ fun i _ => ((dLvec_measurable g hg Cρ a hCρ ha ρ hρ i).comp hX).inner (hV i)

theorem lg_velocity (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (c : ℝ) :
    ∫⁻ Z, ENNReal.ofReal (Real.exp (c*Ldot g a ρ Z)) ∂initialLaw g β ρ N =
      ∫⁻ X, ENNReal.ofReal (Real.exp (c^2*(∑ i,‖dLvec g a ρ X i‖^2)/(2*β)))
        ∂(Measure.pi fun _ : Fin N=>mu g ρ) := by
  unfold initialLaw
  simp_rw [phaseLaw_prod g β Cρ ρ hβ hρ]
  let ν := (volume : Measure Pos).withDensity (fun v=>ENNReal.ofReal (maxwell β v))
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Position g) Pos (Fin N)
  have hmp := measurePreserving_arrowProdEquivProdArrow (Position g) Pos (Fin N) (fun _=>mu g ρ) (fun _=>ν)
  have hmeas : Measurable (fun Z : Config g N=>ENNReal.ofReal (Real.exp (c*Ldot g a ρ Z))) :=
    (measurable_const.mul (ldot_measurable g hg Cρ a hCρ ha ρ hρ N)).exp.ennreal_ofReal
  rw [← hmp.symm.lintegral_comp' hmeas.aemeasurable]
  change (∫⁻ p : (Fin N→Position g) × (Fin N→Pos), (fun Z : Config g N => ENNReal.ofReal (Real.exp (c*Ldot g a ρ Z))) (e.symm p)
      ∂(Measure.pi (fun _ : Fin N=>mu g ρ)).prod (Measure.pi (fun _ : Fin N=>ν))) = _
  have hm' : Measurable (fun p : (Fin N→Position g) × (Fin N→Pos) => ENNReal.ofReal (Real.exp (c*Ldot g a ρ (e.symm p)))) :=
    hmeas.comp e.symm.measurable
  rw [lintegral_prod _ hm'.aemeasurable]
  apply lintegral_congr
  intro X
  change (∫⁻ V, ENNReal.ofReal (Real.exp (c * ∑ i,inner ℝ (dLvec g a ρ X i) (V i))) ∂(Measure.pi fun _ : Fin N=>ν)) = _
  exact gauss_mgf_vel β hβ _ c



theorem L_gradient_moments_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (∀ i : Fin N, ∫⁻ X, ENNReal.ofReal (Real.exp (c * N * ‖dLvec g a ρ X i‖^2))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C) ∧
      (∫⁻ X, ENNReal.ofReal (Real.exp (c * ∑ i, ‖dLvec g a ρ X i‖^2))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C) ∧
      (∫⁻ Z, ENNReal.ofReal (Real.exp (c * |Ldot g a ρ Z|)) ∂initialLaw g β ρ N ≤
          ENNReal.ofReal C) ∧
      (∀ x : Fin N → Position g,
        ∫⁻ X, ENNReal.ofReal (∑ i, ‖dLvec g a ρ X i‖^2) ∂markedLaw g ρ 2 x ≤ ENNReal.ofReal C) := by
  obtain ⟨c₀,C₀,hc₀,hC₀,N₁,hrow⟩ := lg_row g hg Cρ a hCρ ha
  obtain ⟨C₁,hC₁,N₂,hmark⟩ := lg_marked g hg Cρ a hCρ ha
  let c := min c₀ (min 1 (β*c₀))
  let C := max (2*C₀) C₁
  have hc : 0 < c := lt_min hc₀ (lt_min one_pos (mul_pos hβ hc₀))
  have hcL : c ≤ c₀ := min_le_left _ _
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcβ : c ≤ β*c₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hc2 : c^2/(2*β) ≤ c₀ := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  have hC : 0 < C := (mul_pos (by norm_num : 0 < (2:ℝ)) hC₀).trans_le (le_max_left _ _)
  have hC₀' : C₀ ≤ C := (by linarith : C₀ ≤ 2*C₀).trans (le_max_left _ _)
  refine ⟨c,C,hc,hC,max N₁ N₂,fun ρ hρ N hN hN' => ?_⟩
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let P := Measure.pi (fun _ : Fin N=>mu g ρ)
  have hR := hrow ρ hρ N ((le_max_left _ _).trans hN) hN'
  have hJ := lg_jensen_of g hg Cρ a hCρ ha ρ hρ N hN' c₀ hc₀.le P
  have hJ₀ : ∫⁻ X, ENNReal.ofReal (Real.exp (c₀*∑ i, ‖dLvec g a ρ X i‖^2)) ∂P ≤ ENNReal.ofReal C₀ := by
    apply hJ.trans
    calc
      _ ≤ (N:ℝ≥0∞)⁻¹*∑ i : Fin N,ENNReal.ofReal C₀ := by
        gcongr
        exact hR _
      _ = _ := by simp [nsmul_eq_mul,←mul_assoc,ENNReal.inv_mul_cancel (by positivity : (N:ℝ≥0∞) ≠ 0) (by simp)]
  refine ⟨?_,?_,?_,fun x=>(hmark ρ hρ N ((le_max_right _ _).trans hN) hN' x).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · intro i
    apply (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcL (by positivity)) (sq_nonneg _))))).trans
    exact (hR i).trans (ENNReal.ofReal_le_ofReal hC₀')
  · apply (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hcL (Finset.sum_nonneg fun i _=>sq_nonneg _))))).trans
    exact hJ₀.trans (ENNReal.ofReal_le_ofReal hC₀')
  · let Q := initialLaw g β ρ N
    have hmeas (t : ℝ) : Measurable (fun Z : Config g N=>ENNReal.ofReal (Real.exp (t*Ldot g a ρ Z))) :=
      (measurable_const.mul (ldot_measurable g hg Cρ a hCρ ha ρ hρ N)).exp.ennreal_ofReal
    have hV (t : ℝ) (htc : t^2=c^2) : ∫⁻ Z, ENNReal.ofReal (Real.exp (t*Ldot g a ρ Z)) ∂Q ≤ ENNReal.ofReal C₀ := by
      rw [lg_velocity g hg β Cρ a hβ hCρ ha ρ hρ N t,htc]
      apply (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))).trans hJ₀
      calc
        _ = (c^2/(2*β))*(∑ i,‖dLvec g a ρ X i‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc2 (Finset.sum_nonneg fun i _=>sq_nonneg _)
    calc
      _ ≤ ∫⁻ Z, ENNReal.ofReal (Real.exp (c*Ldot g a ρ Z)) + ENNReal.ofReal (Real.exp ((-c)*Ldot g a ρ Z)) ∂Q := by
        apply lintegral_mono
        intro Z
        change ENNReal.ofReal (Real.exp (c*|Ldot g a ρ Z|)) ≤ ENNReal.ofReal (Real.exp (c*Ldot g a ρ Z))+ENNReal.ofReal (Real.exp ((-c)*Ldot g a ρ Z))
        by_cases h : 0 ≤ Ldot g a ρ Z
        · rw [abs_of_nonneg h]
          exact le_add_right le_rfl
        · rw [abs_of_nonpos (le_of_not_ge h),mul_neg,←neg_mul]
          exact le_add_left le_rfl
      _ ≤ ENNReal.ofReal C₀+ENNReal.ofReal C₀ := by
        rw [lintegral_add_left (hmeas c)]
        exact add_le_add (hV c rfl) (hV (-c) (by ring))
      _ ≤ ENNReal.ofReal C := by
        rw [←ENNReal.ofReal_add hC₀.le hC₀.le]
        exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith [le_max_left (2*C₀) C₁])

end ThermalChaos.StopSmoothProofs
