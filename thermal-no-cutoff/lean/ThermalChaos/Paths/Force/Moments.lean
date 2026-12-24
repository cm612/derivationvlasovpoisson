module
public import ThermalChaos.Paths.Force.Row

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

theorem Aterm_meas (g : Geometry) (d : ℝ) : Measurable (Function.uncurry (Aterm g d)) :=
  Measurable.ite (measurableSet_le measurable_const (force_distance_meas g)) ((force_distance_meas g).pow_const _) measurable_const

theorem Aterm_bound (g : Geometry) (d : ℝ) (hd : 0<d) (x y : Position g) :
    |Aterm g d x y|≤d^(-2:ℝ) := by
  rw [abs_of_nonneg (Aterm_nonneg g d x y)]
  unfold Aterm
  split
  · exact Real.rpow_le_rpow_of_nonpos hd (by assumption) (by norm_num)
  · positivity

theorem Aterm_row_meas (g : Geometry) (d : ℝ) (x : Position g) : Measurable (Aterm g d x) := by
  unfold Aterm
  exact Measurable.ite (measurableSet_le measurable_const (rowDistance_meas g x))
    ((rowDistance_meas g x).pow_const _) measurable_const

theorem Aterm_moments (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ B : ℝ,0<B ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ d>0,∀ x : Position g,
      Integrable (Aterm g d x) (mu g ρ) ∧ Integrable (fun y=>(Aterm g d x y)^2) (mu g ρ) ∧
      (∫ y,Aterm g d x y ∂mu g ρ)≤B ∧
      (∫ y,(Aterm g d x y)^2 ∂mu g ρ)≤B/d := by
  obtain ⟨B,hB,hrow⟩ := EquilibriumProofs.eb_row_pt g hg 2 (by norm_num) (by norm_num) Cρ hCρ
  obtain ⟨D,hD,htail⟩ := radial_tail_four g hg Cρ hCρ
  refine ⟨max B D,hB.trans_le (le_max_left _ _),?_⟩
  intro ρ hρ d hd x
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let f := Aterm g d x
  have hf : Measurable f := Aterm_row_meas g d x
  have hmem : MemLp f 2 (mu g ρ) := MemLp.of_bound hf.aestronglyMeasurable _ (ae_of_all _ fun y=>by
    rw [Real.norm_eq_abs];exact Aterm_bound g d hd x y)
  have hI := hmem.integrable (by norm_num)
  have hI2 : Integrable (fun y=>f y^2) (mu g ρ) := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hmem
  refine ⟨hI,hI2,?_,?_⟩
  · have hh := hrow ρ hρ x.val
    have hr : ∀ y : Position g, distance g (x.val-y.val) 0=distance g x.val y.val := fun y=>by cases g <;> simp [distance]
    simp_rw [hr] at hh
    refine (integral_mono hI hh.1 (fun y=>?_)).trans (hh.2.trans (le_max_left _ _))
    unfold f Aterm
    split
    · exact le_rfl
    · have hd0 : 0≤distance g x.val y.val := by cases g <;> unfold distance <;> positivity
      positivity
  · have hh := htail ρ hρ d hd x
    have he (y : Position g) : ENNReal.ofReal (f y^2)=
      if d≤distance g x.val y.val then (ENNReal.ofReal ((distance g x.val y.val)^4))⁻¹ else 0 := by
      unfold f Aterm
      split
      · rename_i h
        have hr : 0<distance g x.val y.val := hd.trans_le h
        rw [Real.rpow_neg hr.le,Real.rpow_two,inv_pow,←pow_mul]
        norm_num
        exact ENNReal.ofReal_inv_of_pos (by positivity)
      · simp
    have hl := ofReal_integral_eq_lintegral_ofReal hI2 (ae_of_all _ fun y=>sq_nonneg (f y))
    simp_rw [he] at hl
    have hB2 : 0≤D/d := by positivity
    have hle : (∫ y,f y^2 ∂mu g ρ)≤D/d := (ENNReal.ofReal_le_ofReal_iff hB2).mp (hl.trans_le hh)
    exact hle.trans (div_le_div_of_nonneg_right (le_max_right _ _) hd.le)

theorem force_A_moment (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
      ∫⁻ X, ENNReal.ofReal ((Aforce g X i)^2) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C := by
  obtain ⟨B,hB,hb⟩ := Aterm_moments g hg Cρ hCρ
  refine ⟨B+B^2,by positivity,?_⟩
  intro ρ hρ N hN i
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  cases N with
  | zero => omega
  | succ n =>
    have hq : 0<q (n+1) := by unfold q;positivity
    have hNq : q (n+1)*((n+1:ℕ):ℝ)=1 := by unfold q;field_simp
    let F := fun x y : Position g=>Aterm g (q (n+1)) x y
    let φ := fun (_ : Position g) (v : ℝ)=>ENNReal.ofReal ((q (n+1)*v)^2)
    have hφ : Measurable (Function.uncurry φ) := by unfold φ Function.uncurry;fun_prop
    change (∫⁻ X,φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) ∂Measure.pi (fun _ : Fin (n+1)=>mu g ρ))≤_
    rw [row_condition (mu g ρ) n i F (Aterm_meas g _) φ hφ]
    have hrow (x : Position g) :
        ∫⁻ Y,φ x (∑ j : Fin n,F x (Y j)) ∂Measure.pi (fun _ : Fin n=>mu g ρ)≤ENNReal.ofReal (B+B^2) := by
      obtain ⟨hI,hI2,h1,h2⟩ := hb ρ hρ (q (n+1)) hq x
      have hf : Measurable (F x) := Aterm_row_meas g _ x
      have hfb : ∀ y,|F x y|≤(q (n+1))^(-2:ℝ) := Aterm_bound g _ hq x
      have hh := iid_scalar_second (mu g ρ) n (F x) hf _ hfb
      let ν := Measure.pi (fun _ : Fin n=>mu g ρ)
      letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>mu g ρ)))
      let f := fun Y : Fin n→Position g=>∑ j,F x (Y j)
      have hfm : Measurable f := Finset.measurable_sum _ fun j _=>hf.comp (measurable_pi_apply j)
      have hfb' (Y : Fin n→Position g) : ‖f Y‖≤(n:ℝ)*(q (n+1))^(-2:ℝ) := by
        unfold f
        calc
          _≤∑ j,‖F x (Y j)‖ := norm_sum_le _ _
          _≤∑ _j : Fin n,(q (n+1))^(-2:ℝ) := Finset.sum_le_sum fun j _=>by simpa only [Real.norm_eq_abs] using hfb (Y j)
          _=_ := by simp
      have hmem : MemLp f 2 ν := MemLp.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hfb')
      have hInt : Integrable (fun Y=>f Y^2) ν := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mp hmem
      have he (Y : Fin n→Position g) : φ x (f Y)=ENNReal.ofReal ((q (n+1))^2*(f Y)^2) := by unfold φ;ring_nf
      change (∫⁻ Y,φ x (f Y) ∂ν)≤_
      simp_rw [he]
      rw [←ofReal_integral_eq_lintegral_ofReal (hInt.const_mul _) (ae_of_all _ fun Y=>by positivity),integral_const_mul]
      apply ENNReal.ofReal_le_ofReal
      have hF0 : 0≤∫ y,F x y ∂mu g ρ := integral_nonneg (fun y=>Aterm_nonneg _ _ _ _)
      have hqN : q (n+1)*(n:ℝ)≤1 := by
        rw [←hNq]
        gcongr;exact_mod_cast Nat.le_succ n
      have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg (q (n+1)))
      have hqN0 : 0≤q (n+1)*(n:ℝ) := by positivity
      have hmean : (∫ y,F x y ∂mu g ρ)^2≤B^2 := pow_le_pow_left₀ hF0 h1 _
      have hvar : (q (n+1))*(∫ y,(F x y)^2 ∂mu g ρ)≤B := by
        have hh := mul_le_mul_of_nonneg_left h2 hq.le
        convert hh using 1 <;> field_simp
      have hsqr : (q (n+1)*(n:ℝ))^2≤1 := by simpa using pow_le_pow_left₀ hqN0 hqN 2
      have hF2nn : 0≤∫ y,(F x y)^2 ∂mu g ρ := integral_nonneg (fun y=>sq_nonneg _)
      have hvar' := mul_le_mul_of_nonneg_right hqN (mul_nonneg hq.le hF2nn)
      have hmean' := mul_le_mul_of_nonneg_right hsqr (sq_nonneg (∫ y,F x y ∂mu g ρ))
      change (∫ Y,f Y^2 ∂ν)≤_ at hh
      nlinarith [hh',hvar',hmean']
    exact (lintegral_mono hrow).trans_eq (by simp)

end ThermalChaos.PathsProofs
