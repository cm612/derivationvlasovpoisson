module

public import RieszChaos.Proofs.GaussianPrecisionMatrix
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false in
theorem lintegral_product_pi {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp']
          · simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
              Fin.zero_succAbove, cast_eq, Fin.cons_zero]
          · exact (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)).aemeasurable
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _), ← lintegral_prod_mul]
          · exact (hf 0).aemeasurable
          · exact (Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

theorem standard_gaussian_product_density (ell : ℕ) :
    Measure.pi (fun _ : Fin ell => gaussianReal 0 1) =
      (volume : Measure (Fin ell → ℝ)).withDensity
        (fun x => ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^ell *
          Real.exp (- (∑ i, (x i)^2)/2))) := by
  have he (x : Fin ell → ℝ) :
      ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^ell * Real.exp (-(∑ i,(x i)^2)/2)) =
        ∏ i, gaussianPDF 0 1 (x i) := by
    simp_rw [gaussianPDF,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    rw [←ENNReal.ofReal_prod_of_nonneg (fun _ _=>by positivity),Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,←Real.exp_sum,←Finset.sum_div,Finset.sum_neg_distrib]
  simp_rw [he]
  have hg : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero _ (by norm_num)
  haveI : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := hg ▸ inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  rw [hg]
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox,←lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun Z : Fin ell → ℝ => ∏ i, gaussianPDF 0 1 (Z i)) =
      fun Z => ∏ i, (s i).indicator (gaussianPDF 0 1) (Z i) := by
    funext Z
    by_cases hZ : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hZ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.1 hZ i)]
    · rw [Set.indicator_of_notMem hZ]
      obtain ⟨i,hi⟩ : ∃ i, Z i ∉ s i := by
        by_contra hcon
        push Not at hcon
        exact hZ (Set.mem_univ_pi.2 hcon)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hvol : (volume : Measure (Fin ell → ℝ)) = Measure.pi (fun _ : Fin ell => (volume : Measure ℝ)) := rfl
  rw [hind,hvol,lintegral_product_pi (fun i => (s i).indicator (gaussianPDF 0 1))
    (fun i => (measurable_gaussianPDF _ _).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i)]
  exact (withDensity_apply _ (hs i)).symm

theorem map_withDensity_pullback {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (e : Ω → Ω') (he : Measurable e) (f : Ω' → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  ext s hs
  rw [Measure.map_apply he hs,withDensity_apply _ (he hs),withDensity_apply _ hs,
      ←lintegral_indicator (he hs),←lintegral_indicator hs,lintegral_map (hf.indicator hs) he]
  congr 1

theorem matrix_map_volume {ell : ℕ} (R : Mat ell) (hR : IsUnit R) :
    (volume : Measure (Space ell)).map (fun x => (clm R x).ofLp) =
      ENNReal.ofReal (|R.det|⁻¹) • (volume : Measure (Fin ell → ℝ)) := by
  have hfun : (fun x : Space ell => (clm R x).ofLp) =
      R.mulVecLin ∘ WithLp.ofLp := by ext x i; rfl
  rw [hfun,←Measure.map_map (by fun_prop) (by fun_prop),(PiLp.volume_preserving_ofLp (Fin ell)).map_eq]
  simpa [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi
    ((Matrix.isUnit_iff_isUnit_det _).mp hR).ne_zero

theorem gaussian_precision_density {ell : ℕ} (B : Mat ell) (hB : B.PosDef) :
    ∃ K : ℝ, 0<K ∧ gaussianWithPrecision B =
      (volume : Measure (Space ell)).withDensity
        (fun x => ENNReal.ofReal (K*Real.exp (-matrixQuad B x/2))) := by
  let R := CFC.sqrt B
  have hR : IsUnit R := (CFC.isUnit_sqrt_iff _ hB.posSemidef.nonneg).2 hB.isUnit
  have hrS : Rᴴ=R := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hr2 : R*R=B := CFC.sqrt_mul_sqrt_self _ hB.posSemidef.nonneg
  have hr0 : R*B⁻¹*Rᴴ=1 := by
    rw [hrS,←hr2,Matrix.mul_inv_rev,←Matrix.mul_assoc R R⁻¹ R⁻¹,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),one_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR)]
  let U := fun x : Space ell => (clm R x).ofLp
  have hU : Measurable U := by dsimp [U]; fun_prop
  have heU : MeasurableEmbedding U := by
    have he₁ : Function.LeftInverse (fun x : Fin ell → ℝ => clm R⁻¹ (WithLp.toLp 2 x)) U := by
      intro x
      change (clm R⁻¹ * clm R) x = _
      rw [←map_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),map_one]
      rfl
    have he₂ : Function.RightInverse (fun x : Fin ell → ℝ => clm R⁻¹ (WithLp.toLp 2 x)) U := by
      intro x
      change ((clm R * clm R⁻¹) (WithLp.toLp 2 x)).ofLp = _
      rw [←map_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),map_one]
      rfl
    let e : Space ell ≃ᵐ (Fin ell → ℝ) :=
      { toFun := U
        invFun := fun x => clm R⁻¹ (WithLp.toLp 2 x)
        left_inv := he₁
        right_inv := he₂
        measurable_toFun := hU
        measurable_invFun := by change Measurable (fun x : Fin ell → ℝ => clm R⁻¹ (WithLp.toLp 2 x)); fun_prop }
    exact e.measurableEmbedding
  have hgauss : (gaussianWithPrecision B).map U=Measure.pi (fun _ : Fin ell => gaussianReal 0 1) := by
    change (multivariateGaussian 0 B⁻¹).map (WithLp.ofLp ∘ clm R) = _
    rw [←Measure.map_map (by fun_prop) (by fun_prop),gaussian_matrix_map _ _ hB.inv.posSemidef,hr0,
      ←Matrix.diagonal_one]
    exact gaussian_diagonal_map (fun _ => 1)
  let k := ((Real.sqrt (2*Real.pi))⁻¹)^ell
  let K := k*|R.det|
  have hk : 0<k := by dsimp [k]; positivity
  have hd : 0 < |R.det| := abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hR).ne_zero
  refine ⟨K,mul_pos hk hd,?_⟩
  apply heU.map_injective
  rw [hgauss,standard_gaussian_product_density]
  have hquad (x : Space ell) : matrixQuad B x = ∑ i, (U x i)^2 := by
    have hB' : B=Rᴴ*R := by rw [hrS,hr2]
    rw [matrixQuad_eq_dotProduct,←Matrix.inner_toEuclideanCLM,hB',map_mul]
    change ⟪x,clm Rᴴ (clm R x)⟫_ℝ = _
    have hstar : clm Rᴴ=(clm R).adjoint := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell)) R
    rw [hstar]
    change ⟪x,(clm R).adjoint (clm R x)⟫_ℝ = _
    rw [(clm R).adjoint_inner_right,real_inner_self_eq_norm_sq,EuclideanSpace.real_norm_sq_eq]
  let F := fun x : Fin ell → ℝ => ENNReal.ofReal (K*Real.exp (-(∑ i,(x i)^2)/2))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have he : (fun x : Space ell => ENNReal.ofReal (K*Real.exp (-matrixQuad B x/2))) = F ∘ U := by
    funext x; simp [F,hquad,Function.comp_def]
  rw [he,map_withDensity_pullback volume U hU F hF,matrix_map_volume R hR]
  rw [withDensity_smul_measure]
  rw [←withDensity_smul _ hF]
  congr 1
  funext x
  change ENNReal.ofReal (k*Real.exp (-(∑ i,(x i)^2)/2)) =
    ENNReal.ofReal (|R.det|⁻¹)*ENNReal.ofReal (K*Real.exp (-(∑ i,(x i)^2)/2))
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [K]
  field_simp <;> rfl


theorem gaussian_translate_density {ell : ℕ} (B : Mat ell) (hB : B.PosDef) (z : Space ell) :
    ∃ K : ℝ, 0<K ∧ (gaussianWithPrecision B).map (fun x => x+z) =
      (volume : Measure (Space ell)).withDensity
        (fun x => ENNReal.ofReal (K*Real.exp (-matrixQuad B (x-z)/2))) := by
  obtain ⟨K,hK,h⟩ := gaussian_precision_density B hB
  refine ⟨K,hK,?_⟩
  rw [h]
  let F := fun x : Space ell => ENNReal.ofReal (K*Real.exp (-matrixQuad B (x-z)/2))
  have hF : Measurable F := by dsimp [F,matrixQuad]; fun_prop
  have he : (fun x : Space ell => ENNReal.ofReal (K*Real.exp (-matrixQuad B x/2))) =
      F ∘ (fun x => x+z) := by funext x; simp [F,Function.comp_def]
  rw [he,map_withDensity_pullback volume _ (by fun_prop) F hF]
  rw [(measurePreserving_add_right (volume : Measure (Space ell)) z).map_eq]

theorem precision_inverse_apply {ell : ℕ} (B : Mat ell) (hB : B.PosDef) (b : Space ell) :
    clm B (clm B⁻¹ b)=b := by
  change (clm B*clm B⁻¹) b = b
  rw [←map_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),map_one]
  rfl

theorem precision_complete_square {ell : ℕ} (B : Mat ell) (hB : B.PosDef)
    (o : Space ell) (a : ℝ) (L : Space ell →L[ℝ] ℝ) :
    let b := (InnerProductSpace.toDual ℝ (Space ell)).symm L
    let w := clm B⁻¹ b
    let z := o+w
    ∃ Cq : ℝ, ∀ y : Space ell,
      a+L (y-o)-matrixQuad B (y-o)/2 = Cq-matrixQuad B (y-z)/2 := by
  intro b w z
  refine ⟨a+matrixQuad B w/2,?_⟩
  intro y
  let u := y-z
  have he : y-o=u+w := by dsimp [u,z]; abel
  have hw : clm B w=b := precision_inverse_apply B hB b
  have hstar : (clm B).adjoint=clm B := by
    have h := (map_star (Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin ell)) B).symm
    rw [star_eq_conjTranspose,hB.isHermitian] at h
    exact h
  have hL (v : Space ell) : L v = ⟪b,v⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
  simp_rw [matrixQuad_eq_dotProduct,←Matrix.inner_toEuclideanCLM]
  rw [he,map_add,map_add,inner_add_left,inner_add_right,inner_add_right,hL u,hL w,hw]
  have hcross : ⟪w,clm B u⟫_ℝ=⟪b,u⟫_ℝ := by rw [←(clm B).adjoint_inner_left,hstar,hw]
  rw [hcross,real_inner_comm u b]
  change _ = a+⟪w,b⟫_ℝ/2-⟪u,clm B u⟫_ℝ/2
  rw [real_inner_comm b w]
  ring

/-- Exact normalization of a positive-definite quadratic likelihood. -/
theorem quadratic_likelihood_gaussian {ell : ℕ} (B : Mat ell) (hB : B.PosDef)
    (o : Space ell) (a : ℝ) (L : Space ell →L[ℝ] ℝ) :
    let b := (InnerProductSpace.toDual ℝ (Space ell)).symm L
    let z := o+clm B⁻¹ b
    ∃ K : ℝ, 0<K ∧ (volume : Measure (Space ell)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (a+L (y-o)-matrixQuad B (y-o)/2))) =
      ENNReal.ofReal K • (gaussianWithPrecision B).map (fun x => x+z) := by
  intro b z
  obtain ⟨Cq,hCq⟩ := precision_complete_square B hB o a L
  obtain ⟨K,hK,h⟩ := gaussian_translate_density B hB z
  refine ⟨Real.exp Cq/K,by positivity,?_⟩
  rw [h,←withDensity_smul _ (by dsimp [matrixQuad]; fun_prop)]
  congr 1
  funext y
  change ENNReal.ofReal (Real.exp (a+L (y-o)-matrixQuad B (y-o)/2)) =
    ENNReal.ofReal (Real.exp Cq/K)*ENNReal.ofReal (K*Real.exp (-matrixQuad B (y-z)/2))
  rw [hCq,Real.exp_sub,←ENNReal.ofReal_mul (by positivity),neg_div]
  congr 1
  rw [Real.exp_neg]
  field_simp <;> rfl

end RieszChaos.Proofs
