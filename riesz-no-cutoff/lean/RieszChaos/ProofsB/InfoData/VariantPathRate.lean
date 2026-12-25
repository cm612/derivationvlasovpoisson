module
public import RieszChaos.ProofsB.InfoData.VariantFieldBound
public import RieszChaos.ProofsB.InfoData.AffinityWeight

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped Topology

/-- Space derivative is the spatial slice of the actual joint
derivative, including endpoints of the closed strip. -/
theorem w1_variant_space_deriv {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) {N : ℕ} (hN : 2≤N)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z c : Phase) :
    fderiv ℝ (variantDatumProfile x N t) z c=
      fderivWithin ℝ (fun p : ℝ×Phase=>variantDatumProfile x N p.1 p.2)
        (fixedTimeInterval T ×ˢ univ) (t,z) (0,c) := by
  let f := variantDatumProfile x N
  let F := fun p : ℝ×Phase=>f p.1 p.2
  have hF : HasFDerivWithinAt F (fderivWithin ℝ F (fixedTimeInterval T×ˢ univ) (t,z))
      (fixedTimeInterval T×ˢ univ) (t,z) :=
    (((hx.classical N hN).contDiffOn.differentiableOn one_ne_zero) (t,z) ⟨ht,mem_univ z⟩).hasFDerivWithinAt
  let G : Phase→L[ℝ] ℝ×Phase := (0:Phase→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)
  have hg : HasFDerivAt (fun w : Phase=>((t,w):ℝ×Phase)) G z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hmaps : MapsTo (fun w : Phase=>((t,w):ℝ×Phase)) univ (fixedTimeInterval T×ˢ univ) :=
    fun w _=>⟨ht,mem_univ _⟩
  have hc := hF.comp z hg.hasFDerivWithinAt hmaps
  have hfd := hc.fderivWithin uniqueDiffWithinAt_univ
  rw [fderivWithin_univ] at hfd
  change fderiv ℝ (F ∘ Prod.mk t) z c=_
  rw [hfd]
  simp [G,F,f]

/-- The completely uniform single-factor rate estimate. It uses the
first phase derivative bound, rather than a uniform score bound:
one W factor will replace the differentiating coordinate. -/
theorem w1_variantQ_path_rate {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (Z : ℝ→Phase) (t : ℝ) (A : Pos),
      2≤N → t∈Ioo 0 T → HasDerivAt Z (velocity (Z t),A) t →
      ∃ d : ℝ,HasDerivAt (fun s=>fixedQ choice (variantDatumProfile x N) N s (Z s)) d t ∧
        |d|≤C*fixedW (Z t)*(1+‖A‖) := by
  obtain ⟨D,hD,hgrad⟩ := w1_variant_gradient_dom hx hM
  obtain ⟨E₀,hE₀,hfield⟩ := w1_variant_field_uniform hx hχ hα hρ
  let C := D*(1+E₀)+8
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro choice N Z t A hN ht hZ
  let f := variantDatumProfile x N
  let z := Z t
  let E := variantRieszField (α N) (ρ N) χ f t (position z)
  let d := fderiv ℝ (f t) z (0,A-E)
  have ht' : t∈fixedTimeInterval T := ⟨ht.1.le,ht.2.le⟩
  have hF : HasFDerivWithinAt (fun p : ℝ×Phase=>f p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2) (fixedTimeInterval T×ˢ univ) (t,z))
      (fixedTimeInterval T×ˢ univ) (t,z) :=
    (((hx.classical N hN).contDiffOn.differentiableOn one_ne_zero) (t,z) ⟨ht',mem_univ z⟩).hasFDerivWithinAt
  have hS : (fixedTimeInterval T ×ˢ (univ : Set Phase)) ∈ 𝓝 (t,z) := by
    exact prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hf := (hF.hasFDerivAt hS).comp_hasDerivAt t ((hasDerivAt_id t).prodMk hZ)
  have hf' : HasDerivAt (fun s=>f s (Z s)) d t := by
    apply hf.congr_deriv
    have he : ((1:ℝ),(velocity z,A))=((1:ℝ),(velocity z,E))+((0:ℝ),((0:Pos),A-E)) := by
      ext <;> simp [E, sub_eq_add_neg]
    change fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2) (fixedTimeInterval T×ˢ univ) (t,z) (1,(velocity z,A))=_
    rw [he,map_add]
    have hEq := (hx.classical N hN).equation t ht' z
    change fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2) (fixedTimeInterval T×ˢ univ) (t,z) (1,(velocity z,E))=0 at hEq
    rw [hEq,zero_add,←w1_variant_space_deriv hx hN ht' z (0,A-E)]
  have hW := w1_fixedW_hasDerivAt Z t A hZ
  let R := C*fixedW z*(1+‖A‖)
  have hR : 0≤R := mul_nonneg (mul_nonneg hC (fixedW_pos z).le) (by positivity)
  have hfd : |d|≤R := by
    dsimp [d]
    rw [←Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have he : ‖E‖≤E₀ := hfield N t hN ht' (position z)
    have hg : ‖fderiv ℝ (f t) z‖≤D*fixedW z := hgrad N t hN ht' z
    have hn : ‖((0:Pos),A-E)‖≤(1+E₀)*(1+‖A‖) := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by nlinarith [norm_nonneg A])
    calc
      _ ≤ (D*fixedW z)*((1+E₀)*(1+‖A‖)) := mul_le_mul hg hn (norm_nonneg _) (mul_nonneg hD (fixedW_pos z).le)
      _ = D*(1+E₀)*fixedW z*(1+‖A‖) := by ring
      _ ≤ R := by
        unfold R C
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (fixedW_pos z).le) (by positivity)
  have hWd : |fixedW z*w1_fixedW_rate z A|≤R := by
    rw [abs_mul,abs_of_pos (fixedW_pos z)]
    refine (mul_le_mul_of_nonneg_left (w1_fixedW_rate_bound z A) (fixedW_pos z).le).trans ?_
    unfold R C
    have hh : 8≤D*(1+E₀)+8 := le_add_of_nonneg_left (by positivity)
    calc
      _ = 8*fixedW z*(1+‖A‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (fixedW_pos z).le) (by positivity)
  cases choice with
  | pure => exact ⟨d,hf',hfd⟩
  | mixture =>
    let a := 1-(N:ℝ)⁻¹
    let b := (N:ℝ)⁻¹
    have ha : 0≤a := one_sub_inv_nat_nonneg N
    have hb : 0≤b := inv_nonneg.mpr (Nat.cast_nonneg N)
    refine ⟨a*d+b*(fixedW z*w1_fixedW_rate z A), (hf'.const_mul a).add (hW.const_mul b),?_⟩
    change |a*d+b*(fixedW z*w1_fixedW_rate z A)|≤R
    calc
      _ ≤ |a*d|+|b*(fixedW z*w1_fixedW_rate z A)| := abs_add_le _ _
      _ ≤ a*R+b*R := by
        rw [show |a*d|=a*|d| by rw [abs_mul,abs_of_nonneg ha],
          show |b*(fixedW z*w1_fixedW_rate z A)|=b*|fixedW z*w1_fixedW_rate z A| by rw [abs_mul,abs_of_nonneg hb]]
        exact add_le_add (mul_le_mul_of_nonneg_left hfd ha) (mul_le_mul_of_nonneg_left hWd hb)
      _ = _ := by unfold a b; ring

end RieszChaos.ProofsB
