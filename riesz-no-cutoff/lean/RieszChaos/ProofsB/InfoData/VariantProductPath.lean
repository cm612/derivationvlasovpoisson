module
public import RieszChaos.ProofsB.InfoData.VariantPathRate
public import RieszChaos.ProofsB.InfoData.VariantMixedMoment
public import RieszChaos.ProofsB.InfoData.AffinityProductRate

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset MeasureTheory
open scoped ENNReal

/-- The weighted rate budget of the full reference product. -/
noncomputable def w1_variant_productBudget {N : ℕ} (α ρ : ℝ) (χ : ℝ→ℝ)
    (q : Phase→ℝ) (Z : Config N) : ℝ :=
  ∑ i : Fin N,w1_replaceDensity q i Z*w1_variant_rowBudget α ρ χ i Z

/-- On any actual Newtonian variant path, including regular trajectories
through collisions, the derivative is bounded by the sum of the
one-factor replacement budgets. -/
theorem w1_variant_product_path {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (Z : ℝ→Config N) (t : ℝ),
      2≤N → t∈Ioo 0 T → HasDerivAt Z (variantRieszParticleField (α N) (ρ N) χ (Z t)) t →
      ∃ d : ℝ,HasDerivAt (fun s=>productDensity (fixedQ choice (variantDatumProfile x N) N s)
        (Z s)) d t ∧
        |d|≤C*w1_variant_productBudget (α N) (ρ N) χ (fixedQ choice (variantDatumProfile x N) N t) (Z t) := by
  classical
  obtain ⟨C,hC,hpath⟩ := w1_variantQ_path_rate hx hM hχ hα hρ
  refine ⟨C,hC,?_⟩
  intro choice N Z t hN ht hZ
  let f := variantDatumProfile x N
  let q := fun i : Fin N=>fun s=>fixedQ choice f N s (Z s i)
  let A := fun i=>variantRieszAcceleration (α N) (ρ N) χ (Z t) i
  have ht' : t∈fixedTimeInterval T := ⟨ht.1.le,ht.2.le⟩
  have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp (i : Fin N) : 0<q i t := by
    unfold q
    cases choice
    · exact hx.positive N hN t ht' (Z t i)
    · rw [fixedQ_mixture]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (one_sub_inv_nat_nonneg N) (hx.positive N hN t ht' _).le)
        (mul_pos (inv_pos.mpr hNpos) (fixedW_pos _))
  choose d hd hdb using fun i : Fin N=>hpath choice N (fun s=>Z s i) t (A i) hN ht (hasDerivAt_pi.mp hZ i)
  let r := fun i=>d i/(q i t)
  have hr (i : Fin N) : HasDerivAt (q i) (q i t*r i) t := by
    have H := hd i
    change HasDerivAt (q i) (d i) t at H
    exact H.congr_deriv (by dsimp [r]; field_simp [(hp i).ne'])
  let P := ∏ i : Fin N,q i t
  have hP : 0≤P := Finset.prod_nonneg fun i _=>(hp i).le
  have hpder := w1_product_relative_deriv univ q r t (fun i _=>hr i)
  refine ⟨P*(∑ i,r i),hpder,?_⟩
  change |P*(∑ i,r i)|≤_
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold w1_variant_productBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let P' := ∏ j∈univ.erase i,q j t
  have hP' : 0≤P' := Finset.prod_nonneg fun j _=>(hp j).le
  have he : P=q i t*P' := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [he]
  have he' : (q i t*P')*r i=P'*d i := by
    unfold r
    field_simp [(hp i).ne'] <;> ring
  rw [he',abs_mul,abs_of_nonneg hP']
  have hbd := hdb i
  change |d i|≤C*fixedW (Z t i)*(1+‖A i‖) at hbd
  have hbd' := hbd.trans (mul_le_mul_of_nonneg_left
    (w1_variant_accel_le_rowBudget (α N) (ρ N) χ i (Z t)) (mul_nonneg hC (fixedW_pos _).le))
  refine (mul_le_mul_of_nonneg_left hbd' hP').trans_eq ?_
  unfold w1_replaceDensity P' q
  ring

/-- Expected total replacement budget, O(N), in physical coordinates. -/
theorem w1_variant_productBudget_moment {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),2≤N →
      t∈fixedTimeInterval T→ ∫⁻ Z : Config N,ENNReal.ofReal
        (w1_variant_productBudget (α N) (ρ N) χ (fixedQ choice (variantDatumProfile x N) N t) Z)≤
        ENNReal.ofReal (C*N) := by
  obtain ⟨C,hC,h⟩ := w1_variant_replacement_moment hx hχ hα hρ
  refine ⟨C,hC,?_⟩
  intro choice N t hN ht
  let q := fixedQ choice (variantDatumProfile x N) N t
  have hqm : Measurable q := by
    cases choice
    · exact (hx.contDiff_time N hN t ht).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time N hN t ht).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hn : ∀ z,0≤q z := fixedQ_nonneg choice (fun z=>(hx.positive N hN t ht z).le)
  let G := fun (i : Fin N) (Z : Config N)=>w1_replaceDensity q i Z*w1_variant_rowBudget (α N) (ρ N) χ i Z
  have hG (i : Fin N) : Measurable (G i) :=
    (((fixedW_measurable.comp (measurable_pi_apply i)).mul
      (Finset.measurable_prod _ fun j _=>hqm.comp (measurable_pi_apply j))).mul
      (w1_variant_rowBudget_measurable hχ (hα N hN).1 (hρ N hN) i))
  have hGn (i : Fin N) (Z : Config N) : 0≤G i Z :=
    mul_nonneg (mul_nonneg (fixedW_pos _).le (Finset.prod_nonneg fun j _=>hn _)) (w1_variant_rowBudget_nonneg _ _ _ _ _)
  change ∫⁻ Z,ENNReal.ofReal (∑ i : Fin N,G i Z)≤_
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>hGn i _)]
  have hm (i : Fin N) : Measurable (fun Z : Config N=>ENNReal.ofReal (G i Z)) := ENNReal.measurable_ofReal.comp (hG i)
  rw [lintegral_finsetSum _ (fun i _=>hm i)]
  calc
    _ ≤ ∑ i : Fin N,ENNReal.ofReal C := Finset.sum_le_sum fun i _=>h choice N t hN ht i
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_mul hC,ENNReal.ofReal_natCast,mul_comm]

end RieszChaos.ProofsB
