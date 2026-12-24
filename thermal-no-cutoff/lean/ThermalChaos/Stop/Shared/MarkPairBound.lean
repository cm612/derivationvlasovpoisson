module
public import ThermalChaos.Stop.Shared.MarkPair

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem mark_pair_one_free (g : Geometry) (Cρ : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g Cρ ρ) {N : ℕ}
    (P : (Fin N→Position g)→ℝ≥0∞) (W : Position g→Position g→ℝ≥0∞)
    (hmP : Measurable P) (hmW : Measurable (Function.uncurry W))
    (C B : ℝ≥0∞) (i j : Fin N) (hij : i≠j)
    (S : Finset (Fin N)) (u : Fin N→Position g) (hi : i∈S) (hj : j∉S)
    (hrow : ∀ x,∫⁻ X,P X ∂markLawOn g ρ (insert j S) x≤C)
    (hball : ∀ x,∫⁻ y,W x y ∂mu g ρ≤B) :
    ∫⁻ X,P X*W (X i) (X j) ∂markLawOn g ρ S u≤C*B := by
  classical
  let f := fun X : Fin N→Position g=>P X*W (X i) (X j)
  have hp : Measurable (fun X : Fin N→Position g=>(X i,X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmf : Measurable f := hmP.mul (hmW.comp hp)
  change ∫⁻ X,f X ∂markLawOn g ρ S u≤C*B
  rw [markLawOn_update g Cρ ρ hρ S u j hj f hmf]
  calc
    _≤∫⁻ y,C*W (u i) y ∂mu g ρ := by
      apply lintegral_mono
      intro y
      let u' := Function.update u j y
      have hfixi := markLawOn_ae g Cρ ρ hρ (insert j S) u' i (Finset.mem_insert_of_mem hi)
      have hfixj := markLawOn_ae g Cρ ρ hρ (insert j S) u' j (Finset.mem_insert_self _ _)
      have he : (∫⁻ X,f X ∂markLawOn g ρ (insert j S) u')=
          ∫⁻ X,P X*W (u i) y ∂markLawOn g ρ (insert j S) u' := by
        apply lintegral_congr_ae
        filter_upwards [hfixi,hfixj] with X hi' hj'
        change P X*W (X i) (X j)=P X*W (u i) y
        rw [hi',hj']
        simp [u',Function.update_of_ne hij]
      change (∫⁻ X,f X ∂markLawOn g ρ (insert j S) u')≤_
      rw [he,lintegral_mul_const _ hmP]
      change (∫⁻ X,P X ∂markLawOn g ρ (insert j S) u')*W (u i) y ≤ C*W (u i) y
      gcongr
      exact hrow u'
    _=C*(∫⁻ y,W (u i) y ∂mu g ρ) := by
      have hm : Measurable (fun y=>W (u i) y) := hmW.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul _ hm
    _≤C*B := by gcongr;exact hball _

theorem mark_pair_two_free (g : Geometry) (Cρ : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g Cρ ρ) {N : ℕ}
    (P : (Fin N→Position g)→ℝ≥0∞) (W : Position g→Position g→ℝ≥0∞)
    (hmP : Measurable P) (hmW : Measurable (Function.uncurry W))
    (C B : ℝ≥0∞) (i j : Fin N) (hij : i≠j)
    (S : Finset (Fin N)) (u : Fin N→Position g) (hi : i∉S) (hj : j∉S)
    (hrow : ∀ x,∫⁻ X,P X ∂markLawOn g ρ (insert j (insert i S)) x≤C)
    (hball : ∀ x,∫⁻ y,W x y ∂mu g ρ≤B) :
    ∫⁻ X,P X*W (X i) (X j) ∂markLawOn g ρ S u≤C*B := by
  classical
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let f := fun X : Fin N→Position g=>P X*W (X i) (X j)
  have hp : Measurable (fun X : Fin N→Position g=>(X i,X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmf : Measurable f := hmP.mul (hmW.comp hp)
  change ∫⁻ X,f X ∂markLawOn g ρ S u≤C*B
  rw [markLawOn_update g Cρ ρ hρ S u i hi f hmf]
  have hj' : j∉insert i S := by simp [hij.symm,hj]
  calc
    _≤∫⁻ _y,C*B ∂mu g ρ := lintegral_mono fun y=>
      mark_pair_one_free g Cρ ρ hρ P W hmP hmW C B i j hij _ (Function.update u i y)
        (Finset.mem_insert_self _ _) hj' hrow hball
    _=_ := by simp

end ThermalChaos.StopProofs
