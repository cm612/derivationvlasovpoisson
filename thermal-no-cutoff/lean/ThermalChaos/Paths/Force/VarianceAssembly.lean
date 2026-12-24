module
public import ThermalChaos.Paths.Force.VarianceBound

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem Aforce_meas_bdd (g : Geometry) (N : ℕ) (hN : 2≤N) (i : Fin N) :
    Measurable (fun X : Fin N→Position g=>Aforce g X i) ∧
    (∀ X : Fin N→Position g,0≤Aforce g X i) ∧
    ∀ X : Fin N→Position g,|Aforce g X i|≤(q N)^(-2:ℝ) := by
  have hq : 0<q N := by unfold q;positivity
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  let F := Aterm g (q N)
  have hm := (pair_sum_meas N F (Aterm_meas g (q N)) i).const_mul (q N)
  have hX (X : Fin N→Position g) : 0≤Aforce g X i :=
    mul_nonneg hq.le (Finset.sum_nonneg fun j _=>Aterm_nonneg _ _ _ _)
  refine ⟨hm,hX,?_⟩
  intro X
  rw [abs_of_nonneg (hX X)]
  change q N*(∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))≤_
  calc
    _≤q N*(∑ j∈Finset.univ.filter (fun j=>j≠i),(q N)^(-2:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hq.le
      exact Finset.sum_le_sum fun j _=>(le_abs_self _).trans (Aterm_bound g _ hq _ _)
    _≤q N*(∑ _j : Fin N,(q N)^(-2:ℝ)) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>by positivity) hq.le
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];rw [←mul_assoc,hNq,one_mul]

theorem force_variance_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      evariance (fun X : Fin N → Position g => Yforce g ρ (q N) X)
        (Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C / N) := by
  obtain ⟨K,hK,hrep⟩ := force_replacement_proof g hg Cρ hCρ
  obtain ⟨M,hM,hA2⟩ := force_A_moment g hg Cρ hCρ
  refine ⟨3*K^2*(1+2*M),by positivity,?_⟩
  intro ρ hρ N hN
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let πN := Measure.pi (fun _ : Fin N=>mu g ρ)
  letI : IsProbabilityMeasure πN := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>mu g ρ)))
  let f := fun X : Fin N→Position g=>Yforce g ρ (q N) X
  obtain ⟨hf,hfb⟩ := yforce_bounded_measurable g hg Cρ hCρ ρ hρ N hN
  let A := fun i : Fin N=>fun X : Fin N→Position g=>Aforce g X i
  have hAm (i) : Measurable (A i) := (Aforce_meas_bdd g N hN i).1
  have hA0 (i X) : 0≤A i X := (Aforce_meas_bdd g N hN i).2.1 X
  have hAb (i X) : |A i X|≤(q N)^(-2:ℝ) := (Aforce_meas_bdd g N hN i).2.2 X
  have hA2' (i : Fin N) : (∫ X,(A i X)^2 ∂πN)≤M := by
    have hmem := bounded_memLp_two πN (A i) (hAm i) _ (hAb i)
    have hI : Integrable (fun X=>(A i X)^2) πN := by
      simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have hh := hA2 ρ hρ N hN i
    change (∫⁻ X,ENNReal.ofReal ((A i X)^2) ∂πN)≤_ at hh
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun X=>sq_nonneg _)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp hh
  exact variance_replacement_bound (mu g ρ) N hN f hf hfb A hAm hA0 _ hAb M K hM hK hA2' (hrep ρ hρ N hN)

end ThermalChaos.PathsProofs
