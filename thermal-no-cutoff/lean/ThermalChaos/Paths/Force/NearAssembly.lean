module
public import ThermalChaos.Paths.Force.Near

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem fe_near (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∫⁻ X, ENNReal.ofReal (q N * ∑ i : Fin N, q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (if q N ≤ distance g (X i).val (X j).val ∧ distance g (X i).val (X j).val < (N:ℝ)^(-(1/3 : ℝ))
            then ‖gradient (green g) ((X i).val - (X j).val)‖ else 0))
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/3 : ℝ))) := by
  obtain ⟨C,hC,hb⟩ := nearForce_row g hg Cρ hCρ
  refine ⟨C,hC,?_⟩
  intro ρ hρ N hN
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  let b := (N:ℝ)^(-(1/3:ℝ))
  have hb0 : 0<b := by unfold b;positivity
  have hb1 : b≤1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hq : 0<q N := by unfold q;positivity
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  let F := nearForce g (q N) b
  let W := fun x y=>ENNReal.ofReal (F x y)
  let ν := Measure.pi (fun _ : Fin N=>mu g ρ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>mu g ρ)))
  have hmW : Measurable (Function.uncurry W) := (nearForce_meas g _ _).ennreal_ofReal
  have hpair (i j : Fin N) : Measurable (fun X : Fin N→Position g=>W (X i) (X j)) := by
    have hp : Measurable (fun X : Fin N→Position g=>(X i,X j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hh := hmW.comp hp
    exact hh
  have hp (i j : Fin N) (hij : j≠i) : ∫⁻ X,W (X i) (X j) ∂ν≤ENNReal.ofReal (C*b) := by
    have hh := StopProofs.mark_pair_two_free g Cρ ρ hρ (fun _ : Fin N→Position g=>1) W
      measurable_const hmW 1 (ENNReal.ofReal (C*b)) i j hij.symm ∅ (fun _=>wrap g 0)
      (by simp) (by simp) ?_ (hb ρ hρ (q N) hq b hb0 hb1)
    · simpa [StopProofs.markLawOn,ν] using hh
    · intro x
      have hprob := StopProofs.markLawOn_probability g Cρ ρ hρ (insert j (insert i ∅)) x
      rw [lintegral_const,one_mul]
      exact le_of_eq hprob.measure_univ
  have he (X : Fin N→Position g) :
      ENNReal.ofReal (q N * ∑ i : Fin N,q N*∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) =
        ENNReal.ofReal (q N)*∑ i : Fin N,ENNReal.ofReal (q N)*∑ j∈Finset.univ.filter (fun j=>j≠i),W (X i) (X j) := by
    rw [ENNReal.ofReal_mul hq.le,ENNReal.ofReal_sum_of_nonneg]
    · apply congrArg (ENNReal.ofReal (q N)*·)
      apply Finset.sum_congr rfl
      intro i hi
      rw [ENNReal.ofReal_mul hq.le,ENNReal.ofReal_sum_of_nonneg]
      exact fun j _=>nearForce_nonneg _ _ _ _ _
    · intro i hi;exact mul_nonneg hq.le (Finset.sum_nonneg fun j _=>nearForce_nonneg _ _ _ _ _)
  change (∫⁻ X,ENNReal.ofReal (q N * ∑ i : Fin N,q N*∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) ∂ν)≤_
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _=>(Finset.measurable_sum _ fun j _=>hpair i j).const_mul _),
    lintegral_finsetSum' _ (fun i _=>((Finset.measurable_sum _ fun j _=>hpair i j).const_mul _).aemeasurable)]
  have hrow (i : Fin N) : ∫⁻ X,ENNReal.ofReal (q N)*∑ j∈Finset.univ.filter (fun j=>j≠i),W (X i) (X j) ∂ν≤ENNReal.ofReal (C*b) := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _=>hpair i j),
      lintegral_finsetSum' _ (fun j _=>(hpair i j).aemeasurable)]
    have hsum : (∑ j∈Finset.univ.filter (fun j=>j≠i),∫⁻ X,W (X i) (X j) ∂ν)≤
        ∑ _j : Fin N,ENNReal.ofReal (C*b) :=
      (Finset.sum_le_sum fun j hj=>hp i j (Finset.mem_filter.mp hj).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>zero_le))
    calc
      _≤ENNReal.ofReal (q N)*∑ _j : Fin N,ENNReal.ofReal (C*b) := by gcongr
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; rw [←mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hq.le,hNq,ENNReal.ofReal_one,one_mul]
  calc
    _≤ENNReal.ofReal (q N)*∑ _i : Fin N,ENNReal.ofReal (C*b) := by gcongr;exact hrow _
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];rw [←mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hq.le,hNq,ENNReal.ofReal_one,one_mul]

end ThermalChaos.PathsProofs
