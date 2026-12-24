module
public import RepulsiveChaos.Step.Rest.SquareBudget
public import RepulsiveChaos.Step.Rest.RemainderBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- CP8 exact fixed-tuning linear/square bound. No new column premise:
the complete physical/reference packing estimate has already supplied it. -/
theorem lin_bound (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, ∀ Y ∈ ({physical s, refStep s back} : Set (ℝ → Config N)),
      (∫ t in Icc s.a s.b, ∑ i, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3) →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    ∀ back : Bool, (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤ C*logScale N^K*spacingD N := by
  obtain ⟨C₁,hC₁,K₁,N₁,hsq⟩ := scaled_error_square_budget δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₂,hC₂,K₂,N₂,hint⟩ := internal_difference_sum δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₃,hC₃,K₃,N₃,hext⟩ := exterior_secant_all δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom tuning ht
  let C := C₁+C₂+C₃*Cgeom+max Cdata 0*Cgeom
  let K := K₁+K₂+K₃+Kgeom
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,K,max (max N₁ (max N₂ N₃)) 2,?_⟩
  intro N hN s hs hδs hσs htuning S hS hExt hSum back
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let D := spacingD N
  let L := logScale N
  let d := maxStepError s back
  let R := stepRemainder s back
  let I := Icc s.a s.b
  let A (i : Fin N) := ∫ t in I,‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i-
        exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (refStep s back t) Finset.univ i‖
  let B (i : Fin N) := ∫ t in I,‖smallInternalRow χ δ σ s (physical s) t i-
        smallInternalRow χ δ σ s (refStep s back) t i‖
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN2
  have hLp : 0 < L := by linarith
  have hCd := hs.2.2.2.2.2.2.1.C_pos
  have hd (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hsumAll : (∑ j,d j) ≤ Cgeom*L^Kgeom/D := hSum back
  have hsumS : (∑ i ∈ S,d i) ≤ Cgeom*L^Kgeom/D :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hd i).trans (hSum back)
  have hsq' := hsq N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS (hExt back (physical s) (by simp)) back
  have hint' := hint N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))) s hs hδs hσs S hS back
  have hext' := hext N ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))) s hs hδs hσs htuning S hS.2.2.1 back
  change (∑ i ∈ S,(d i)^2) ≤ C₁*L^K₁*D at hsq'
  change (∑ i ∈ S,B i) ≤ C₂*L^K₂*D at hint'
  change (∑ i ∈ S,A i) ≤ C₃*L^K₃*D^2*(∑ j,d j) at hext'
  have hA : (∑ i ∈ S,A i) ≤ C₃*Cgeom*L^(K₃+Kgeom)*D := by
    exact (hext'.trans (mul_le_mul_of_nonneg_left hsumAll (by positivity))).trans_eq (by
      rw [pow_add]
      field_simp [hD.ne'])
  have hR (i : Fin N) : R i ≤ A i+B i+Cdata*D^2*d i :=
    remainder_row_bound δ σ T pad Cdata cdata χ hχ s hs hδs hσs back i
  have hRsum : (∑ i ∈ S,R i) ≤ C₃*Cgeom*L^(K₃+Kgeom)*D+C₂*L^K₂*D+Cdata*Cgeom*L^Kgeom*D := by
    calc
      _ ≤ ∑ i ∈ S,(A i+B i+Cdata*D^2*d i) := Finset.sum_le_sum fun i _ => hR i
      _ = (∑ i ∈ S,A i)+(∑ i ∈ S,B i)+Cdata*D^2*(∑ i ∈ S,d i) := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := add_le_add (add_le_add hA hint') ((mul_le_mul_of_nonneg_left hsumS (by positivity)).trans_eq (by field_simp [hD.ne']))
  have hp₁ : L^K₁ ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
  have hp₂ : L^K₂ ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
  have hp₃ : L^(K₃+Kgeom) ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
  have hpg : L^Kgeom ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
  change (∑ i ∈ S,((d i)^2+R i)) ≤ C*L^K*D
  rw [Finset.sum_add_distrib]
  refine (add_le_add hsq' hRsum).trans ?_
  rw [show C*L^K*D=C₁*L^K*D+(C₃*Cgeom*L^K*D+C₂*L^K*D+Cdata*Cgeom*L^K*D) by unfold C; rw [max_eq_left hCd.le]; ring]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₁ hC₁.le) hD.le)
    (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₃ (by positivity)) hD.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₂ hC₂.le) hD.le))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpg (by positivity)) hD.le))

end RepulsiveChaos.StepRest
