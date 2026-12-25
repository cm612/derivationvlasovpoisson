module
public import RieszChaos.ProofsB.InfoData.VariantInitialWeights
public import RieszChaos.ProofsB.InfoData.PerturbReserveBox

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset CoulombCutoff
open scoped ContDiff

/-- Initial all-weight bounds simultaneously for every phase derivative up to
M+1 on the reserve parameter box, with constants independent of m,ell,a. -/
theorem w1_variant_initial_ladder (M : ℕ) (C : ℕ→ℝ) (L : ℝ) (k : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ)
      (h : Fin ell→Phase→ℝ),W1PerturbInput M m ell a C B h →
      ∀ η∈w1ReserveBox a ell 0,∀ j≤M+1,∀ z,
      japaneseBracket z^k*‖iteratedFDeriv ℝ j (w1PerturbDatum L B h η) z‖≤A := by
  let C' := fun j=>3*C j
  have H (i : Fin (M+2)) := w1_perturb_initial_rapid_decay M C' L i (by omega) k
  choose A hA HA using H
  refine ⟨∑ i : Fin (M+2),A i,sum_nonneg (fun i _=>hA i),?_⟩
  intro m ell a B h Hinput η hη j hj z
  let h' := fun i z=>3*h i z
  have Hinput' : W1PerturbInput M m ell a C' B h' := w1_perturb_input_scaled Hinput 3 (by norm_num)
  have hmemb : ((3:ℝ)⁻¹ • η)∈doubledParameterBox a ell := by
    intro i
    have hh := hη i
    change |(3:ℝ)⁻¹*η i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    norm_num at hh
    linarith
  have heq : w1PerturbDatum L B h' ((3:ℝ)⁻¹ • η)=w1PerturbDatum L B h η :=
    w1_perturb_datum_scaled L B h 3 (by norm_num) η
  let i : Fin (M+2) := ⟨j,by omega⟩
  rw [←heq]
  exact (HA i m ell a B h' Hinput' _ hmemb z).trans (single_le_sum (fun i _=>hA i) (mem_univ i))

end RieszChaos.ProofsB
