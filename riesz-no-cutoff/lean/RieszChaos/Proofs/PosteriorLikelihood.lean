module
public import RieszChaos.Proofs.PosteriorLocalGaussian
public import RieszChaos.Proofs.PosteriorJointDerivatives

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

theorem productLog_contDiff {ell k : ℕ} (g : ParameterSpace ell → Phase → ℝ) (a : ℝ)
    (hp : ∀ η∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g η))
    (hd : ∀ z, ContDiffOn ℝ 3 (fun η => Real.log (g η z)) (doubledParameterBox a ell))
    (Z : Config k) :
    ContDiffOn ℝ 3 (fun η => Real.log (productDensity (g η) Z)) (doubledParameterBox a ell) := by
  apply (ContDiffOn.sum fun r _ => hd (Z r)).congr
  intro η hη
  exact Real.log_prod (fun r _ => (hp η hη).positive (Z r) |>.ne')

theorem productLog_third {ell k : ℕ} (g : ParameterSpace ell → Phase → ℝ) (a Cstar : ℝ)
    (m : ℕ) (ha : 0<a) (hp : ∀ η∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g η))
    (hd : paramLogDerivativeBound g a m Cstar) (Z : Config k)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) (indices : Fin 3 → Fin ell) :
    |iteratedFDerivWithin ℝ 3 (fun η => Real.log (productDensity (g η) Z)) (doubledParameterBox a ell)
      η (fun r => EuclideanSpace.single (indices r) 1)| ≤ (k:ℝ)*Cstar*(m:ℝ)^27 := by
  have hu : UniqueDiffOn ℝ (doubledParameterBox a ell) := by
    rw [doubled_box_eq_cube]; exact cube_uniqueDiff 0 _ (by positivity)
  have he : EqOn (fun y => Real.log (productDensity (g y) Z))
      (fun y => ∑ r : Fin k, Real.log (g y (Z r))) (doubledParameterBox a ell) := by
    intro y hy
    exact Real.log_prod (fun r _ => (hp y hy).positive (Z r) |>.ne')
  rw [iteratedFDerivWithin_congr he hη 3,iteratedFDerivWithin_fun_sum_apply hu hη
    (fun r _ => hd.1 (Z r) η hη)]
  simp only [ContinuousMultilinearMap.sum_apply]
  change |∑ r : Fin k, paramPartialDeriv g a 3 η (Z r) indices| ≤ _
  calc
    _ ≤ ∑ r : Fin k, |paramPartialDeriv g a 3 η (Z r) indices| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin k, Cstar*(m:ℝ)^27 := Finset.sum_le_sum (fun r _ => by
      simpa using hd.2 3 (by norm_num) (by norm_num) indices η hη (Z r))
    _ = _ := by simp; ring

theorem local_good_hessian {ell : ℕ} (a : ℝ) (o : Euc ell) (d : ℝ) (ha : 0<a) (hd : 0<d)
    (hsub : cube o d ⊆ doubledParameterBox a ell)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l (doubledParameterBox a ell))
    (g : Euc ell) (hg : g∈cube o d) (B B' : Mat ell) (N G V : ℝ)
    (hN : 0≤N) (hgood : ‖fderivWithin ℝ l (doubledParameterBox a ell) g‖+
      ‖likelihoodHessianWithin (doubledParameterBox a ell) l g+N • B'‖≤G)
    (hB : ‖B-B'‖≤V) :
    ‖fderivWithin ℝ l (cube o d) g‖≤G ∧
    ‖Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l (cube o d) g
      (fun r => EuclideanSpace.single (if r=0 then i else j) 1)) + N • B‖ ≤ G+N*V := by
  have hu : UniqueDiffOn ℝ (doubledParameterBox a ell) := by
    rw [doubled_box_eq_cube]; exact cube_uniqueDiff 0 _ (by positivity)
  have hs := cube_uniqueDiff o d hd
  rw [fderivWithin_subset hsub (hs g hg) (hl.differentiableOn (by norm_num) g (hsub hg))]
  constructor
  · linarith [norm_nonneg (likelihoodHessianWithin (doubledParameterBox a ell) l g+N • B')]
  · have he : iteratedFDerivWithin ℝ 2 l (cube o d) g =
        iteratedFDerivWithin ℝ 2 l (doubledParameterBox a ell) g :=
      iteratedFDerivWithin_subset hsub hs hu (hl.of_le (by norm_num)) hg
    rw [he]
    change ‖likelihoodHessianWithin (doubledParameterBox a ell) l g+N • B‖≤_
    have heq : likelihoodHessianWithin (doubledParameterBox a ell) l g+N • B =
      (likelihoodHessianWithin (doubledParameterBox a ell) l g+N • B')+N • (B-B') := by
      rw [smul_sub]; abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hN]
    have h1 : ‖likelihoodHessianWithin (doubledParameterBox a ell) l g+N • B'‖≤G := by
      linarith [norm_nonneg (fderivWithin ℝ l (doubledParameterBox a ell) g)]
    gcongr

theorem productLog_local_third {ell k : ℕ} (g : ParameterSpace ell → Phase → ℝ) (a Cstar : ℝ)
    (m : ℕ) (ha : 0<a) (hp : ∀ η∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g η))
    (hd : paramLogDerivativeBound g a m Cstar) (Z : Config k)
    (o : Euc ell) (d : ℝ) (hD : 0<d) (hsub : cube o d ⊆ doubledParameterBox a ell)
    (η : ParameterSpace ell) (hη : η∈cube o d) (indices : Fin 3 → Fin ell) :
    |iteratedFDerivWithin ℝ 3 (fun η => Real.log (productDensity (g η) Z)) (cube o d)
      η (fun r => EuclideanSpace.single (indices r) 1)| ≤ (k:ℝ)*Cstar*(m:ℝ)^27 := by
  have hu : UniqueDiffOn ℝ (doubledParameterBox a ell) := by
    rw [doubled_box_eq_cube]; exact cube_uniqueDiff 0 _ (by positivity)
  rw [iteratedFDerivWithin_subset hsub (cube_uniqueDiff o d hD) hu (productLog_contDiff g a hp hd.1 Z) hη]
  exact productLog_third g a Cstar m ha hp hd Z η (hsub hη) indices

end RieszChaos.Proofs
