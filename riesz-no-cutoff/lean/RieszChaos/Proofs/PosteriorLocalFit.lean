module
public import RieszChaos.Proofs.PosteriorMixtureMoment

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Matrix ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

/-- An unnormalised local density has a two-sided multiplicative approximation
by a Gaussian and the Gaussian puts at least δ mass on the local cube. -/
def LocalGaussianFit {ell : ℕ} (D : Set (Space ell)) (f : Space ell → ℝ≥0∞)
    (P : Mat ell) (z : Space ell) (E δ : ℝ≥0∞) : Prop :=
  ∃ (q : Space ell → ℝ≥0∞) (w : ℝ≥0∞), Measurable q ∧
    (∀ x∈D, f x≤E*q x) ∧ (∀ x∈D, q x≤E*f x) ∧
    (volume : Measure (Space ell)).withDensity q = w • ((gaussianWithPrecision P).map (fun x => x+z)) ∧
    δ ≤ ((gaussianWithPrecision P).map (fun x => x+z)) D

theorem localGaussianFit_of_good {ell : ℕ} (o g : Euc ell) (d b : ℝ) (hd : 0<d) (hb : 0<b)
    (hg : g∈cube o (d-b))
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l (cube o d))
    (B : Mat ell) (c C N G K ε δ : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0<N)
    (hG : 0≤G) (hK : 0≤K) (hBt : B.transpose=B) (hB : matrixSpectralBounds c C B)
    (hgrad : ‖fderivWithin ℝ l (cube o d) g‖≤G)
    (hhess : ‖Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l (cube o d) g
      (fun r => EuclideanSpace.single (if r=0 then i else j) 1)) + N • B‖≤G+K*(ell:ℝ)^2*d)
    (hthird : ∀ x∈cube o d, ∀ i j k : Fin ell,
      |iteratedFDerivWithin ℝ 3 l (cube o d) x
        (fun r => EuclideanSpace.single (if r=0 then i else if r=1 then j else k) 1)|≤K)
    (htrim : G/(N*c)≤b/2)
    (hε : 6*(G+K*(ell:ℝ)^2*d)*(ell:ℝ)*d^2≤ε)
    (hδ : δ≤1-(ell:ℝ)*(N*c)⁻¹/(b/2)^2) (hδpos : 0<δ) :
    ∃ z, LocalGaussianFit (cube o d) (fun x => ENNReal.ofReal (Real.exp (l x)))
      (N • B) z (ENNReal.ofReal (Real.exp ε)) (ENNReal.ofReal δ) := by
  obtain ⟨Q,z,w,hQ,hw,hz,happ,hden⟩ := local_quadratic_gaussian o g d b hd hb hg l hl B c C N G K hc hC hN hG hK hBt hB hgrad hhess hthird htrim
  refine ⟨z,fun x => ENNReal.ofReal (Real.exp (Q x)),ENNReal.ofReal w,ENNReal.measurable_ofReal.comp hQ.measurable.exp,?_,?_,hden,?_⟩
  · exact (exp_log_local_comparison (cube o d) l Q ε (fun x hx => (happ x hx).trans hε)).1
  · exact (exp_log_local_comparison (cube o d) l Q ε (fun x hx => (happ x hx).trans hε)).2
  · have hB' := spectralBounds_smul_pos N c C hN B hB
    have hP : (N • B).PosDef := spectral_posDef _ (by rw [Matrix.transpose_smul,hBt]) _ _ (by positivity) hB'
    exact (ENNReal.ofReal_le_ofReal hδ).trans (gaussian_cube_mass _ hP _ _ d (b/2) (by positivity) (by positivity) hB' o z hz (by linarith))

theorem LocalGaussianFit.congr {ell : ℕ} {D : Set (Space ell)} {f g : Space ell → ℝ≥0∞}
    {P : Mat ell} {z : Space ell} {E δ : ℝ≥0∞}
    (h : LocalGaussianFit D f P z E δ) (he : EqOn g f D) :
    LocalGaussianFit D g P z E δ := by
  obtain ⟨q,w,hq,hu,hl,hd,hm⟩ := h
  exact ⟨q,w,hq,fun x hx => by rw [he hx]; exact hu x hx,fun x hx => by rw [he hx]; exact hl x hx,hd,hm⟩

theorem LocalGaussianFit.moment {ell : ℕ} {D : Set (Space ell)} (hD : MeasurableSet D)
    {f : Space ell → ℝ≥0∞} {P : Mat ell} {z : Space ell} {E δ : ℝ≥0∞}
    (fit : LocalGaussianFit D f P z E δ) (hE : E ≠ ⊤) (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤)
    (v : Space ell → ℝ≥0∞) (hv : Measurable v) (A : ℝ≥0∞)
    (hmom : (∫⁻ x, v x ∂((gaussianWithPrecision P).map (fun x => x+z)))≤A) :
    (∫⁻ x in D, f x*v x) ≤ E*E*δ⁻¹*A*(∫⁻ x in D, f x) := by
  obtain ⟨q,w,hq,hu,hl,hd,hm⟩ := fit
  exact local_test_transfer volume _ D hD f q v hq hv w E δ A hE hδ hδ' hu hl hd hm hmom

end RieszChaos.Proofs
