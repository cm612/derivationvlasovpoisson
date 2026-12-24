module
public import RieszChaos.Proofs.PosteriorGaussianTail
public import RieszChaos.Proofs.PosteriorFisher

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

theorem quadratic_at_good_error {ell : ℕ} (o g : Euc ell) (d : ℝ) (hd : 0 < d)
    (hg : g ∈ cube o d)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l (cube o d))
    (B : Matrix (Fin ell) (Fin ell) ℝ) (c N G K : ℝ) (hc : 0<c) (hN : 0<N)
    (hG : 0≤G) (hK : 0≤K)
    (hB : ∀ u : Euc ell, c*‖u‖^2 ≤ ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) B u⟫_ℝ)
    (hgrad : ‖fderivWithin ℝ l (cube o d) g‖ ≤ G)
    (hhess : ‖Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l (cube o d) g
      (fun r => EuclideanSpace.single (if r=0 then i else j) 1)) + N • B‖ ≤
          G + K*(ell:ℝ)^2*d)
    (hthird : ∀ z ∈ cube o d, ∀ i j k : Fin ell,
      |iteratedFDerivWithin ℝ 3 l (cube o d) z
        (fun r => EuclideanSpace.single (if r=0 then i else if r=1 then j else k) 1)| ≤ K) :
    ∀ y ∈ cube o d,
      |l y-(l g+fderivWithin ℝ l (cube o d) g (y-g)-
        (N/2)*⟪y-g,Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin ell) B (y-g)⟫_ℝ)| ≤
      6*(G+K*(ell:ℝ)^2*d)*(ell:ℝ)*d^2 := by
  let L := fderivWithin ℝ l (cube o d) g
  let A := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin ell) B
  intro y hy
  let u := y-g
  have hu (i : Fin ell) : |u i| ≤ 2*d := by
    change |y i-g i| ≤ _
    rw [show y i-g i = (y i-o i)-(g i-o i) by ring]
    exact (abs_sub _ _).trans (by linarith [hy i,hg i])
  have hnorm := coord_norm_sq u (2*d) (by positivity) hu
  have hT := segment_taylor_two (cube o d) (cube_convex o d) (cube_uniqueDiff o d hd)
    l hl g y hg hy ((ell:ℝ)^3*(2*d)^3*K)
    (fun z hz => multilinear_three_bound _ u d K hd.le hK hu (hthird z hz))
  let H := Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l (cube o d) g
    (fun r => EuclideanSpace.single (if r=0 then i else j) 1))
  have hH : iteratedFDerivWithin ℝ 2 l (cube o d) g (fun _ => u) =
      ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ := multilinear_two_matrix _ _
  have hE : |⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ + N*⟪u,A u⟫_ℝ| ≤
      (G+K*(ell:ℝ)^2*d)*‖u‖^2 := by
    have he : ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ + N*⟪u,A u⟫_ℝ =
        ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) (H+N • B) u⟫_ℝ := by
      rw [map_add,map_smul]; change _ = ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u+N • A u⟫_ℝ
      rw [inner_add_right,inner_smul_right]
    rw [he]
    calc
      _ ≤ ‖u‖*‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) (H+N • B) u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖*(‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) (H+N • B)‖*‖u‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖H+N • B‖*‖u‖^2 := by rw [Matrix.cstar_norm_def]; ring
      _ ≤ _ := by gcongr
  change |l y-(l g+L u+1/2*iteratedFDerivWithin ℝ 2 l (cube o d) g (fun _ => u))| ≤ _ at hT
  rw [hH] at hT
  change |l y-(l g+L u-N/2*⟪u,A u⟫_ℝ)| ≤ _
  rw [show l y-(l g+L u-N/2*⟪u,A u⟫_ℝ) =
    (l y-(l g+L u+1/2*⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ))+
    1/2*(⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ+N*⟪u,A u⟫_ℝ) by ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (ell:ℝ)^3*(2*d)^3*K/2 + 1/2*((G+K*(ell:ℝ)^2*d)*‖u‖^2) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)]; gcongr
    _ ≤ (ell:ℝ)^3*(2*d)^3*K/2 + 1/2*((G+K*(ell:ℝ)^2*d)*((ell:ℝ)*(2*d)^2)) := by gcongr
    _ ≤ _ := by nlinarith [show 0≤G*(ell:ℝ)*d^2 by positivity]

theorem matrixQuad_real_smul {ell : ℕ} (a : ℝ) (B : Mat ell) (x : Euc ell) :
    matrixQuad (a • B) x = a*matrixQuad B x := by
  rw [matrixQuad_eq_dotProduct,matrixQuad_eq_dotProduct,←Matrix.inner_toEuclideanCLM,←Matrix.inner_toEuclideanCLM,map_smul]
  change ⟪x,a • clm B x⟫_ℝ = _
  rw [inner_smul_right]

theorem spectralBounds_smul_pos {ell : ℕ} (N c C : ℝ) (hN : 0<N) (B : Mat ell)
    (hB : matrixSpectralBounds c C B) :
    matrixSpectralBounds (N*c) (N*C) (N • B) := by
  constructor
  · intro x
    rw [←smul_smul,matrixQuad_real_smul,matrixQuad_real_smul]
    rw [matrixQuad_real_smul]
    have h := hB.1 x
    rw [matrixQuad_real_smul] at h
    exact mul_le_mul_of_nonneg_left h hN.le
  · intro x
    rw [←smul_smul,matrixQuad_real_smul,matrixQuad_real_smul]
    rw [matrixQuad_real_smul]
    have h := hB.2 x
    rw [matrixQuad_real_smul] at h
    exact mul_le_mul_of_nonneg_left h hN.le

theorem local_quadratic_gaussian {ell : ℕ} (o g : Euc ell) (d b : ℝ) (hd : 0<d) (hb : 0<b)
    (hg : g∈cube o (d-b))
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l (cube o d))
    (B : Mat ell) (c C N G K : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0<N)
    (hG : 0≤G) (hK : 0≤K) (hBt : B.transpose=B)
    (hB : matrixSpectralBounds c C B)
    (hgrad : ‖fderivWithin ℝ l (cube o d) g‖≤G)
    (hhess : ‖Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l (cube o d) g
      (fun r => EuclideanSpace.single (if r=0 then i else j) 1)) + N • B‖ ≤
          G+K*(ell:ℝ)^2*d)
    (hthird : ∀ z ∈ cube o d, ∀ i j k : Fin ell,
      |iteratedFDerivWithin ℝ 3 l (cube o d) z
        (fun r => EuclideanSpace.single (if r=0 then i else if r=1 then j else k) 1)| ≤ K)
    (htrim : G/(N*c)≤b/2) :
    ∃ (Q : Euc ell → ℝ) (z : Euc ell) (w : ℝ),
      Continuous Q ∧ 0<w ∧ z∈cube o (d-b/2) ∧
      (∀ y∈cube o d, |l y-Q y|≤6*(G+K*(ell:ℝ)^2*d)*(ell:ℝ)*d^2) ∧
      (volume : Measure (Euc ell)).withDensity (fun y => ENNReal.ofReal (Real.exp (Q y))) =
        ENNReal.ofReal w • (gaussianWithPrecision (N • B)).map (fun x => x+z) := by
  let L := fderivWithin ℝ l (cube o d) g
  let P := N • B
  let z := g+clm P⁻¹ ((InnerProductSpace.toDual ℝ (Space ell)).symm L)
  let Q := fun y => l g+L (y-g)-matrixQuad P (y-g)/2
  have hP : matrixSpectralBounds (N*c) (N*C) P := spectralBounds_smul_pos N c C hN B hB
  have hPpos : P.PosDef := spectral_posDef P (by dsimp [P]; rw [hBt]) (N*c) (N*C) (by positivity) hP
  obtain ⟨w,hw,hden⟩ := quadratic_likelihood_gaussian P hPpos g (l g) L
  refine ⟨Q,z,w,?_,hw,?_,?_,hden⟩
  · dsimp [Q,matrixQuad]; fun_prop
  · have hz : ‖z-g‖ ≤ G/(N*c) := by
      have he : z-g = clm P⁻¹ ((InnerProductSpace.toDual ℝ (Space ell)).symm L) := by dsimp [z]; abel
      rw [he]
      calc
        _ ≤ ‖clm P⁻¹‖*‖(InnerProductSpace.toDual ℝ (Space ell)).symm L‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖P⁻¹‖*‖L‖ := by rw [LinearIsometryEquiv.norm_map,Matrix.cstar_norm_def]
        _ ≤ (N*c)⁻¹*G := mul_le_mul (spectral_inverse_norm_bound P hPpos _ _ (by positivity) hP) hgrad (norm_nonneg _) (by positivity)
        _ = _ := by ring
    intro i
    rw [show z i-o i=(z i-g i)+(g i-o i) by ring]
    have hdist : |z i-g i|≤b/2 := (PiLp.norm_apply_le (z-g) i).trans (hz.trans htrim)
    exact (abs_add_le _ _).trans (by linarith [hg i,hdist])
  · have hB' (x : Euc ell) : c*‖x‖^2≤⟪x,clm B x⟫_ℝ := by
      have h := hB.1 x
      rw [matrixQuad_smul_one,←EuclideanSpace.real_norm_sq_eq,matrixQuad_eq_dotProduct,←Matrix.inner_toEuclideanCLM] at h
      exact h
    have hg' : g∈cube o d := fun i => (hg i).trans (sub_le_self _ hb.le)
    intro y hy
    have h := quadratic_at_good_error o g d hd hg' l hl B c N G K hc hN hG hK hB' hgrad hhess hthird y hy
    dsimp [Q,P]
    rw [matrixQuad_real_smul,matrixQuad_eq_dotProduct,←Matrix.inner_toEuclideanCLM,show N*⟪y-g,clm B (y-g)⟫_ℝ/2=N/2*⟪y-g,clm B (y-g)⟫_ℝ by ring]
    exact h

end RieszChaos.Proofs
