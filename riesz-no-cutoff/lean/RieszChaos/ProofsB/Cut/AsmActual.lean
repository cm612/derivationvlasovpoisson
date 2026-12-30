module

public import RieszChaos.ProofsB.Cut.AsmVariation

@[expose] public section
namespace RieszChaos.ProofsB

set_option maxHeartbeats 600000 in
/-- The unswitched term in the tapered transport identity is precisely the
corrected transport integrand of the transport-cost hypothesis. -/
theorem cut_asm_raw_transport_eq (D : CutTrial) (n : ℕ) {N : ℕ}
    (s u : ℝ) (i j : Fin N) (Z : Config N) (hZ : IsCollisionFree Z)
    (hsu : s + u ∈ profileTimeInterval D.T) :
    let L := cut_raw D n N
    let Y := fun k => predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
    let V := fun k => S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j k n u Z
    let Q := fun p : Phase × Phase => cut_Q D N (s+u) p.1 p.2
    DifferentiableAt ℝ Q (Y i, Y j) →
    (∀ k ∈ ({i,j} : Finset (Fin N)),
      HasDerivAt (fun t => predictedPath D.α D.χ D.row D.flow.Φ n (s+t) N i j k
        (u-t) (D.S N t Z)) (V k) 0) →
    DifferentiableAt ℝ (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2) ((s,Z),u) →
    fderiv ℝ (fun p : ℝ × Config N => L p.1 i j u p.2) (s,Z)
        ((1 : ℝ), RieszChaos.rieszParticleField D.α Z) -
      deriv (fun v => L s i j v Z) u = cut_LT D.flow (D.a N) D.χ D.row n s i j u Z := by
  intro L Y V Q hQ hP hL
  let γ (t : ℝ) : ℝ × Config N := (s+t,D.S N t Z)
  let U := ((1 : ℝ),RieszChaos.rieszParticleField D.α Z)
  have hd := (D.hS N).deriv 0 Z hZ
  rw [(D.hS N).zero] at hd
  have hγ : HasDerivAt γ U 0 :=
    ((hasDerivAt_id (0:ℝ)).const_add s).prodMk hd
  have hγ0 : γ 0 = (s,Z) := by simp [γ, (D.hS N).zero]
  exact cut_asm_partial_difference hγ hγ0 hL (cut_asm_raw_diagonal D n s u i j Z hsu hQ hP)

end RieszChaos.ProofsB
