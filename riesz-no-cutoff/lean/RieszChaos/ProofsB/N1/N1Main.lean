module

public import RieszChaos.ProofsB.N1.N1ChainDiff
public import RieszChaos.ProofsB.N1.N1FTCLocal

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval

namespace RieszChaos.N1

open RieszChaos

/-- The algebra identity for `D_N Z + T` of TeX 1055-1066 (per triple
`i,j,k`).  Here `Z = N⁻¹ (p^+ - p)` is the translated-pair correction and
`T = N⁻² g·R_{ik}` is the retained annular term; `F = D_0 p`,
`D'A = D_N A - D_0 A`, and `U - R_{ik} = D_0 A`. -/
theorem mid_algebra_identity {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {S : ℝ → Config N → Config N}
    {R : ℝ → Phase → Phase → Pos} {L : ℝ} {p : ℝ → Phase → Phase → ℝ}
    {i j k : Fin N} {s : ℝ} {Z : Config N}
    (hS : IsRieszParticleFlow α S) (hZ : IsCollisionFree Z)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hL : 0 < L) (hs : s ∈ Set.Ioo (0 : ℝ) (T + 1 - L))
    (hcont : ContinuousOn (fun v : ℝ =>
      R v (Φ v s (Z i)) (Φ v s (Z k))) (Set.Icc (s - L - 1) (s + L + 1)))
    (hp0 : DifferentiableAt ℝ (pairP3 p) (s, Z i, Z j))
    (hp_shift : DifferentiableAt ℝ (pairP3 p)
      (s, velShift (Z i) (shiftT Φ R L i k s Z), Z j))
    (hA_diff : DifferentiableAt ℝ
      (fun τ : ℝ => impulseA Φ R L i k (s + τ) (S τ Z)) 0) :
    let t : Pos := shiftT Φ R L i k s Z
    let wplus : Phase := velShift (Z i) t
    let DA : Pos := DNP S (fun t' W => impulseA Φ R L i k t' W) s Z
    let U : Pos := impulseU Φ R L i k s Z
    let Rik : Pos := retainedR R i k s Z
    let F : ℝ := D0Kernel α f p s (Z i) (Z j)
    let Fplus : ℝ := D0Kernel α f p s wplus (Z j)
    let g : Pos →L[ℝ] ℝ := firstVelDeriv p s (Z i) (Z j)
    let gPlus : Pos →L[ℝ] ℝ := firstVelDeriv p s wplus (Z j)
    let gtilde : Pos →L[ℝ] ℝ := secondVelDeriv p s (Z i) (Z j)
    let gtildePlus : Pos →L[ℝ] ℝ := secondVelDeriv p s wplus (Z j)
    let gxPlus : Pos →L[ℝ] ℝ := firstPosDeriv p s wplus (Z j)
    let Δi : Pos := deltaField α f s Z i
    let Δj : Pos := deltaField α f s Z j
    DN S (fun t' W => (N : ℝ)⁻¹ *
        (shiftedPairObservable Φ p R L i j k t' W -
          pairObservable p i j t' W)) s Z +
      ((N : ℝ)⁻¹ ^ 2) * g Rik =
    (N : ℝ)⁻¹ *
      (Fplus - F - gxPlus t +
        (N : ℝ)⁻¹ * gPlus (U + (DA - (U - Rik))) +
        (gPlus - g) (Δi - (N : ℝ)⁻¹ • Rik) +
        (gtildePlus - gtilde) Δj) := by
  intro t wplus DA U Rik F Fplus g gPlus gtilde gtildePlus gxPlus Δi Δj
  -- Fundamental theorem of calculus for `A`
  have hFTC := D0P_impulseA_eq_on hΦ hL hs hcont
  have hFTC' : D0P Φ (fun t' W => impulseA Φ R L i k t' W) s Z = U - Rik := by
    simpa [U, Rik] using hFTC
  -- derivative of the translation curve
  have hA_has : HasDerivAt (fun τ : ℝ => impulseA Φ R L i k (s + τ) (S τ Z)) DA 0 := by
    have h := hA_diff.hasDerivAt
    simpa [DA, DNP] using h
  have ht_has : HasDerivAt
      (fun τ : ℝ => shiftT Φ R L i k (s + τ) (S τ Z)) ((N : ℝ)⁻¹ • DA) 0 := by
    have h := hA_has.const_smul ((N : ℝ)⁻¹)
    convert h using 1
    · ext τ; rfl
  -- the chain-rule difference
  have hchain := DN_shifted_sub_pair (α := α) (f := f) (Φ := Φ) (S := S)
    (R := R) (L := L) (p := p) (i := i) (j := j) (k := k) (s := s) (Z := Z)
    hS hZ hp0 hp_shift hA_diff
  dsimp only at hchain
  -- identify the Newton derivatives with the fderiv evaluations
  have hLplus : fderiv ℝ (pairP3 p)
      (s, wplus, Z j)
      ((1 : ℝ), (velocity (Z i), rieszAcceleration α Z i + (N : ℝ)⁻¹ • DA),
        rieszParticleField α Z j) =
      DN S (fun t' W => shiftedPairObservable Φ p R L i j k t' W) s Z :=
    (DN_shiftedPairObservable (Φ := Φ) hS hZ hp_shift ht_has).symm
  have hLbase : fderiv ℝ (pairP3 p) (s, Z i, Z j)
      ((1 : ℝ), rieszParticleField α Z i, rieszParticleField α Z j) =
      DN S (pairObservable p i j) s Z :=
    (DN_pairObservable (p := p) hS hZ hp0).symm
  -- linearity of `D_N` on the correction
  have hLHS : DN S (fun t' W => (N : ℝ)⁻¹ *
      (shiftedPairObservable Φ p R L i j k t' W -
        pairObservable p i j t' W)) s Z =
      (N : ℝ)⁻¹ *
        (DN S (fun t' W => shiftedPairObservable Φ p R L i j k t' W) s Z -
          DN S (pairObservable p i j) s Z) := by
    have hs1 := hasDerivAt_shiftedPairObservable_curve (Φ := Φ) hS hZ hp_shift ht_has
    have hs2 := hasDerivAt_pairObservable_curve (p := p) hS hZ hp0
    have hsub := hs1.sub hs2
    have hmul := hsub.const_mul ((N : ℝ)⁻¹)
    have hmul' : HasDerivAt (fun τ : ℝ => (N : ℝ)⁻¹ *
        (shiftedPairObservable Φ p R L i j k (s + τ) (S τ Z) -
          pairObservable p i j (s + τ) (S τ Z)))
        ((N : ℝ)⁻¹ *
          (fderiv ℝ (pairP3 p) (s, wplus, Z j)
              ((1 : ℝ), (velocity (Z i), rieszAcceleration α Z i + (N : ℝ)⁻¹ • DA),
                rieszParticleField α Z j) -
            fderiv ℝ (pairP3 p) (s, Z i, Z j)
              ((1 : ℝ), rieszParticleField α Z i, rieszParticleField α Z j))) 0 := by
      convert hmul using 1
    have hderiv_lhs : DN S (fun t' W => (N : ℝ)⁻¹ *
        (shiftedPairObservable Φ p R L i j k t' W -
          pairObservable p i j t' W)) s Z =
        deriv (fun τ : ℝ => (N : ℝ)⁻¹ *
          (shiftedPairObservable Φ p R L i j k (s + τ) (S τ Z) -
            pairObservable p i j (s + τ) (S τ Z))) 0 := rfl
    rw [hderiv_lhs, hmul'.deriv, hLplus, hLbase]
  rw [hLHS]
  rw [hchain]
  -- final algebra
  have hUA : U + (DA - (U - Rik)) = DA + Rik := by abel
  rw [hUA]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  have h1 : (gPlus - g) Δi = gPlus Δi - g Δi := rfl
  have h2 : (gPlus - g) Rik = gPlus Rik - g Rik := rfl
  rw [h1, h2]
  ring

end RieszChaos.N1
