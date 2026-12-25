module

public import RieszChaos.ProofsB.N1.N1Chain

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval

namespace RieszChaos.N1

open RieszChaos

/-- The chain-rule difference for the shifted pair kernel:
`D_N p^+ - D_N p` expressed through `F^±`, the partial derivatives of `p`
and the force defects `Δ_i, Δ_j` (TeX 1055-1066, before inserting `D_0 A`). -/
theorem DN_shifted_sub_pair {N : ℕ} {α : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {S : ℝ → Config N → Config N}
    {R : ℝ → Phase → Phase → Pos} {L : ℝ} {p : ℝ → Phase → Phase → ℝ}
    {i j k : Fin N} {s : ℝ} {Z : Config N}
    (hS : IsRieszParticleFlow α S) (hZ : IsCollisionFree Z)
    (hp0 : DifferentiableAt ℝ (pairP3 p) (s, Z i, Z j))
    (hp_shift : DifferentiableAt ℝ (pairP3 p)
      (s, velShift (Z i) (shiftT Φ R L i k s Z), Z j))
    (hA_diff : DifferentiableAt ℝ
      (fun τ : ℝ => impulseA Φ R L i k (s + τ) (S τ Z)) 0) :
    let t : Pos := shiftT Φ R L i k s Z
    let wplus : Phase := velShift (Z i) t
    let DA : Pos := DNP S (fun t' W => impulseA Φ R L i k t' W) s Z
    let F : ℝ := D0Kernel α f p s (Z i) (Z j)
    let Fplus : ℝ := D0Kernel α f p s wplus (Z j)
    let g : Pos →L[ℝ] ℝ := firstVelDeriv p s (Z i) (Z j)
    let gPlus : Pos →L[ℝ] ℝ := firstVelDeriv p s wplus (Z j)
    let gtilde : Pos →L[ℝ] ℝ := secondVelDeriv p s (Z i) (Z j)
    let gtildePlus : Pos →L[ℝ] ℝ := secondVelDeriv p s wplus (Z j)
    let gxPlus : Pos →L[ℝ] ℝ := firstPosDeriv p s wplus (Z j)
    let Δi : Pos := deltaField α f s Z i
    let Δj : Pos := deltaField α f s Z j
    DN S (fun t' W => shiftedPairObservable Φ p R L i j k t' W) s Z -
        DN S (pairObservable p i j) s Z =
      Fplus - F - gxPlus t + (N : ℝ)⁻¹ * gPlus DA +
        (gPlus - g) Δi + (gtildePlus - gtilde) Δj := by
  intro t wplus DA F Fplus g gPlus gtilde gtildePlus gxPlus Δi Δj
  -- derivative of the translation curve
  have hA_has : HasDerivAt (fun τ : ℝ => impulseA Φ R L i k (s + τ) (S τ Z)) DA 0 := by
    have h := hA_diff.hasDerivAt
    simpa [DA, DNP] using h
  have ht_has : HasDerivAt
      (fun τ : ℝ => shiftT Φ R L i k (s + τ) (S τ Z)) ((N : ℝ)⁻¹ • DA) 0 := by
    have h := hA_has.const_smul ((N : ℝ)⁻¹)
    convert h using 1
    · ext τ; rfl
  -- the two flow derivatives
  have hDNplus := DN_shiftedPairObservable (Φ := Φ) hS hZ hp_shift ht_has
  have hDNp := DN_pairObservable (p := p) hS hZ hp0
  -- evaluation at the shifted point
  have hTplus : ((1 : ℝ),
        (velocity (Z i), rieszAcceleration α Z i + (N : ℝ)⁻¹ • DA),
        rieszParticleField α Z j) =
      ((1 : ℝ), vlasovField α f s wplus, vlasovField α f s (Z j)) +
      (((0 : ℝ)), (-t, Δi + (N : ℝ)⁻¹ • DA), (((0 : Pos)), Δj)) := by
    ext i' <;> simp [wplus, Δi, Δj, deltaField, vlasovField, rieszParticleField, velShift,
      position, velocity, configVelocity]
    ring
  have hplus_eval : fderiv ℝ (pairP3 p) (s, wplus, Z j)
      ((1 : ℝ), (velocity (Z i), rieszAcceleration α Z i + (N : ℝ)⁻¹ • DA),
        rieszParticleField α Z j) =
      Fplus - gxPlus t + (N : ℝ)⁻¹ * gPlus DA + gPlus Δi + gtildePlus Δj := by
    rw [hTplus, map_add]
    have h0 : fderiv ℝ (pairP3 p) (s, wplus, Z j)
        ((1 : ℝ), vlasovField α f s wplus, vlasovField α f s (Z j)) = Fplus := rfl
    rw [h0, fderiv_pairP3_phaseDiff p hp_shift (-t) (Δi + (N : ℝ)⁻¹ • DA) Δj]
    simp only [map_neg, map_add, map_smul, smul_eq_mul]
    ring
  -- evaluation at the base point
  have hTbase : ((1 : ℝ), rieszParticleField α Z i, rieszParticleField α Z j) =
      ((1 : ℝ), vlasovField α f s (Z i), vlasovField α f s (Z j)) +
      (((0 : ℝ)), ((0 : Pos), Δi), ((0 : Pos), Δj)) := by
    ext i' <;> simp [Δi, Δj, deltaField, vlasovField, rieszParticleField, position, velocity, configVelocity]
  have hbase_eval : fderiv ℝ (pairP3 p) (s, Z i, Z j)
      ((1 : ℝ), rieszParticleField α Z i, rieszParticleField α Z j) =
      F + g Δi + gtilde Δj := by
    rw [hTbase, map_add]
    have h0 : fderiv ℝ (pairP3 p) (s, Z i, Z j)
        ((1 : ℝ), vlasovField α f s (Z i), vlasovField α f s (Z j)) = F := rfl
    rw [h0, fderiv_pairP3_phaseDiff p hp0 (0 : Pos) Δi Δj]
    simp only [map_zero, zero_add]
    ring
  rw [hDNplus, hDNp, hplus_eval, hbase_eval]
  have hsub1 : (gPlus - g) Δi = gPlus Δi - g Δi := rfl
  have hsub2 : (gtildePlus - gtilde) Δj = gtildePlus Δj - gtilde Δj := rfl
  rw [hsub1, hsub2]
  ring

end RieszChaos.N1
