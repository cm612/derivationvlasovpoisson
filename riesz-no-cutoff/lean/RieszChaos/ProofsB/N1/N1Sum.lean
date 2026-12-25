module

public import RieszChaos.ProofsB.N1.N1Main

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval BigOperators

namespace RieszChaos.N1

open RieszChaos

/-- Ordered triples of distinct particle labels. -/
noncomputable def distinctTriples (N : ℕ) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)

/-- The bracket on the right-hand side of TeX 1058-1062 for a triple
`q = (i,j,k)`. -/
noncomputable def midBracket {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (S : ℝ → Config N → Config N)
    (p : ℝ → Phase → Phase → ℝ) (R : ℝ → Phase → Phase → Pos) (L : ℝ)
    (s : ℝ) (Z : Config N) (q : Fin N × Fin N × Fin N) : ℝ :=
  let i : Fin N := q.1
  let j : Fin N := q.2.1
  let k : Fin N := q.2.2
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
  Fplus - F - gxPlus t + (N : ℝ)⁻¹ * gPlus (U + (DA - (U - Rik))) +
    (gPlus - g) (Δi - (N : ℝ)⁻¹ • Rik) + (gtildePlus - gtilde) Δj

/-- The full correction `Z = N⁻¹ ∑' (p^+ - p)` of TeX 1055-1056, summed over
ordered triples of distinct labels. -/
noncomputable def correctionZ {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (p : ℝ → Phase → Phase → ℝ) (R : ℝ → Phase → Phase → Pos) (L : ℝ)
    (t' : ℝ) (W : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ q ∈ distinctTriples N,
    (shiftedPairObservable Φ p R L q.1 q.2.1 q.2.2 t' W -
      pairObservable p q.1 q.2.1 t' W)

/-- The full retained term `T = N⁻² ∑' g·R_{ik}` of TeX 1039. -/
noncomputable def retainedTsum {N : ℕ} (p : ℝ → Phase → Phase → ℝ)
    (R : ℝ → Phase → Phase → Pos) (s : ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ ^ 2 * ∑ q ∈ distinctTriples N,
    (firstVelDeriv p s (Z q.1) (Z q.2.1)) (R s (Z q.1) (Z q.2.2))

/-- The derivative of a single translated-pair summand `N⁻¹ (p^+ - p)`
along the Newton flow. -/
private lemma hasDerivAt_singleTerm_curve {N : ℕ} {α : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {S : ℝ → Config N → Config N}
    {R : ℝ → Phase → Phase → Pos} {L : ℝ} {p : ℝ → Phase → Phase → ℝ}
    {i j k : Fin N} {s : ℝ} {Z : Config N}
    (hS : IsRieszParticleFlow α S) (hZ : IsCollisionFree Z)
    (hp0 : DifferentiableAt ℝ (pairP3 p) (s, Z i, Z j))
    (hp_shift : DifferentiableAt ℝ (pairP3 p)
      (s, velShift (Z i) (shiftT Φ R L i k s Z), Z j))
    (hA_diff : DifferentiableAt ℝ
      (fun τ : ℝ => impulseA Φ R L i k (s + τ) (S τ Z)) 0) :
    let DA : Pos := DNP S (fun t' W => impulseA Φ R L i k t' W) s Z
    let wplus : Phase := velShift (Z i) (shiftT Φ R L i k s Z)
    HasDerivAt (fun τ : ℝ => (N : ℝ)⁻¹ *
        (shiftedPairObservable Φ p R L i j k (s + τ) (S τ Z) -
          pairObservable p i j (s + τ) (S τ Z)))
      ((N : ℝ)⁻¹ *
        (fderiv ℝ (pairP3 p) (s, wplus, Z j)
            ((1 : ℝ), (velocity (Z i), rieszAcceleration α Z i + (N : ℝ)⁻¹ • DA),
              rieszParticleField α Z j) -
          fderiv ℝ (pairP3 p) (s, Z i, Z j)
            ((1 : ℝ), rieszParticleField α Z i, rieszParticleField α Z j))) 0 := by
  intro DA wplus
  have hA_has : HasDerivAt (fun τ : ℝ => impulseA Φ R L i k (s + τ) (S τ Z)) DA 0 := by
    have h := hA_diff.hasDerivAt
    simpa [DA, DNP] using h
  have ht_has : HasDerivAt
      (fun τ : ℝ => shiftT Φ R L i k (s + τ) (S τ Z)) ((N : ℝ)⁻¹ • DA) 0 := by
    have h := hA_has.const_smul ((N : ℝ)⁻¹)
    convert h using 1
    · ext τ; rfl
  have hs1 := hasDerivAt_shiftedPairObservable_curve (Φ := Φ) hS hZ hp_shift ht_has
  have hs2 := hasDerivAt_pairObservable_curve (p := p) hS hZ hp0
  have hsub := hs1.sub hs2
  have hmul := hsub.const_mul ((N : ℝ)⁻¹)
  convert hmul using 1

/-- Summed form of the algebra identity for `D_N Z + T` (TeX 1055-1066). -/
theorem mid_algebra_identity_sum {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {S : ℝ → Config N → Config N}
    {R : ℝ → Phase → Phase → Pos} {L : ℝ} {p : ℝ → Phase → Phase → ℝ}
    {s : ℝ} {Z : Config N}
    (hS : IsRieszParticleFlow α S) (hZ : IsCollisionFree Z)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hL : 0 < L) (hs : s ∈ Set.Ioo (0 : ℝ) (T + 1 - L))
    (hcont : ∀ q ∈ distinctTriples N,
      ContinuousOn (fun v : ℝ => R v (Φ v s (Z q.1)) (Φ v s (Z q.2.2)))
        (Set.Icc (s - L - 1) (s + L + 1)))
    (hp0 : ∀ q ∈ distinctTriples N,
      DifferentiableAt ℝ (pairP3 p) (s, Z q.1, Z q.2.1))
    (hp_shift : ∀ q ∈ distinctTriples N,
      DifferentiableAt ℝ (pairP3 p)
        (s, velShift (Z q.1) (shiftT Φ R L q.1 q.2.2 s Z), Z q.2.1))
    (hA_diff : ∀ q ∈ distinctTriples N,
      DifferentiableAt ℝ
        (fun τ : ℝ => impulseA Φ R L q.1 q.2.2 (s + τ) (S τ Z)) 0) :
    DN S (fun t' W => correctionZ Φ p R L t' W) s Z + retainedTsum p R s Z =
      (N : ℝ)⁻¹ * ∑ q ∈ distinctTriples N, midBracket α f Φ S p R L s Z q := by
  classical
  let T3 : Finset (Fin N × Fin N × Fin N) := distinctTriples N
  let curve : (Fin N × Fin N × Fin N) → ℝ → ℝ := fun q τ =>
    (N : ℝ)⁻¹ *
      (shiftedPairObservable Φ p R L q.1 q.2.1 q.2.2 (s + τ) (S τ Z) -
        pairObservable p q.1 q.2.1 (s + τ) (S τ Z))
  let d : (Fin N × Fin N × Fin N) → ℝ := fun q =>
    (N : ℝ)⁻¹ *
      (fderiv ℝ (pairP3 p)
          (s, velShift (Z q.1) (shiftT Φ R L q.1 q.2.2 s Z), Z q.2.1)
          ((1 : ℝ),
            (velocity (Z q.1),
              rieszAcceleration α (Z := Z) q.1 + (N : ℝ)⁻¹ •
                DNP S (fun t' W => impulseA Φ R L q.1 q.2.2 t' W) s Z),
            rieszParticleField α (Z := Z) q.2.1) -
        fderiv ℝ (pairP3 p) (s, Z q.1, Z q.2.1)
          ((1 : ℝ), rieszParticleField α (Z := Z) q.1,
            rieszParticleField α (Z := Z) q.2.1))
  have hcurve : ∀ q ∈ T3, HasDerivAt (curve q) (d q) 0 := by
    intro q hq
    have hq' := hq
    simp only [T3, distinctTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    have hc := hasDerivAt_singleTerm_curve (Φ := Φ) (p := p) (R := R) (L := L)
      (i := q.1) (j := q.2.1) (k := q.2.2) (s := s) (Z := Z)
      hS hZ (hp0 q hq) (hp_shift q hq) (hA_diff q hq)
    dsimp only at hc
    simpa [curve, d] using hc
  have hsum := HasDerivAt.fun_sum hcurve
  have hfun : (fun τ : ℝ => ∑ q ∈ T3, curve q τ) =
      fun τ : ℝ => correctionZ Φ p R L (s + τ) (S τ Z) := by
    funext τ
    simp only [curve, correctionZ, T3, Finset.mul_sum]
  rw [hfun] at hsum
  have hDNsum : DN S (fun t' W => correctionZ Φ p R L t' W) s Z = ∑ q ∈ T3, d q :=
    hsum.deriv
  have htermDN : ∀ q ∈ T3, DN S (fun t' W => (N : ℝ)⁻¹ *
      (shiftedPairObservable Φ p R L q.1 q.2.1 q.2.2 t' W -
        pairObservable p q.1 q.2.1 t' W)) s Z = d q := by
    intro q hq
    have hc := hcurve q hq
    simpa [DN, curve] using hc.deriv
  have hper : ∀ q ∈ T3,
      d q + (N : ℝ)⁻¹ ^ 2 *
          (firstVelDeriv p s (Z q.1) (Z q.2.1)) (R s (Z q.1) (Z q.2.2)) =
        (N : ℝ)⁻¹ * midBracket α f Φ S p R L s Z q := by
    intro q hq
    have hq' := hq
    simp only [T3, distinctTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    have hid := mid_algebra_identity (α := α) (T := T) (f := f) (Φ := Φ) (S := S)
      (R := R) (L := L) (p := p) (i := q.1) (j := q.2.1) (k := q.2.2)
      (s := s) (Z := Z) hS hZ hΦ hL hs (hcont q hq) (hp0 q hq)
      (hp_shift q hq) (hA_diff q hq)
    dsimp only at hid
    rw [htermDN q hq] at hid
    simpa [midBracket, retainedR] using hid
  rw [hDNsum]
  unfold retainedTsum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  exact hper q hq

end RieszChaos.N1
