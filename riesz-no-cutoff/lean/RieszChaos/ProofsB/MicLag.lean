module

public import RieszChaos.Estimates.MicroDefs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Transport derivative of a pair average along the Newton flow (`eq:lag`, M4)

For a time-dependent two-point kernel `p r z z'` which is `C¹` jointly in `(r, z, z')` on
`[0,T+1] × Phase × Phase`, and a collision-free configuration `Z`, the space-time transport
derivative of the pair statistic `W ↦ pairKernelAverage (p r) W` along the Newton flow `S`
splits into three parts:

* the free part `pairKernelAverage (micFreeDerivative α T f p s) Z`, the derivative of `p`
  along independent Vlasov characteristics (`∂_s + v·∇_x + E_s(x)·∇_v` in both variables);
* the force part `N⁻¹ ∑_{i<j} (∇_{v_i} p(z_i,z_j)·Δ_i + ∇_{v_j} p(z_i,z_j)·Δ_j)` with
  `Δ_i = 𝔞_i - E_s(x_i)` (TeX 376–378, `eq:lag`).

The proof differentiates each summand `p t (S_{t-s}Z)_i (S_{t-s}Z)_j` by the chain rule and
splits the characteristic velocity `(v_i, 𝔞_i) = (v_i, E_s(x_i)) + (0, Δ_i)` by linearity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The closed set `[0,T+1] × Phase × Phase` on which the kernel family is `C¹`. -/
def micSet (T : ℝ) : Set (ℝ × Phase × Phase) :=
  profileTimeInterval T ×ˢ (Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)

/-- The free (independent Vlasov characteristic) transport derivative of a time-dependent
two-point kernel `p`: the derivative of `(r, z, z') ↦ p r z z'` in the direction
`(1, V_s z, V_s z')`, where `V_s(z) = (v, E_s(x))` is the Vlasov field (TeX 168–178). -/
noncomputable def micFreeDerivative (α T : ℝ) (f : ℝ → Phase → ℝ)
    (p : ℝ → Phase → Phase → ℝ) (s : ℝ) (z z' : Phase) : ℝ :=
  fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, z, z')
    (1, vlasovField α f s z, vlasovField α f s z')

/-- The velocity-force contribution of the pair `(i,j)` to `eq:lag`:
`∇_{v_i} p(z_i,z_j)·Δ_i + ∇_{v_j} p(z_i,z_j)·Δ_j`, with `Δ_i = 𝔞_i - E_s(x_i)`. -/
noncomputable def micForcePair {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ)
    (p : ℝ → Phase → Phase → ℝ) (s : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  fderiv ℝ (fun y : Phase => p s y (Z j)) (Z i)
      (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))) +
    fderiv ℝ (fun y : Phase => p s (Z i) y) (Z j)
      (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))

/-- The flow `t ↦ S_{t-s} Z` has derivative `rieszParticleField α Z` at `t = s`. -/
lemma mic_flow_hasDerivAt {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {s : ℝ} {Z : Config N} (hZ : IsCollisionFree Z) :
    HasDerivAt (fun t : ℝ => S (t - s) Z) (rieszParticleField α Z) s := by
  have h0 : HasDerivAt (fun u : ℝ => S u Z) (rieszParticleField α Z) 0 := by
    have h := hS.deriv 0 Z hZ
    rwa [hS.zero Z] at h
  have h2 : HasDerivAt (fun u : ℝ => S u Z) (rieszParticleField α Z) (s - s) := by
    rw [sub_self]; exact h0
  have h3 := HasDerivAt.comp_sub_const s s h2
  simpa using h3

/-- Splitting of the Newton velocity field into the Vlasov field and the force defect
`Δ_i = 𝔞_i - E_s(x_i)`. -/
lemma mic_particleField_split {α : ℝ} {N : ℕ} (f : ℝ → Phase → ℝ) (s : ℝ) (Z : Config N)
    (i : Fin N) :
    rieszParticleField α Z i = vlasovField α f s (Z i) +
      (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))) := by
  refine Prod.ext ?_ ?_
  · simp [rieszParticleField, vlasovField, configVelocity, velocity]
  · simp [rieszParticleField, vlasovField, position]

/-- Derivative of one summand `t ↦ p t (S_{t-s}Z)_i (S_{t-s}Z)_j` at `t = s`. -/
lemma mic_pair_hasDerivWithinAt {α T : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (p : ℝ → Phase → Phase → ℝ)
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z)
    (i j : Fin N) :
    HasDerivWithinAt (fun t : ℝ => p t (S (t - s) Z i) (S (t - s) Z j))
      (fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, Z i, Z j)
        (1, rieszParticleField α Z i, rieszParticleField α Z j))
      (profileTimeInterval T) s := by
  have hmem : (s, Z i, Z j) ∈ micSet T := ⟨hs, Set.mem_univ _, Set.mem_univ _⟩
  have hD := ((hp.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun t : ℝ => ((t, S (t - s) Z i, S (t - s) Z j) : ℝ × Phase × Phase))
      (1, rieszParticleField α Z i, rieszParticleField α Z j) (profileTimeInterval T) s := by
    have hf := mic_flow_hasDerivAt hS hZ (α := α) (s := s)
    have hi := (hasDerivAt_pi.mp hf) i
    have hj := (hasDerivAt_pi.mp hf) j
    exact ((hasDerivAt_id' s).prodMk (hi.prodMk hj)).hasDerivWithinAt
  have hfs : ((s, S (s - s) Z i, S (s - s) Z j) : ℝ × Phase × Phase) = (s, Z i, Z j) := by
    rw [sub_self, hS.zero]
  have hD2 : HasFDerivWithinAt (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2)
      (fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, Z i, Z j))
      (micSet T) (s, S (s - s) Z i, S (s - s) Z j) := by
    rw [hfs]; exact hD
  have hmaps : MapsTo (fun t : ℝ => ((t, S (t - s) Z i, S (t - s) Z j) : ℝ × Phase × Phase))
      (profileTimeInterval T) (micSet T) :=
    fun t ht => ⟨ht, Set.mem_univ _, Set.mem_univ _⟩
  exact hD2.comp_hasDerivWithinAt s hc hmaps

/-- Left slice derivative: the velocity derivative in the first variable. -/
lemma mic_slice_left {T : ℝ} {N : ℕ}
    (p : ℝ → Phase → Phase → ℝ)
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (Z : Config N) (i j : Fin N) (w : Phase) :
    fderiv ℝ (fun y : Phase => p s y (Z j)) (Z i) w =
      fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, Z i, Z j)
        ((0 : ℝ), w, (0 : Phase)) := by
  have hmem : (s, Z i, Z j) ∈ micSet T := ⟨hs, Set.mem_univ _, Set.mem_univ _⟩
  have hD := ((hp.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
  have hc := (hasFDerivAt_const (𝕜 := ℝ) s (Z i)).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) (Z i)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (Z j) (Z i)))
  have hcomp := hD.comp (Z i) (hc.hasFDerivWithinAt (s := Set.univ))
    (fun y _ => (⟨hs, Set.mem_univ _, Set.mem_univ _⟩ : (s, y, Z j) ∈ micSet T))
  have hcomp' := hasFDerivWithinAt_univ.mp hcomp
  have hfun : (fun y : Phase => p s y (Z j)) =
      (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) ∘ (fun y : Phase => (s, y, Z j)) := rfl
  have h := congrArg (fun L => L w) hcomp'.fderiv
  rw [hfun]
  simpa using h

/-- Right slice derivative: the velocity derivative in the second variable. -/
lemma mic_slice_right {T : ℝ} {N : ℕ}
    (p : ℝ → Phase → Phase → ℝ)
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (Z : Config N) (i j : Fin N) (w : Phase) :
    fderiv ℝ (fun y : Phase => p s (Z i) y) (Z j) w =
      fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, Z i, Z j)
        ((0 : ℝ), (0 : Phase), w) := by
  have hmem : (s, Z i, Z j) ∈ micSet T := ⟨hs, Set.mem_univ _, Set.mem_univ _⟩
  have hD := ((hp.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
  have hc := (hasFDerivAt_const (𝕜 := ℝ) s (Z j)).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) (Z i) (Z j)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (Z j)))
  have hcomp := hD.comp (Z j) (hc.hasFDerivWithinAt (s := Set.univ))
    (fun y _ => (⟨hs, Set.mem_univ _, Set.mem_univ _⟩ : (s, Z i, y) ∈ micSet T))
  have hcomp' := hasFDerivWithinAt_univ.mp hcomp
  have hfun : (fun y : Phase => p s (Z i) y) =
      (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) ∘ (fun y : Phase => (s, Z i, y)) := rfl
  have h := congrArg (fun L => L w) hcomp'.fderiv
  rw [hfun]
  simpa using h

/-- The pair statistic of `p` along the flow has the summed derivative. -/
lemma mic_pairSum_hasDerivWithinAt {α T : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (p : ℝ → Phase → Phase → ℝ)
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z) :
    HasDerivWithinAt (fun t : ℝ => pairKernelAverage (p t) (S (t - s) Z))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then
        fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, Z i, Z j)
          (1, rieszParticleField α Z i, rieszParticleField α Z j) else 0))
      (profileTimeInterval T) s := by
  unfold pairKernelAverage
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  by_cases hij : i < j
  · simp only [hij, if_true]
    exact mic_pair_hasDerivWithinAt hS p hp hs hZ i j
  · simp only [hij, if_false]
    exact hasDerivWithinAt_const _ _ _

/-- M4, `eq:lag`: the transport derivative of the pair statistic of a `C¹` kernel family along
the Newton flow at a collision-free configuration. -/
theorem mic_lag_transport {α T : ℝ} {f : ℝ → Phase → ℝ} (hT : 0 < T) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (p : ℝ → Phase → Phase → ℝ)
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z) :
    particleTransportDerivative T S (fun r W => pairKernelAverage (p r) W) s Z =
      pairKernelAverage (micFreeDerivative α T f p s) Z +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then micForcePair α f p s Z i j else 0) := by
  have hder := (mic_pairSum_hasDerivWithinAt hS p hp hs hZ).derivWithin
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1) s hs)
  have hpt : ∀ i j : Fin N,
      fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, Z i, Z j)
        (1, rieszParticleField α Z i, rieszParticleField α Z j) =
      micFreeDerivative α T f p s (Z i) (Z j) + micForcePair α f p s Z i j := by
    intro i j
    rw [mic_particleField_split f s Z i, mic_particleField_split f s Z j]
    unfold micFreeDerivative micForcePair
    rw [mic_slice_left p hp hs Z i j (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))),
      mic_slice_right p hp hs Z i j (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))]
    have hvec : ((1 : ℝ), vlasovField α f s (Z i) +
          (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))),
          vlasovField α f s (Z j) +
          (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))) =
        (1, vlasovField α f s (Z i), vlasovField α f s (Z j)) +
          ((0 : ℝ), (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))),
            (0 : Phase)) +
          ((0 : ℝ), (0 : Phase),
            (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    rw [hvec]
    rw [map_add, map_add]
    ring
  have hfun : particleTransportDerivative T S (fun r W => pairKernelAverage (p r) W) s Z =
      derivWithin (fun t : ℝ => pairKernelAverage (p t) (S (t - s) Z)) (profileTimeInterval T) s :=
    rfl
  rw [hfun, hder]
  have hterm : ∀ i j : Fin N, (if i < j then
      fderivWithin ℝ (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T) (s, Z i, Z j)
        (1, rieszParticleField α Z i, rieszParticleField α Z j) else 0) =
      (if i < j then micFreeDerivative α T f p s (Z i) (Z j) else 0) +
        (if i < j then micForcePair α f p s Z i j else 0) := by
    intro i j
    by_cases hij : i < j
    · rw [if_pos hij, if_pos hij, if_pos hij]; exact hpt i j
    · simp only [hij, if_false, add_zero]
  simp only [hterm, Finset.sum_add_distrib, mul_add]
  rfl

/-- M4, transport differentiability of the pair statistic of a `C¹` kernel family. -/
theorem mic_lag_transportDifferentiable {α T : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (p : ℝ → Phase → Phase → ℝ)
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) (micSet T)) :
    TransportDifferentiable T S (fun r W => pairKernelAverage (p r) W) := by
  intro s hs Z hZ
  exact (mic_pairSum_hasDerivWithinAt hS p hp hs hZ).differentiableWithinAt

end RieszChaos.ProofsB
