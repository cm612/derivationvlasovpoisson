module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.ParticleFlow

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval

namespace RieszChaos.N1

open RieszChaos

/-! ## Velocity shift and the two transport fields -/

/-- Translate the velocity of a phase point by a vector `u` (the `+` operation
of TeX 1054: evaluation at `v_i + t`). -/
def velShift (z : Phase) (u : Pos) : Phase :=
  (position z, velocity z + u)

@[simp] lemma position_velShift (z : Phase) (u : Pos) :
    position (velShift z u) = position z := rfl

@[simp] lemma velocity_velShift (z : Phase) (u : Pos) :
    velocity (velShift z u) = velocity z + u := rfl

/-- The independent-product Vlasov vector field on `N`-particle configurations. -/
noncomputable def vlasovConfigField {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ)
    (s : ℝ) (Z : Config N) : Config N :=
  fun r => vlasovField α f s (Z r)

/-- The force defect `Δ_r = 𝔞_r - E_s(x_r)` of TeX 372. -/
noncomputable def deltaField {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ)
    (s : ℝ) (Z : Config N) (r : Fin N) : Pos :=
  rieszAcceleration α Z r - rieszField α f s (position (Z r))

lemma configPosition_update_velShift {N : ℕ} (Z : Config N)
    (i : Fin N) (u : Pos) (r : Fin N) :
    configPosition (Function.update Z i (velShift (Z i) u)) r =
      configPosition Z r := by
  by_cases h : r = i
  · subst h
    simp [velShift, configPosition, position, Function.update]
  · simp [configPosition, Function.update, h]

/-- The acceleration depends only on positions, hence is unchanged by a
velocity shift of one particle. -/
lemma rieszAcceleration_update_velocity {N : ℕ} (α : ℝ) (Z : Config N)
    (i : Fin N) (u : Pos) :
    rieszAcceleration α (Function.update Z i (velShift (Z i) u)) =
      rieszAcceleration α Z := by
  funext r
  unfold rieszAcceleration
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [configPosition_update_velShift, configPosition_update_velShift]

/-- Difference of the Newton and independent-product fields is the pure
velocity kick `(0, Δ_r)` at each particle. -/
lemma rieszParticleField_sub_vlasovConfigField {N : ℕ} {α : ℝ}
    {f : ℝ → Phase → ℝ} (s : ℝ) (Z : Config N) :
    rieszParticleField α Z - vlasovConfigField α f s Z =
      fun r : Fin N => ((0 : Pos), deltaField α f s Z r) := by
  funext r
  unfold rieszParticleField vlasovConfigField vlasovField deltaField
  ext i <;> simp [configVelocity]

/-! ## Impulse, average, translation, and the retained term -/

/-- The impulse `A = ∫_0^L (1 - u/L) R_{ik}(u) du` along the independent
characteristics issued at time `s` from `Z` (TeX 1051). -/
noncomputable def impulseA {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (R : ℝ → Phase → Phase → Pos) (L : ℝ) (i k : Fin N) (s : ℝ)
    (Z : Config N) : Pos :=
  ∫ u in (0 : ℝ)..L,
    (1 - u / L) • R (s + u) (Φ (s + u) s (Z i)) (Φ (s + u) s (Z k))

/-- The average `U = L⁻¹ ∫_0^L R_{ik}(u) du` along the independent
characteristics (TeX 1052). -/
noncomputable def impulseU {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (R : ℝ → Phase → Phase → Pos) (L : ℝ) (i k : Fin N) (s : ℝ)
    (Z : Config N) : Pos :=
  L⁻¹ • ∫ u in (0 : ℝ)..L,
    R (s + u) (Φ (s + u) s (Z i)) (Φ (s + u) s (Z k))

/-- The velocity translation `t = A / N` (TeX 1052). -/
noncomputable def shiftT {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (R : ℝ → Phase → Phase → Pos) (L : ℝ) (i k : Fin N) (s : ℝ)
    (Z : Config N) : Pos :=
  (N : ℝ)⁻¹ • impulseA Φ R L i k s Z

/-- The pair kernel `p_{ij}(s,Z) = p(s, z_i, z_j)` pulled back to
configurations. -/
noncomputable def pairObservable {N : ℕ} (p : ℝ → Phase → Phase → ℝ)
    (i j : Fin N) (s : ℝ) (Z : Config N) : ℝ :=
  p s (Z i) (Z j)

/-- The shifted pair kernel `p^+_{ij}(s,Z) = p(s, z_i + (0,t), z_j)`
(TeX 1054-1056). -/
noncomputable def shiftedPairObservable {N : ℕ}
    (Φ : ℝ → ℝ → Phase → Phase) (p : ℝ → Phase → Phase → ℝ)
    (R : ℝ → Phase → Phase → Pos) (L : ℝ) (i j k : Fin N) (s : ℝ)
    (Z : Config N) : ℝ :=
  p s (velShift (Z i) (shiftT Φ R L i k s Z)) (Z j)

/-- The annular kernel `R_{ik}(s,Z) = R(s, z_i, z_k)`. -/
noncomputable def retainedR {N : ℕ} (R : ℝ → Phase → Phase → Pos)
    (i k : Fin N) (s : ℝ) (Z : Config N) : Pos :=
  R s (Z i) (Z k)

/-! ## Transport derivatives along the two flows -/

/-- Transport derivative `D_N` along the Newton flow of a scalar observable. -/
noncomputable def DN {N : ℕ} (S : ℝ → Config N → Config N)
    (F : ℝ → Config N → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  deriv (fun τ : ℝ => F (s + τ) (S τ Z)) 0

/-- Transport derivative `D_N` along the Newton flow of a `Pos`-valued
observable. -/
noncomputable def DNP {N : ℕ} (S : ℝ → Config N → Config N)
    (F : ℝ → Config N → Pos) (s : ℝ) (Z : Config N) : Pos :=
  deriv (fun τ : ℝ => F (s + τ) (S τ Z)) 0

/-- Transport derivative `D_0` along `N` independent Vlasov characteristics -/
noncomputable def D0 {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (F : ℝ → Config N → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  deriv (fun τ : ℝ => F (s + τ) (fun r => Φ (s + τ) s (Z r))) 0

/-- Transport derivative `D_0` along independent characteristics for a
`Pos`-valued observable. -/
noncomputable def D0P {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase)
    (F : ℝ → Config N → Pos) (s : ℝ) (Z : Config N) : Pos :=
  deriv (fun τ : ℝ => F (s + τ) (fun r => Φ (s + τ) s (Z r))) 0

/-- The pair-kernel family with time parameter, as a function on
`ℝ × Phase × Phase`. -/
noncomputable def pairP3 (p : ℝ → Phase → Phase → ℝ) :
    ℝ × Phase × Phase → ℝ :=
  fun q => p q.1 q.2.1 q.2.2

/-- `F = D_0 p = \bar b_r - b_{s,r}` as a function of the two phase slots:
the derivative of `p` along the Vlasov field of `f` at time `s`. -/
noncomputable def D0Kernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (p : ℝ → Phase → Phase → ℝ) (s : ℝ) (w w' : Phase) : ℝ :=
  fderiv ℝ (pairP3 p) (s, w, w')
    (1, vlasovField α f s w, vlasovField α f s w')

/-! ## Partial derivatives of a pair kernel at fixed time -/

/-- First-variable position derivative `∇_{x_i} p` at `(s,w,w')`. -/
noncomputable def firstPosDeriv (p : ℝ → Phase → Phase → ℝ) (s : ℝ)
    (w w' : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ (fun z : Phase => p s z w') w).comp
    (ContinuousLinearMap.inl ℝ Pos Pos)

/-- First-variable velocity derivative `g = ∂_i p` at `(s,w,w')`. -/
noncomputable def firstVelDeriv (p : ℝ → Phase → Phase → ℝ) (s : ℝ)
    (w w' : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ (fun z : Phase => p s z w') w).comp
    (ContinuousLinearMap.inr ℝ Pos Pos)

/-- Second-variable velocity derivative `g̃ = ∂_j p` at `(s,w,w')`. -/
noncomputable def secondVelDeriv (p : ℝ → Phase → Phase → ℝ) (s : ℝ)
    (w w' : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ (fun z : Phase => p s w z) w').comp
    (ContinuousLinearMap.inr ℝ Pos Pos)

end RieszChaos.N1
