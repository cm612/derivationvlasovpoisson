module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.M3.Advected
public import RieszChaos.ProofsB.Mid.MidPhysicalComplement
public import RieszChaos.ProofsB.Mid.MidShiftedResidualActualMeas

/-! # The centred shell kernel of a mixture trial with a general symbol

For the score of the sampling law the centred kernel is `shellSymmetrisedKernel`. For a general
symbol the velocity mean does not vanish, and the centring produces in addition the field term
`cut_mix_G`. The correctors `P`, `Z`, `W` are those of `Mid/MidPhysicalData` with this kernel. -/

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set MeasureTheory Finset
open scoped InnerProductSpace

/-- `⟪a(z), K_r(x - y) - E_r(x)⟫`: the linearised shell kernel with the symbol of the trial. -/
noncomputable def cut_mix_lin (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) (z w : Phase) : ℝ :=
  ⟪D.a N t z, shellRieszKernel D.α D.χ r (position z - position w) -
    shellRieszField D.α D.χ r (D.F N) t (position z)⟫_ℝ

/-- `∫ ⟪a(w), K_r(y - x)⟫ F(w) dw`. It vanishes if `a` is the score of the law. -/
noncomputable def cut_mix_G (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) (x : Pos) : ℝ :=
  ∫ w : Phase, ⟪D.a N t w, shellRieszKernel D.α D.χ r (position w - x)⟫_ℝ
    ∂vlasovMeasure (D.F N) t

/-- `∫ ⟪a, E_r⟫ F`. -/
noncomputable def cut_mix_c (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∫ w : Phase, ⟪D.a N t w, shellRieszField D.α D.χ r (D.F N) t (position w)⟫_ℝ
    ∂vlasovMeasure (D.F N) t

/-- The separately centred symmetric shell kernel of the trial. -/
noncomputable def cut_mix_q (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) (z w : Phase) : ℝ :=
  (cut_mix_lin D r N t z w + cut_mix_lin D r N t w z) -
    (cut_mix_G D r N t (position z) + cut_mix_G D r N t (position w)) + 2 * cut_mix_c D r N t

/-- The triangular primitive of the shell kernel along the Vlasov flow. -/
noncomputable def cut_mix_p (D : CutTrial) (h r : ℝ) (N : ℕ) : ℝ → Phase → Phase → ℝ :=
  micTriKernel D.T h (cut_mix_q D r N) D.flow.Φ

/-- `∫_0^h` of the transported shell kernel. -/
noncomputable def cut_mix_hint (D : CutTrial) (h r : ℝ) (N : ℕ) (s : ℝ) (z w : Phase) : ℝ :=
  ∫ u in (0 : ℝ)..h, cut_mix_q D r N (micClamp D.T (s + u))
    (D.flow.Φ (micClamp D.T (s + u)) s z) (D.flow.Φ (micClamp D.T (s + u)) s w)

/-- The transported shell kernel. -/
noncomputable def cut_mix_adv (D : CutTrial) (r : ℝ) (N : ℕ) (s u : ℝ) (i j : Phase) : ℝ :=
  cut_mix_q D r N (micClamp D.T (s + u))
    (D.flow.Φ (micClamp D.T (s + u)) s i) (D.flow.Φ (micClamp D.T (s + u)) s j)

/-- The velocity jets of the transported kernel. -/
def cut_mix_velocity_bound (D : CutTrial) (N : ℕ) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ s ∈ Icc (0 : ℝ) D.T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y : Pos,
    let F := fun v : Pos × Pos => cut_mix_adv D r N s u (x,v.1) (y,v.2)
    ContDiff ℝ 3 F ∧ ∀ k ≤ 3, ∀ q, ‖iteratedFDeriv ℝ k F q‖ ≤
      mthree_major D.α C r D.flow.Φ s (x,q.1) (y,q.2) k u

/-- The correctors of one scale. -/
noncomputable def cut_mix_P {N : ℕ} (D : CutTrial) (sc : MidScales) : ConfigObservable N :=
  mshPClamp D.T (sc.h N) (cut_mix_q D (sc.r N) N) D.flow.Φ

@[inherit_doc cut_mix_P]
noncomputable def cut_mix_Z {N : ℕ} (D : CutTrial) (sc : MidScales) : ConfigObservable N :=
  midRawCorrection (fun t => cut_mix_p D (sc.h N) (sc.r N) N (micClamp D.T t))
    (midAClamped D.α D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) (D.F N) D.flow.Φ)

@[inherit_doc cut_mix_P]
noncomputable def cut_mix_W {N : ℕ} (D : CutTrial) (sc : MidScales) : ℝ → Config N → ℝ :=
  fun s X => -midRetainedTerm (cut_mix_p D (sc.h N) (sc.r N) N s)
    (centredKernel D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s) X

/-- The shifted residual density of one scale. -/
noncomputable def cut_mix_E2Density {N : ℕ} (D : CutTrial) (sc : MidScales)
    (s : ℝ) (X : Config N) : ℝ :=
  let p := cut_mix_p D (sc.h N) (sc.r N) N s
  let A := midAClamped D.α D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) (D.F N) D.flow.Φ s
  let F := micTriDrift D.T (sc.h N) (cut_mix_q D (sc.r N) N) D.flow.Φ s
  let U (i k : Phase) := (sc.L N)⁻¹ • n2LU D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s
    D.flow.Φ i k
  let R := centredKernel D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s
  (N:ℝ)⁻¹ * midTripleSum (midShiftedResidualDensity D.α (D.F N) s p A F U R X)

/-- The eleven parts of the shifted residual. -/
noncomputable def cut_mix_E2Part {N : ℕ} (D : CutTrial) (sc : MidScales)
    (s : ℝ) (m : Fin 11) (X : Config N) : ℝ :=
  let p := cut_mix_p D (sc.h N) (sc.r N) N s
  let A := n2A D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ
  let F := micTriDrift D.T (sc.h N) (cut_mix_q D (sc.r N) N) D.flow.Φ s
  let U (i k : Phase) := (sc.L N)⁻¹ • n2LU D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s
    D.flow.Φ i k
  (N:ℝ)⁻¹ * midTripleSum (fun i j k => midShiftedDensityParts D.α (sc.c N) (sc.B N) (sc.nu N) D.χ
    (D.F N) s p A F U X i j k m)

/-- The complementary forces inside and outside the radius `e`. -/
noncomputable def cut_mix_ComplementInner {N : ℕ} (D : CutTrial) (sc : MidScales)
    (s : ℝ) (sourceJ : Bool) (X : Config N) : ℝ :=
  let p := cut_mix_p D (sc.h N) (sc.r N) N s
  let G (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ
  let I := midInnerForce D.α (sc.e N) (vlasovMeasure (D.F N) s)
  ((N:ℝ)^2)⁻¹ * midTripleSum (fun i j m => ∑ k ∈ Finset.univ \ {i,j,m},
    ⟪G ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j) - G (X i) (X j),
      I (if sourceJ then X j else X i) (X m)⟫_ℝ)

@[inherit_doc cut_mix_ComplementInner]
noncomputable def cut_mix_ComplementOuter {N : ℕ} (D : CutTrial) (sc : MidScales)
    (s : ℝ) (sourceJ : Bool) (X : Config N) : ℝ :=
  let p := cut_mix_p D (sc.h N) (sc.r N) N s
  let G (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ
  let O := midOuterForce D.α (sc.e N) (vlasovMeasure (D.F N) s)
  ((N:ℝ)^2)⁻¹ * (∑ q : Fin 4 → Fin N,
    beTuple (fun z => midOuterKernel N A G O sourceJ (z 0) (z 1) (z 2) (z 3)) q X)

theorem cut_mix_q_symm (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) (z w : Phase) :
    cut_mix_q D r N t z w = cut_mix_q D r N t w z := by
  unfold cut_mix_q
  ring

/-- Below the Coulomb exponent the symbol of a mixture trial is the score of its law. -/
theorem cut_mix_symbol_score {D : CutTrial} (ha : cut_mix_symbol D) (hα : D.α < 2) :
    ∀ N, D.a N = velocityScore (D.F N) :=
  ha.resolve_right fun h => hα.ne h.1

/-- Pointwise agreement with the kernel of the score, once the field terms are known to vanish. -/
theorem cut_mix_q_eq_of_zero (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ)
    (ha : D.a N = velocityScore (D.F N)) (hG : ∀ x, cut_mix_G D r N t x = 0)
    (hc : cut_mix_c D r N t = 0) :
    cut_mix_q D r N t = bKernel (shellLinearisedKernel D.α D.χ r (D.F N)) t := by
  funext z w
  change _ = shellLinearisedKernel D.α D.χ r (D.F N) t z w +
    shellLinearisedKernel D.α D.χ r (D.F N) t w z
  unfold cut_mix_q cut_mix_lin shellLinearisedKernel
  rw [hG, hG, hc, ha]
  ring

end RieszChaos.ProofsB
