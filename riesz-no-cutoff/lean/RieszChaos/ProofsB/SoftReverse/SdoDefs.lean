module

public import RieszChaos.ProofsB.ECM1WeakChainBase
public import RieszChaos.Setting.Linearised
public import RieszChaos.Soft.Setup
public import RieszChaos.Infra.TraceLog

/-! # Abstract kernel hypotheses and the operator record for a general kernel `W` (prefix `sdo_`)

`SdoKer C' d T μ W`: the properties of the kernel `W s z z'` used in this block (all with one constant `C'`).
`SdyOps C' d T μ W`: the operator data built from `W`: the Hilbert-space operators `Tt s`, the propagator `U t s`, the
two-point kernel `P s t` with its operator `P_R U s t`, and the spectral resolution of `A_t_R U t`.
Constants depend only on `C'` (`sdo_ops` will produce `C''`). Design: `harness/PLAN-SOFT-DYN.md`. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.M6

/-- Properties of the kernel `W s z z'` (one constant `C'`, one scale `d`, horizon `T`). -/
structure SdoKer (C' d T : ℝ) (μ : Measure Phase) (W : ℝ → Phase → Phase → ℝ) : Prop where
  C'_one : 1 ≤ C'
  d_pos : 0 < d
  d_le : d ≤ 1
  T_pos : 0 < T
  T_le : T ≤ 1
  wk : WKernel μ (fun r z z' => W (RieszChaos.Proofs.kpProj 0 T r) z z')
  sup : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase, |W s z z'| ≤ C' / d ^ 2
  row : ∀ s ∈ softTimeInterval T, ∀ z : Phase, ∫ z', |W s z z'| ∂μ ≤ C'
  col : ∀ s ∈ softTimeInterval T, ∀ z' : Phase, ∫ z, |W s z z'| ∂μ ≤ C'
  time : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
    |∫ u in s..t, (W u z z' + W u z' z)| ≤ C' / d

/-- The operator data built from a kernel `W` (data, not a proposition). -/
structure SdyOps (C' d T : ℝ) (μ : Measure Phase) (W : ℝ → Phase → Phase → ℝ) where
  /-- the generator `T_s` on `L²(μ)` -/
  Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  /-- the propagator `U_{t,s}` -/
  U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  /-- the two-point kernel `P_{s,t}` -/
  P : ℝ → ℝ → Phase → Phase → ℝ
  T_rep : ∀ s ∈ softTimeInterval T, RepresentsIntegralOperator (W s) (Tt s)
  T_cont : ContinuousOn Tt (softTimeInterval T)
  T_norm : ∀ s ∈ softTimeInterval T, ‖Tt s‖ ≤ C'
  prop : IsLinearisedPropagator (softTimeInterval T) W Tt U
  U_norm : ∀ t ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, ‖U t s‖ ≤ C'
  U_sub : ∀ t ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, ‖U t s - 1‖ ≤ C' * |t - s|
  U_cont : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2)
    (softTimeInterval T ×ˢ softTimeInterval T)
  P_rep : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T,
    RepresentsIntegralOperator (P s t) (P_R U s t)
  P_symm : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
    P s t z z' = P s t z' z
  P_centred : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, IsSeparatelyCentredKernel μ (P s t)
  P_cont : ContinuousOn
    (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
    ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (Set.univ : Set (Phase × Phase)))
  P_C1 : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T,
    ContDiff ℝ 1 (fun p : Phase × Phase => P s t p.1 p.2)
  P_diag : ∀ t ∈ softTimeInterval T, ∀ z z' : Phase, P t t z z' = 0
  P_volterra : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
    P s t z z' = ∫ u in s..t, ((W u z z' + W u z' z)
      - ∫ w, (W u w z * P u t w z' + P u t z w * W u w z') ∂μ)
  P_sup : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
    |P s t z z'| ≤ C' / d
  P_sup' : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
    |P s t z z'| ≤ C' * |t - s| / d ^ 2
  P_op : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ‖P_R U s t‖ ≤ C' * |t - s|
  spectral : ∀ t ∈ softTimeInterval T, HasSpectralResolution (A_t_R U t)

end RieszChaos.ProofsB
