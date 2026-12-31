module
public import RieszChaos.ProofsB.Cut.NineSymbol
public import RieszChaos.ProofsB.Cut.SymbolTrial
public import RieszChaos.ProofsB.Cut.MixShiftPart

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter RieszChaos.N2
open scoped ENNReal

/-- The sampling law is fixed. Only the spatial and velocity cutoff of the
symbol varies with N. -/
structure cut_sym_data (D : CutTrial) (R : ℕ → ℝ) : Prop where
  alpha : D.α = 2
  base : BaseProfile 2 D.T D.g
  poly : UniformPolynomialLogDerivativeBounds D.T D.g
  law : ∀ N, D.F N = D.g
  symb : UniformPolynomialSymbolBounds D.T (D.a 0)
  slow : cut_symbol_slow D.T (D.a 0) D.χ R

noncomputable def cut_sym_Q (D : CutTrial) (R : ℕ → ℝ) (N : ℕ) (r : ℝ) :=
  cut_mid_Q D.T D.g (mthree_truncated_symbol D.χ (R N) (D.a 0)) D.χ r

noncomputable def cut_sym_p (D : CutTrial) (R : ℕ → ℝ) (N : ℕ) (r h s : ℝ) :=
  micTriKernel D.T h (cut_sym_Q D R N r) D.flow.Φ s

noncomputable def cut_sym_part (D : CutTrial) (R : ℕ → ℝ) {N : ℕ}
    (sc : MidScales) (s : ℝ) (m : Fin 11) (X : Config N) : ℝ :=
  let p := cut_sym_p D R N (sc.r N) (sc.h N) s
  let A := n2A 2 D.g D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ
  let F := micTriDrift D.T (sc.h N) (cut_sym_Q D R N (sc.r N)) D.flow.Φ s
  let U (i k : Phase) := (sc.L N)⁻¹ • n2LU 2 D.g D.χ (sc.B N) (sc.c N) (sc.nu N)
    (sc.L N) s D.flow.Φ i k
  (N:ℝ)⁻¹ * midTripleSum (fun i j k =>
    midShiftedDensityParts 2 (sc.c N) (sc.B N) (sc.nu N) D.χ D.g s p A F U X i j k m)

def cut_sym_shift_part (D : CutTrial) (R : ℕ → ℝ) (m : Fin 11) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
    let V := cut_sym_part D R (N:=N) (expScalesCoulomb z) s m
    Measurable V ∧ (∫⁻ X, ENNReal.ofReal |V X| ∂productLaw D.g s N) ≤
      ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (expScalesCoulomb z) N|)

theorem cut_sym_data.frame {D : CutTrial} {R : ℕ → ℝ} (h : cut_sym_data D R) :
    IsVlasovFrame 2 D.T D.g D.flow.Φ := by
  exact (congrArg (fun α => IsVlasovFrame α D.T D.g D.flow.Φ) h.alpha).mp D.frame

end RieszChaos.ProofsB
