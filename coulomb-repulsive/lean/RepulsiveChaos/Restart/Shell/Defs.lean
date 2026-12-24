module
public import RepulsiveChaos.Restart.Shell.Base
public import RepulsiveChaos.Likelihood.Average
public import RepulsiveChaos.Likelihood.ProductTestProof

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Standing data of the shell lemmas (a blueprint abbreviation, unfold it). -/
structure ShellSetting (δ σ T pad Cdata cdata Csh : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (sh : RestartShell) : Prop where
  two_le : 2 ≤ N
  data : RepulsiveData T pad Cdata cdata f
  flow : TransportsReference T pad f φ
  time : t ∈ Icc 0 T
  valid : sh.Valid δ σ N Csh

/-- Output of RD1: the dyadic radii `2^j ε`, `0 ≤ j ≤ M`, with `2^M ε = 2R`, `ε ∈ [N^{-5}, 2N^{-5})` and the core radius in
`[2^m ε, 2^{m+1} ε)`. -/
structure DyadicData (δ : ℝ) (N M m : ℕ) (ε : ℝ) : Prop where
  m_pos : 1 ≤ m
  gap : m + 2 ≤ M
  eps_pos : 0 < ε
  eps_low : (N:ℝ)^(-5:ℝ) ≤ ε
  eps_high : ε < 2*(N:ℝ)^(-5:ℝ)
  top : (2:ℝ)^M * ε = 2*radiusR δ N
  core_low : (2:ℝ)^m*ε ≤ coreRadius δ N
  core_high : coreRadius δ N < (2:ℝ)^(m+1)*ε

/-- The `j`-th dyadic piece of `nearForce`: `pcW j · χ(|x|/R) · coreForce`. -/
noncomputable def nearPiece (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (ε : ℝ) (j : ℕ) : Pos → Pos :=
  pcPiece χ ε (fun x => χ (‖x‖/radiusR δ N)) (coreForce (coreRadius δ N) σ) j

end RepulsiveChaos
