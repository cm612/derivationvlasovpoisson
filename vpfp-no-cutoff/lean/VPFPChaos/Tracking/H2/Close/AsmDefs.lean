module

public import VPFPChaos.Tracking.H2.Close.StopSys
public import VPFPChaos.Tracking.H2.Close.DynTimeSurv
public import VPFPChaos.Tracking.H2.Identity
public import VPFPChaos.Tracking.H2.Disintegration
public import VPFPChaos.Tracking.X2.X2MeshAdaptedIntegral
public import VPFPChaos.Tracking.X2.X2MeshCondAux

/-!
# H2 closing, assembly: shared definitions

Abbreviations used by the assembly of `trkH2All` (files `Asm*.lean`):
the regularised process `R`, the stopping time `ζ`, the clamped signed rate `cQ`, its
killing integral `A`, and the time derivative `dPsi` of the weighted test given by the
backward PDE (`Lu` is the backward operator applied to `u(s,·)`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- The regularised `n`-particle process `R(p, t)` of the closing argument. -/
noncomputable def trkH2a_R (N n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (p : Config n × Noise n) (t : ℝ≥0) : Config n :=
  trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p t

/-- The stopping time `ζ` of the regularised process (Dynkin `ζ`). -/
noncomputable def trkH2a_zeta (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) :
    Config n × Noise n → ℝ≥0∞ :=
  trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ))

/-- The signed killing rate `c_q(p)`: the rate `trkH2_rate` of the regularised process at
time `q` before `ζ`, with time clamped to `[0, H]` (horizon `H`), and `0` after `ζ`. -/
noncomputable def trkH2a_cQ (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (Gfun : ℝ → Phase → Pos) (α H : ℝ) (q : ℝ≥0) (p : Config n × Noise n) : ℝ :=
  if (q : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
    trkH2_rate φ N E Gfun α (min q H.toNNReal : ℝ≥0)
      (trkH2a_R N n hN0 hn ν hν p (min q H.toNNReal))
  else 0

/-- The killing integral `A_q(p) = ∫_0^q 1_{live} c_u du` of the Dynkin lemma, at real time `q`,
with horizon `H` in the clamp of `cQ`. -/
noncomputable def trkH2a_A (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (Gfun : ℝ → Phase → Pos) (α H q : ℝ) (p : Config n × Noise n) : ℝ :=
  ∫ u in (0 : ℝ)..q, if live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p) u then
    trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α H u.toNNReal p else 0

/-- The backward operator `L u(s,z) = v·∇_x u + E·∇_v u + ν Δ_v u` at `z = (x,v)`. -/
noncomputable def trkH2a_Lu (ν : ℝ) (E : ℝ → Pos → Pos) (u : ℝ → Phase → ℝ)
    (s : ℝ) (z : Phase) : ℝ :=
  inner ℝ z.2 (gradient (fun x => u s (x, z.2)) z.1)
    + inner ℝ (E s z.1) (gradient (fun v => u s (z.1, v)) z.2)
    + ν * Laplacian.laplacian (fun v => u s (z.1, v)) z.2

/-- The time derivative of the weighted test `trkH2_weightedTest`, computed from the PDE:
`Ψ'(s,z) = Ψ(s,z) α ∑_{j ≥ k} (-L u(s,z_j))`. -/
noncomputable def trkH2a_dPsi {n k : ℕ} (hk : k ≤ n) (ψ : (Fin k → Phase) → ℝ) (ν : ℝ)
    (E : ℝ → Pos → Pos) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ) (t α : ℝ) (s : ℝ)
    (z : Fin n → Phase) : ℝ :=
  trkH2_weightedTest hk ψ u mfun t α s z *
    (α * ∑ j : Fin n, if k ≤ (j : ℕ) then -(trkH2a_Lu ν E u s (z j)) else 0)

end VPFPChaos.Tracking.H2.Close
