module

public import VPFPChaos.Tracking.A4.WeakEnergyTerms
public import VPFPChaos.Tracking.A4.A4WeightCalculus
public import VPFPChaos.Tracking.A4.A4WeightAdj
public import VPFPChaos.Tracking.A4.UniformBackward
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# A4 support: the pointwise weak backward energy identity

For a `C²` phase function `f` satisfying the weighted integrability hypothesis
`trkA4_WeightedIBPIntegrable`, the formal adjoint of the backward generator gives
`-2 ∫ f (v·∇_x f + E·∇_v f + ν Δ_v f) w = 2ν ∫ |∇_v f|² w - ∫ f² L^* w`.
When `f = u(s,·)` solves the backward Kolmogorov equation at time `s`, this is the
time derivative of the weighted `L²` energy `∫ u(s,·)² w`; integrating in `s` yields
the weak backward energy inequality of block A4.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The backward generator applied to a phase function at a fixed time slice. -/
noncomputable def trkA4_backwardGen (ν : ℝ) (E : Pos → Pos) (f : Phase → ℝ) (z : Phase) : ℝ :=
  inner ℝ z.2 (gradient (fun x : Pos => f (x, z.2)) z.1)
    + inner ℝ (E z.1) (gradient (fun v : Pos => f (z.1, v)) z.2)
    + ν * Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2

/-- The velocity gradient of a phase function, as a vector in `Pos`. -/
noncomputable def trkA4_velGrad (f : Phase → ℝ) (z : Phase) : Pos :=
  gradient (fun v : Pos => f (z.1, v)) z.2

/-- **Pointwise integration-by-parts identity.** For a `C²` phase function `f` with
weighted IBP integrability, the negative twice backward generator pairing equals the
Dirichlet term minus the adjoint weight term. -/
theorem trkA4_energy_slice_identity
    {m lam ν C₀ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hC₀ : 0 ≤ C₀) {E : ℝ → Pos → Pos} (s : ℝ)
    (hE_meas : Measurable (fun x : Pos => E s x))
    (hEb : ∀ x : Pos, ‖E s x‖ ≤ C₀)
    {f : Phase → ℝ} (hf : ContDiff ℝ 2 f)
    (hInt : trkA4_WeightedIBPIntegrable m lam f) :
    Integrable (fun z : Phase => f z * trkA4_backwardGen ν (E s) f z *
      trkA4_w m lam z) volume ∧
    -2 * (∫ z : Phase, f z * trkA4_backwardGen ν (E s) f z * trkA4_w m lam z)
      = (2 * ν * ∫ z : Phase, ‖trkA4_velGrad f z‖ ^ 2 * trkA4_w m lam z)
        - (∫ z : Phase, f z ^ 2 * trkA4_LstarW m lam ν E s z) := by
  classical
  have hX := trkA4_term_x_eq (m := m) (lam := lam) (f := f) hf hInt
  have hV := trkA4_term_v_eq (m := m) (lam := lam) (C₀ := C₀) hC₀ (f := f) hf hInt
    (E := E s) hE_meas hEb
  have hL := trkA4_term_lap_eq (m := m) (lam := lam) (f := f) hf hInt
  -- abbreviations for the three generator components
  let Ax : Phase → ℝ := fun z =>
    f z * inner ℝ z.2 (gradient (fun x : Pos => f (x, z.2)) z.1) * trkA4_w m lam z
  let Av : Phase → ℝ := fun z =>
    f z * inner ℝ (E s z.1) (gradient (fun v : Pos => f (z.1, v)) z.2) *
      trkA4_w m lam z
  let Al : Phase → ℝ := fun z =>
    f z * Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 * trkA4_w m lam z
  let Axw : Phase → ℝ := fun z =>
    f z ^ 2 * inner ℝ z.2 (gradient (fun x : Pos => trkA4_w m lam (x, z.2)) z.1)
  let Avw : Phase → ℝ := fun z =>
    f z ^ 2 * inner ℝ (E s z.1) (gradient (fun v : Pos => trkA4_w m lam (z.1, v)) z.2)
  let Aw : Phase → ℝ := fun z =>
    f z ^ 2 * Laplacian.laplacian (fun v : Pos => trkA4_w m lam (z.1, v)) z.2
  let S : Phase → ℝ := fun z => ‖trkA4_velGrad f z‖ ^ 2 * trkA4_w m lam z
  have hAx : Integrable Ax volume := hX.1
  have hAv : Integrable Av volume := hV.1
  have hAl : Integrable Al volume := hL.1
  have hAxw : Integrable Axw volume := hX.2.1
  have hAvw : Integrable Avw volume := hV.2.1
  have hAw : Integrable Aw volume := hL.2.2.1
  have hS : Integrable S volume := hL.2.1
  -- integrability of the full generator pairing
  have hAall : Integrable (fun z : Phase =>
      f z * trkA4_backwardGen ν (E s) f z * trkA4_w m lam z) volume := by
    have hsum : Integrable (fun z : Phase => Ax z + Av z + ν * Al z) volume :=
      (hAx.add hAv).add (hAl.const_mul ν)
    refine hsum.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp [Ax, Av, Al, trkA4_backwardGen]
    ring
  refine ⟨hAall, ?_⟩
  -- integral of the full generator pairing splits into the three pieces
  let Lf : Phase → ℝ := fun z => trkA4_backwardGen ν (E s) f z
  have hIntX : ∫ z : Phase, Ax z =
      -(1 / 2 : ℝ) * ∫ z : Phase, Axw z := hX.2.2
  have hIntV : ∫ z : Phase, Av z =
      -(1 / 2 : ℝ) * ∫ z : Phase, Avw z := hV.2.2
  have hIntL : ∫ z : Phase, Al z =
      -(∫ z : Phase, S z) + (1 / 2 : ℝ) * ∫ z : Phase, Aw z := hL.2.2.2
  have hsplit : (∫ z : Phase, f z * Lf z * trkA4_w m lam z) =
      (∫ z : Phase, Ax z) + (∫ z : Phase, Av z) +
        ν * ∫ z : Phase, Al z := by
    have hfun : (fun z : Phase => f z * Lf z * trkA4_w m lam z) =
        fun z => Ax z + Av z + ν * Al z := by
      funext z
      dsimp [Lf, Ax, Av, Al, trkA4_backwardGen]
      ring
    have hsum_int : (∫ z : Phase, Ax z + Av z + ν * Al z) =
        (∫ z : Phase, Ax z) + (∫ z : Phase, Av z) +
          ν * ∫ z : Phase, Al z := by
      have h1 := integral_add (hAx.add hAv) (hAl.const_mul ν)
      have h2 := integral_add hAx hAv
      simpa [Pi.add_apply, mul_comm, integral_const_mul] using
        (show (∫ z : Phase, (fun z => Ax z + Av z) z + ν * Al z) =
          (∫ z : Phase, Ax z + Av z) + ∫ z : Phase, ν * Al z from h1).trans
          (by rw [h2, integral_const_mul])
    rw [hfun, hsum_int]
  -- integral of the adjoint weight coefficient splits into the three weight pieces
  have hLw : (∫ z : Phase, f z ^ 2 * trkA4_LstarW m lam ν E s z) =
      (-∫ z : Phase, Axw z) + (-∫ z : Phase, Avw z) +
        ν * ∫ z : Phase, Aw z := by
    have hadj := trkA4_LstarW_eq_adjoint (m := m) (lam := lam) (ν := ν)
      hm hlam (E := E) s
    have hfun : (fun z : Phase => f z ^ 2 * trkA4_LstarW m lam ν E s z) =
        fun z => -(Axw z) + -(Avw z) + ν * Aw z := by
      funext z
      dsimp [Axw, Avw, Aw]
      have h := hadj z
      calc f z ^ 2 * trkA4_LstarW m lam ν E s z
          = f z ^ 2 * (- inner ℝ z.2
                (gradient (fun x : Pos => trkA4_w m lam (x, z.2)) z.1)
              - inner ℝ (E s z.1)
                (gradient (fun v : Pos => trkA4_w m lam (z.1, v)) z.2)
              + ν * Laplacian.laplacian (fun v : Pos => trkA4_w m lam (z.1, v)) z.2) := by
              rw [h]
        _ = -(Axw z) + -(Avw z) + ν * Aw z := by ring
    have hsum_int : (∫ z : Phase, -(Axw z) + -(Avw z) + ν * Aw z) =
        (-∫ z : Phase, Axw z) + (-∫ z : Phase, Avw z) + ν * ∫ z : Phase, Aw z := by
      have h1 : (∫ z : Phase, -(Axw z) + -(Avw z) + ν * Aw z) =
          (∫ z : Phase, -(Axw z) + -(Avw z)) + ∫ z : Phase, ν * Aw z := by
        have := integral_add (hAxw.neg.add hAvw.neg) (hAw.const_mul ν)
        simpa only [Pi.add_apply, Pi.neg_apply] using this
      have h2 : (∫ z : Phase, -(Axw z) + -(Avw z)) =
          (∫ z : Phase, -(Axw z)) + ∫ z : Phase, -(Avw z) := by
        have := integral_add hAxw.neg hAvw.neg
        simpa only [Pi.add_apply, Pi.neg_apply] using this
      rw [h1, h2, integral_neg, integral_neg, integral_const_mul]
    rw [hfun, hsum_int]
  rw [hsplit, hIntX, hIntV, hIntL, hLw]
  ring

end VPFPChaos.Tracking.A4
