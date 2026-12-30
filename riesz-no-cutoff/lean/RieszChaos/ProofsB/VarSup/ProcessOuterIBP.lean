module

public import RieszChaos.Proofs.BeApplyCent

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs

/-- Velocity integration by parts in the first argument of a bounded
continuously differentiable phase-space kernel. -/
theorem varSup_outer_ibp {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {P : Phase → Phase → ℝ}
    (hd : ContDiff ℝ 1 (Function.uncurry P)) {C : ℝ} (hb : ∀ x y, |P x y| ≤ C)
    (hg : ∀ x y, ‖fderiv ℝ (Function.uncurry P) (x, y)‖ ≤ C)
    {a : Pos → Pos} (ha : Measurable a)
    (hai : Integrable (fun x : Phase => ‖a x.1‖) (vlasovMeasure f s)) (y : Phase) :
    (∫ x, fderiv ℝ (Function.uncurry P) (x, y) ((0, a x.1), 0) ∂vlasovMeasure f s) =
      -∫ x, P x y * inner ℝ (velocityScore f s x) (a x.1) ∂vlasovMeasure f s := by
  let q (x : Phase) := P x y
  have hq : ContDiff ℝ 1 q := hd.comp (contDiff_id.prodMk contDiff_const)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 y)
  have hslice (x : Phase) (v : Pos) :
      fderiv ℝ (fun u : Pos => q (x.1, u)) x.2 v =
        fderiv ℝ (Function.uncurry P) (x, y) ((0, v), 0) := by
    change fderiv ℝ (fun u : Pos => Function.uncurry P ((x.1, u), y)) x.2 v = _
    rw [be_fderiv_slice2 (hd.differentiable one_ne_zero)]
    simp
  have hqg (x : Phase) : ‖gradient (fun v : Pos => q (x.1, v)) x.2‖ ≤ C := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    rw [hslice]
    calc
      _ ≤ ‖fderiv ℝ (Function.uncurry P) (x, y)‖ * ‖(((0 : Pos), v), (0 : Phase))‖ :=
        (fderiv ℝ (Function.uncurry P) (x, y)).le_opNorm _
      _ ≤ C * ‖v‖ := by simpa using mul_le_mul_of_nonneg_right (hg x y) (norm_nonneg v)
  have hIBP := be_ibp (q := q) hf hs hq (fun x => hb x y) hqg ha hai
  simpa only [be_inner_gradient, hslice, q] using hIBP

end RieszChaos.ProofsB
