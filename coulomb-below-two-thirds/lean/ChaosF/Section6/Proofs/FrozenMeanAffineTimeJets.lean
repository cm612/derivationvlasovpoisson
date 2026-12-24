module
public import ChaosF.Section6.Proofs.FrozenMeanTimeJets
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Analytic.CPolynomial

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
noncomputable local instance (j : ℕ) : MeasurableSpace (Pos [×j]→L[ℝ] Pos) := borel _
local instance (j : ℕ) : BorelSpace (Pos [×j]→L[ℝ] Pos) := ⟨rfl⟩

/-- Higher spatial jets of an affine path through the smooth force are
measurable in time even when only measurability of its affine
coefficients is known. -/
theorem frozen_affine_kernel_time_jet (K : Pos → Pos) (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (L : ℝ → Pos →L[ℝ] Pos) (b : ℝ → Pos) (hL : Measurable L) (hb : Measurable b)
    (x : Pos) (j : ℕ) :
    StronglyMeasurable (fun u => iteratedFDeriv ℝ j (fun y => K (L u y+b u)) x) := by
  have hx : Measurable (fun u => L u x+b u) :=
    ((ContinuousLinearMap.measurable_apply x).comp hL).add hb
  have hEq (u : ℝ) :
      iteratedFDeriv ℝ j (fun y => K (L u y+b u)) x =
        (iteratedFDeriv ℝ j K (L u x+b u)).compContinuousLinearMap (fun _ => L u) := by
    have hc : ContDiff ℝ j (fun z => K (z+b u)) := (hK.of_le (by simp)).comp (contDiff_id.add contDiff_const)
    have he := (L u).iteratedFDeriv_comp_right hc x (i:=j) le_rfl
    change iteratedFDeriv ℝ j (fun y => K (L u y+b u)) x =
      (iteratedFDeriv ℝ j (fun y => K (y+b u)) (L u x)).compContinuousLinearMap (fun _ => L u) at he
    rw [he,iteratedFDeriv_comp_add_right]
  simp only [hEq]
  have hm : StronglyMeasurable (fun u => iteratedFDeriv ℝ j K (L u x+b u)) :=
    (hK.continuous_iteratedFDeriv (by simp)).comp_stronglyMeasurable hx.stronglyMeasurable
  have hc : Continuous (fun p : (Fin j → Pos →L[ℝ] Pos) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) Pos =>
        p.2.compContinuousLinearMap p.1) :=
    continuous_iff_continuousAt.mpr fun _ => ContinuousMultilinearMap.analyticAt_uncurry_compContinuousLinearMap.continuousAt
  have hL' : StronglyMeasurable (fun u (_ : Fin j) => L u) :=
    (continuous_pi (fun _ : Fin j => continuous_id)).comp_stronglyMeasurable hL.stronglyMeasurable
  exact hc.comp_stronglyMeasurable (hL'.prodMk hm)

end ChaosF.S6
