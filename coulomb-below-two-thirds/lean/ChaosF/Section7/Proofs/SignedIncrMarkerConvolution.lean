module
public import ChaosF.Section7.Proofs.SignedIncrWeightedJet
public import ChaosF.Level1.Defs
public import ChaosF.Section7.Proofs.SignedIncrMeasurableJets
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric
open CoulombCutoff (Pos)
open scoped ContDiff

/-- Smooth the supremum profile by translating only the compact bump.
The profile needs no differentiability; all offset derivatives land
on the bump. -/
theorem signed_incr_marker_convolution (ψ m : Pos → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hψ₀ : ∀ z, 1<‖z‖ → ψ z=0)
    (C : ℝ) (hC : ∀ z, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j ψ z‖ ≤ C)
    (hm : Measurable m) (hmb : ∀ z, |m z| ≤ 1) :
    let G := fun x => ∫ z, m z*ψ (x-z)
    ContDiffOn ℝ 2 G (ball 0 3) ∧
      ∀ x ∈ ball (0:Pos) 3, ∀ j  ≤  (2:ℕ),
        ‖iteratedFDeriv ℝ j G x‖ ≤ C*volume.real (closedBall (0:Pos) 4) := by
  let S := ball (0:Pos) 3
  let J := closedBall (0:Pos) 4
  let μ := volume.restrict J
  let F := fun (x z : Pos) => m z*ψ (x-z)
  let P := fun x z j => iteratedFDeriv ℝ j (F · z) x
  have hc (z : Pos) : ContDiff ℝ 2 (F · z) :=
    contDiff_const.mul (hψ.comp (contDiff_id.sub contDiff_const))
  have he (x z : Pos) (j : ℕ) (hj : j ≤ 2) :
      P x z j = m z • iteratedFDeriv ℝ j ψ (x-z) := by
    have hp : ContDiff ℝ j (fun x => ψ (x-z)) :=
      (hψ.of_le (by exact_mod_cast hj)).comp (contDiff_id.sub contDiff_const)
    unfold P
    change iteratedFDeriv ℝ j (fun x => m z • ψ (x-z)) x = _
    rw [iteratedFDeriv_const_smul_apply' hp.contDiffAt,iteratedFDeriv_comp_sub]
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 (by norm_num))
  have hMeas (x : Pos) (j : ℕ) (hj : j ≤ 2) : AEStronglyMeasurable (fun z => P x z j) μ := by
    simp only [he x _ j hj]
    have hJm := signed_incr_spatial_jet_measurable (fun z y : Pos => ψ (y-z))
      (fun y => (hψ.continuous.comp (continuous_const.sub continuous_id)).measurable)
      (fun z => hψ.comp (contDiff_id.sub contDiff_const)) x j hj
    have hjm : StronglyMeasurable (fun z : Pos => iteratedFDeriv ℝ j ψ (x-z)) := by
      simpa only [iteratedFDeriv_comp_sub] using hJm
    exact (hm.stronglyMeasurable.smul hjm).aestronglyMeasurable
  have hP (x z : Pos) (j : ℕ) (hj : j ≤ 2) : ‖P x z j‖ ≤ C := by
    rw [he x z j hj,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hmb z) (hC (x-z) j hj) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hμ : Integrable (fun _ : Pos => (1:ℝ)) μ := integrableOn_const (isCompact_closedBall (0:Pos) 4).measure_ne_top
  have hh := signed_incr_weighted_spatial_jets μ S isOpen_ball 2 F P (fun _ => C) (fun _ => (1:ℝ)) hμ
    (fun x _ j hj => hMeas x j hj)
    (Filter.Eventually.of_forall fun z x _ j hj => by simpa using hP x z j hj)
    (Filter.Eventually.of_forall fun z => (hc z).ftaylorSeries.hasFTaylorSeriesUpToOn S)
  let H := fun x => ∫ z,F x z ∂μ
  let G := fun x => ∫ z,F x z
  have hEq : EqOn G H S := by
    intro x hx
    have hx' : ‖x‖<3 := by simpa [S,mem_ball,dist_zero_right] using hx
    unfold G H μ
    rw [←integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ J
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hz' : 4<‖z‖ := lt_of_not_ge (by simpa [J,mem_closedBall,dist_zero_right] using hz)
      have htri := norm_add_le x (z-x)
      rw [show x+(z-x)=z by abel,norm_sub_rev] at htri
      unfold F
      rw [hψ₀ _ (by linarith),mul_zero]
  refine ⟨hh.1.congr hEq,?_⟩
  intro x hx j hj
  have hE : iteratedFDeriv ℝ j G x = iteratedFDeriv ℝ j H x := by
    have he : G =ᶠ[nhds x] H := Filter.Eventually.mono (isOpen_ball.mem_nhds hx) hEq
    exact (he.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds
  rw [hE]
  refine ((hh.2 x hx j hj).2).trans_eq ?_
  rw [integral_const]
  have he : μ.real univ = volume.real J := by simp only [μ,Measure.real,Measure.restrict_apply_univ]
  rw [he,smul_eq_mul,mul_one]

end ChaosF.S7
