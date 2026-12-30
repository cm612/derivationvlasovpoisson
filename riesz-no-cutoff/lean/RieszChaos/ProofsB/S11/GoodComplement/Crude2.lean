module

public import RieszChaos.ProofsB.S11.GoodComplement.Crude
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma norm_integralUpdate_sub_le
    {rhs1 rhs2 : ℝ → Pos} {z1 z2 : Phase} {u D δ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hD0 : 0 ≤ D) (hδ0 : 0 ≤ δ)
    (hcont1 : ContinuousOn rhs1 (Set.Icc (0 : ℝ) u))
    (hcont2 : ContinuousOn rhs2 (Set.Icc (0 : ℝ) u))
    (hz : ‖z1 - z2‖ ≤ δ)
    (hrhs : ∀ r ∈ Set.Icc (0 : ℝ) u, ‖rhs1 r - rhs2 r‖ ≤ D * δ) :
    ‖integralUpdate rhs1 z1 u - integralUpdate rhs2 z2 u‖ ≤ (2 + D) * δ := by
  let g : ℝ → Pos := fun r => rhs1 r - rhs2 r
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) u) := hcont1.sub hcont2
  have hint1 : IntervalIntegrable rhs1 volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0]
    exact hcont1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntervalIntegrable rhs2 volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0]
    exact hcont2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hintg : IntervalIntegrable g volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0]
    exact hgcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcomp : ‖position (z1 - z2)‖ ≤ δ ∧ ‖velocity (z1 - z2)‖ ≤ δ := by
    have hnorm : ‖z1 - z2‖ = max ‖position (z1 - z2)‖ ‖velocity (z1 - z2)‖ := by
      rw [Prod.norm_def]
      rfl
    constructor
    · rw [hnorm] at hz; exact le_trans (le_max_left _ _) hz
    · rw [hnorm] at hz; exact le_trans (le_max_right _ _) hz
  have hvel_eq : velocity (integralUpdate rhs1 z1 u - integralUpdate rhs2 z2 u) =
      (velocity z1 - velocity z2) + ∫ r in (0 : ℝ)..u, g r := by
    simp only [integralUpdate, velocity, position, Prod.fst_sub, Prod.snd_sub]
    rw [intervalIntegral.integral_sub hint1 hint2]
    abel
  have hpos_eq : position (integralUpdate rhs1 z1 u - integralUpdate rhs2 z2 u) =
      (position z1 - position z2) +
        ∫ r in (0 : ℝ)..u,
          ((velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q) := by
    have hpc1 : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs1 q)
        (Set.uIcc (0 : ℝ) u) := by
      refine intervalIntegral.continuousOn_primitive_interval ?_
      have h : IntegrableOn rhs1 (Set.uIcc (0 : ℝ) u) := by
        rw [Set.uIcc_of_le hu0]
        exact hcont1.integrableOn_Icc
      exact h
    have hpc2 : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs2 q)
        (Set.uIcc (0 : ℝ) u) := by
      refine intervalIntegral.continuousOn_primitive_interval ?_
      have h : IntegrableOn rhs2 (Set.uIcc (0 : ℝ) u) := by
        rw [Set.uIcc_of_le hu0]
        exact hcont2.integrableOn_Icc
      exact h
    have hAint : IntervalIntegrable
        (fun r : ℝ => velocity z1 + ∫ q in (0 : ℝ)..r, rhs1 q) volume (0 : ℝ) u :=
      (continuousOn_const.add hpc1).intervalIntegrable
    have hBint : IntervalIntegrable
        (fun r : ℝ => velocity z2 + ∫ q in (0 : ℝ)..r, rhs2 q) volume (0 : ℝ) u :=
      (continuousOn_const.add hpc2).intervalIntegrable
    have hI : (∫ r in (0 : ℝ)..u, (velocity z1 + ∫ q in (0 : ℝ)..r, rhs1 q)) -
        (∫ r in (0 : ℝ)..u, (velocity z2 + ∫ q in (0 : ℝ)..r, rhs2 q)) =
        ∫ r in (0 : ℝ)..u, ((velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q) := by
      rw [← intervalIntegral.integral_sub hAint hBint]
      refine intervalIntegral.integral_congr ?_
      intro r hr
      have hrIcc : r ∈ Set.Icc (0 : ℝ) u := by simpa [Set.uIcc_of_le hu0] using hr
      have hcont1r : ContinuousOn rhs1 (Set.Icc (0 : ℝ) r) :=
        hcont1.mono (Set.Icc_subset_Icc_right hrIcc.2)
      have hcont2r : ContinuousOn rhs2 (Set.Icc (0 : ℝ) r) :=
        hcont2.mono (Set.Icc_subset_Icc_right hrIcc.2)
      have h1 : IntervalIntegrable rhs1 volume (0 : ℝ) r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrIcc.1]
        exact hcont1r.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have h2 : IntervalIntegrable rhs2 volume (0 : ℝ) r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrIcc.1]
        exact hcont2r.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      dsimp only [g]
      rw [intervalIntegral.integral_sub h1 h2]
      abel
    change (position z1 + ∫ r in (0 : ℝ)..u,
          (velocity z1 + ∫ q in (0 : ℝ)..r, rhs1 q)) -
        (position z2 + ∫ r in (0 : ℝ)..u,
          (velocity z2 + ∫ q in (0 : ℝ)..r, rhs2 q)) =
      (position z1 - position z2) +
        ∫ r in (0 : ℝ)..u, ((velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q)
    rw [← hI]
    abel
  have hvel_bd : ‖velocity (integralUpdate rhs1 z1 u - integralUpdate rhs2 z2 u)‖ ≤
      (1 + D) * δ := by
    rw [hvel_eq]
    calc ‖(velocity z1 - velocity z2) + ∫ r in (0 : ℝ)..u, g r‖
        ≤ ‖velocity z1 - velocity z2‖ + ‖∫ r in (0 : ℝ)..u, g r‖ := norm_add_le _ _
      _ ≤ δ + ‖∫ r in (0 : ℝ)..u, g r‖ := add_le_add hcomp.2 le_rfl
      _ ≤ δ + (D * δ) * |u - 0| := by
          gcongr
          refine intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := u) (C := D * δ) (f := g) ?_
          intro r hr
          have hsub := Set.uIoc_subset_uIcc hr
          rw [Set.uIcc_of_le hu0] at hsub
          exact hrhs r hsub
      _ = δ + D * δ * u := by rw [sub_zero, abs_of_nonneg hu0]
      _ ≤ δ + D * δ * 1 := by gcongr
      _ = (1 + D) * δ := by ring
  have hpos_bd : ‖position (integralUpdate rhs1 z1 u - integralUpdate rhs2 z2 u)‖ ≤
      (2 + D) * δ := by
    rw [hpos_eq]
    have hint_bound : ∀ r ∈ Set.Ioc (0 : ℝ) u,
        ‖(velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q‖ ≤ (1 + D) * δ := by
      intro r hr
      have hnorm_int : ‖∫ q in (0 : ℝ)..r, g q‖ ≤ D * δ * r := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := r) (C := D * δ) (f := g) ?_).trans_eq ?_
        · intro q hq
          have hq' : q ∈ Set.Ioc (0 : ℝ) r := by simpa [Set.uIoc_of_le hr.1.le] using hq
          exact hrhs q ⟨hq'.1.le, le_trans hq'.2 hr.2⟩
        · rw [sub_zero, abs_of_nonneg hr.1.le]
      calc ‖(velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q‖
          ≤ ‖velocity z1 - velocity z2‖ + ‖∫ q in (0 : ℝ)..r, g q‖ := norm_add_le _ _
        _ ≤ δ + D * δ * r := add_le_add hcomp.2 hnorm_int
        _ ≤ δ + D * δ * 1 := by
            gcongr
            exact le_trans hr.2 hu1
        _ = (1 + D) * δ := by ring
    have hnorm_int : ‖∫ r in (0 : ℝ)..u,
          ((velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q)‖ ≤ ((1 + D) * δ) * |u - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := u) (C := (1 + D) * δ) (f := _) ?_
      intro r hr
      have hr' : r ∈ Set.Ioc (0 : ℝ) u := by simpa [Set.uIoc_of_le hu0] using hr
      exact hint_bound r hr'
    calc ‖(position z1 - position z2) +
          ∫ r in (0 : ℝ)..u, ((velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q)‖
        ≤ ‖position z1 - position z2‖ +
            ‖∫ r in (0 : ℝ)..u, ((velocity z1 - velocity z2) + ∫ q in (0 : ℝ)..r, g q)‖ :=
          norm_add_le _ _
      _ ≤ δ + ((1 + D) * δ) * |u - 0| := add_le_add hcomp.1 hnorm_int
      _ = δ + (1 + D) * δ * u := by rw [sub_zero, abs_of_nonneg hu0]
      _ ≤ δ + (1 + D) * δ * 1 := by gcongr
      _ = (2 + D) * δ := by ring
  rw [Prod.norm_def]
  refine max_le hpos_bd (le_trans hvel_bd ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) hδ0

end RieszChaos.ProofsB.S11
