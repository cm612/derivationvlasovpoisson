module

public import VPFPChaos.Tracking.Core.Close.Pair
public import VPFPChaos.Tracking.Core.Close.Mixed
public import VPFPChaos.Tracking.Core.Close.Cls
public import VPFPChaos.Tracking.Core.Close.Slab
public import VPFPChaos.Tracking.Core.Kolm.Bridge
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Joint `C²` regularity of the backward test

Given `U s z` with the integral identity `U s z = U t z - ∫_s^t (-1) L_r U_r(z) dr` and uniform
`z`-jet bounds and continuity, `(s,z) ↦ U s z` is `C²` on `[0,t] × Phase`.  The proof uses the
pair calculus of `Pair.lean`: the directional derivatives of `U` and of `L U` form pairs, which
gives `C¹` of `∂_v U`, `∂_v ∂_v U` and `L U`; then the slab lemma gives `C²`.

Main declarations: `trkCL_Lop_formula`, `trkCL_hC2`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open Set Filter Topology MeasureTheory CoulombCutoff
open scoped Interval

/-- The generator in basis form: `L U (z) = ∂U(z)(z₂, E) + ν ∑ ∂²U(z)(w_i,w_i)`. -/
theorem trkCL_Lop_formula (E : ℝ → Pos → Pos) (ν s : ℝ) (f : Phase → ℝ) (hf : ContDiff ℝ 2 f)
    (z : Phase) :
    trkCK_Lop E ν s f z = fderiv ℝ f z (z.2, E s z.1)
      + ν * ∑ i, iteratedFDeriv ℝ 2 f z
          ![(0, stdOrthonormalBasis ℝ Pos i), (0, stdOrthonormalBasis ℝ Pos i)] := by
  rw [trkCK_Lop_eq E ν s f hf z]
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rw [← map_add, show ((z.2, (0 : Pos)) : Phase) + ((0 : Pos), E s z.1) = (z.2, E s z.1) by simp]

/-- `∂²f(z)[v,v]` as the second derivative of the scalar `y ↦ ∂f(y)[v]`. -/
theorem trkCL_fderiv_fderiv_eq (f : Phase → ℝ) (hf : ContDiff ℝ 2 f) (z v : Phase) :
    fderiv ℝ (fun y => fderiv ℝ f y v) z v = iteratedFDeriv ℝ 2 f z ![v, v] := by
  have h := trkCL_fderiv_iteratedFDeriv_apply 1 hf ![v] z v
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h
  exact h

/-- Expansion of a vector in a basis, applied to a continuous linear functional. -/
theorem trkCL_apply_basis_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℝ W) (L : W →L[ℝ] ℝ) (a : W) :
    L a = ∑ i, b.coord i a * L (b i) := by
  conv_lhs => rw [← b.sum_repr a]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

/-- Joint `C²` regularity of the backward test on `[0,t] × Phase`, from the integral identity,
the jet bounds and the jet continuity. -/
theorem trkCL_hC2 {E : ℝ → Pos → Pos} {ν t : ℝ} (ht0 : 0 ≤ t)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {U : ℝ → Phase → ℝ} (hS : ∀ s ∈ Icc (0 : ℝ) t, ∀ k : ℕ, ContDiff ℝ k (U s))
    (hC : ∀ j : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (U p.1) p.2)
      (Icc 0 t ×ˢ univ))
    (hid : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      U s z = U t z - ∫ r in s..t, (-1) * trkCK_Lop E ν r (U r) z) :
    ContDiffOn ℝ 2 (fun p : ℝ × Phase => U p.1 p.2) (Icc 0 t ×ˢ univ) := by
  rcases eq_or_lt_of_le ht0 with h0 | htpos
  · subst h0
    refine ((hS 0 ⟨le_rfl, le_rfl⟩ 2).comp contDiff_snd).contDiffOn.congr (fun p hp => ?_)
    rw [show p.1 = 0 from le_antisymm hp.1.2 hp.1.1]
    rfl
  have hPU : ∀ n : ℕ, trkCL_P (V := Phase) t n U := fun n =>
    trkCL_P_congr n (fun s _ z => iteratedFDeriv_zero_apply (0 : Fin 0 → Phase))
      (trkCL_P_iteratedFDeriv hS hC n 0 (0 : Fin 0 → Phase))
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase =>
      (Module.finBasis ℝ Phase).coord i (p.2.2, E p.1 p.2.1)) := fun i =>
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ Phase).coord i)).contDiff.comp
      ((contDiff_snd.comp contDiff_snd).prodMk
        (hE.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))
  have hU_P : ∀ n : ℕ, ∀ i, trkCL_P (V := Phase) t n
      (fun s z => fderiv ℝ (U s) z ((Module.finBasis ℝ Phase) i)) := fun n i =>
    trkCL_P_congr n (fun s _ z => by rw [iteratedFDeriv_one_apply]; rfl)
      (trkCL_P_iteratedFDeriv hS hC n 1 ![(Module.finBasis ℝ Phase) i])
  have hA_P : ∀ n : ℕ, ∀ i, trkCL_P (V := Phase) t n
      (fun s z => (Module.finBasis ℝ Phase).coord i ((fun s z => (z.2, E s z.1)) s z)) :=
    fun n i => trkCL_P_smooth n (hsm i)
  have hLUP : ∀ n : ℕ, trkCL_P (V := Phase) t n (fun r z => trkCK_Lop E ν r (U r) z) := by
    intro n
    have hform := trkCL_P_add n
      (trkCL_P_fderiv_apply (Module.finBasis ℝ Phase) n (hU_P n) (hA_P n))
      (trkCL_P_mul n (trkCL_P_const n ν)
        (trkCL_P_sum Finset.univ n
          (fun i s z => iteratedFDeriv ℝ 2 (U s) z
            ![(0, stdOrthonormalBasis ℝ Pos i), (0, stdOrthonormalBasis ℝ Pos i)])
          (fun i => trkCL_P_iteratedFDeriv hS hC n 2 _)))
    exact trkCL_P_congr n (fun s hs z => (trkCL_Lop_formula E ν s (U s) (hS s hs 2) z).symm) hform
  have hPg : ∀ n : ℕ, trkCL_P (V := Phase) t n
      (fun r z => (-1) * trkCK_Lop E ν r (U r) z) := fun n =>
    trkCL_P_mul n (trkCL_P_const n (-1)) (hLUP n)
  have hIU : trkCL_I (V := Phase) t U (fun r z => (-1) * trkCK_Lop E ν r (U r) z) :=
    ⟨hPU, hPg, hid⟩
  have hD1 : ∀ v : Phase, ContDiffOn ℝ 1 (fun p : ℝ × Phase => fderiv ℝ (U p.1) p.2 v)
      (Icc 0 t ×ˢ univ) := fun v => trkCL_I_contDiffOn htpos (trkCL_I_deriv hIU v)
  have hDD : ∀ v : Phase, ContDiffOn ℝ 1
      (fun p : ℝ × Phase => iteratedFDeriv ℝ 2 (U p.1) p.2 ![v, v]) (Icc 0 t ×ˢ univ) := fun v =>
    (trkCL_I_contDiffOn htpos (trkCL_I_deriv (trkCL_I_deriv hIU v) v)).congr
      (fun p hp => (trkCL_fderiv_fderiv_eq (U p.1) (hS p.1 hp.1 2) p.2 v).symm)
  have hLUC1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => trkCK_Lop E ν p.1 (U p.1) p.2)
      (Icc 0 t ×ˢ univ) := by
    have hs1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ∑ i, (Module.finBasis ℝ Phase).coord i
        (p.2.2, E p.1 p.2.1) * fderiv ℝ (U p.1) p.2 ((Module.finBasis ℝ Phase) i))
        (Icc 0 t ×ˢ univ) :=
      ContDiffOn.sum (fun i _ => ((hsm i).of_le (by simp)).contDiffOn.mul (hD1 _))
    have hs2 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ν * ∑ i, iteratedFDeriv ℝ 2 (U p.1) p.2
        ![(0, stdOrthonormalBasis ℝ Pos i), (0, stdOrthonormalBasis ℝ Pos i)])
        (Icc 0 t ×ˢ univ) :=
      contDiffOn_const.mul (ContDiffOn.sum (fun i _ => hDD _))
    refine (hs1.add hs2).congr (fun p hp => ?_)
    rw [trkCL_Lop_formula E ν p.1 (U p.1) (hS p.1 hp.1 2) p.2,
      trkCL_apply_basis_sum (Module.finBasis ℝ Phase) (fderiv ℝ (U p.1) p.2) (p.2.2, E p.1 p.2.1)]
  have hft : ContDiffOn ℝ 1 (fun p : ℝ × Phase => (-1) * trkCK_Lop E ν p.1 (U p.1) p.2)
      (Icc 0 t ×ˢ univ) := contDiffOn_const.mul hLUC1
  have hfz : ContDiffOn ℝ 1 (fun p : ℝ × Phase => fderiv ℝ (U p.1) p.2)
      (Icc 0 t ×ˢ univ) :=
    contDiffOn_clm_apply.2 (fun v => hD1 v)
  have hgc : ContinuousOn (fun p : ℝ × Phase => (-1) * trkCK_Lop E ν p.1 (U p.1) p.2)
      (Icc 0 t ×ˢ univ) := (trkCL_P_zero_def _).mp (hPg 0)
  have hs : ∀ z : Phase, ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => U r z) ((-1) * trkCK_Lop E ν s (U s) z) (Icc 0 t) s :=
    fun z s hs => trkCL_hasDerivWithin_of_id (f := U)
      (g := fun r z => (-1) * trkCK_Lop E ν r (U r) z) hgc hid hs z
  have hz : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      HasFDerivAt (fun y => U s y) (fderiv ℝ (U s) z) z := fun s hs z =>
    ((hS s hs 1).differentiable (by norm_num) z).hasFDerivAt
  exact trkCL_contDiffOn_two_slab htpos (F := fun p : ℝ × Phase => U p.1 p.2)
    (ft := fun p : ℝ × Phase => (-1) * trkCK_Lop E ν p.1 (U p.1) p.2)
    (fz := fun p : ℝ × Phase => fderiv ℝ (U p.1) p.2) hft hfz hs hz

end VPFPChaos.Tracking.Core
