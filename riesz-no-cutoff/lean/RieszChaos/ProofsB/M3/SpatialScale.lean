module

public import RieszChaos.ProofsB.M3.SpatialScaleMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

namespace RieszChaos.ProofsB

open scoped BigOperators

/-- Before taking a spatial derivative, scale the position increment by `r+u`.
The new position-component jets then carry the same factor as the increment. -/
theorem mthree_spatial_scale_jets {F : Phase → Phase} (hF : ContDiff ℝ 3 F)
    {C r u : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hr₁ : r ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hJ : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ k F z‖ ≤ C)
    (hV : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ x v,
      ‖iteratedFDeriv ℝ k (fun w : Pos => (F (x, w)).1) v‖ ≤ C * u)
    (z : Phase) :
    let A : Phase → Phase := fun q => F (z + ((r + u) • q.1, q.2))
    ContDiff ℝ 3 A ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k A 0‖ ≤ 8 * C ∧
      ‖iteratedFDeriv ℝ k (fun q => (A q).1) 0‖ ≤ 13 * C * (r + u) := by
  let l := r + u
  let L := mthree_spatial_scale_map l
  let O := mthree_spatial_scale_map 0
  let G : Phase → Phase := fun q => F (z + q)
  let π := ContinuousLinearMap.fst ℝ Pos Pos
  let V := ContinuousLinearMap.snd ℝ Pos Pos
  let P : Phase → Pos := π ∘ G
  let Q : Pos → Pos := fun v => (F (z.1, z.2 + v)).1
  have hl : 0 ≤ l := add_nonneg hr.le hu
  have hl₂ : l ≤ 2 := by dsimp [l]; linarith
  have hL : ‖L‖ ≤ 2 := mthree_spatial_scale_map_norm hl hl₂
  have hG : ContDiff ℝ 3 G := hF.comp (contDiff_const.add contDiff_id)
  have hP : ContDiff ℝ 3 P := π.contDiff.comp hG
  have hQ : ContDiff ℝ 3 Q := π.contDiff.comp
    (hF.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id)))
  change ContDiff ℝ 3 (G ∘ L) ∧ _
  refine ⟨hG.comp L.contDiff, fun k hk₁ hk₃ => ?_⟩
  have hGk : ‖iteratedFDeriv ℝ k G 0‖ ≤ C := by
    simpa only [G, iteratedFDeriv_comp_add_left, add_zero] using hJ k hk₁ hk₃ z
  have hPk : ‖iteratedFDeriv ℝ k P 0‖ ≤ C := by
    rw [show P = π ∘ G from rfl, π.iteratedFDeriv_comp_left hG.contDiffAt (i := k) (by exact_mod_cast hk₃)]
    calc
      _ ≤ ‖π‖ * ‖iteratedFDeriv ℝ k G 0‖ := π.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * C := mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ Pos Pos) hGk (norm_nonneg _) zero_le_one
      _ = C := one_mul _
  have hVk : ‖iteratedFDeriv ℝ k Q 0‖ ≤ C * u := by
    have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := fun v : Pos => (F (z.1, v)).1) k z.2 0
    rw [show iteratedFDeriv ℝ k Q 0 =
      iteratedFDeriv ℝ k (fun v : Pos => (F (z.1, v)).1) z.2 by simpa only [add_zero] using ht]
    exact hV k hk₁ hk₃ z.1 z.2
  have hzero : P ∘ O = Q ∘ V := by
    funext q
    change (F (z.1 + (0 : ℝ) • q.1, z.2 + q.2)).1 = (F (z.1, z.2 + q.2)).1
    rw [zero_smul, add_zero]
  have hOk : ‖(iteratedFDeriv ℝ k P 0).compContinuousLinearMap (fun _ => O)‖ ≤ C * u := by
    have ho : iteratedFDeriv ℝ k (P ∘ O) 0 =
        (iteratedFDeriv ℝ k P 0).compContinuousLinearMap (fun _ => O) := by
      rw [O.iteratedFDeriv_comp_right hP 0 (i := k) (by exact_mod_cast hk₃), O.map_zero]
    rw [← ho, hzero, V.iteratedFDeriv_comp_right hQ 0 (i := k) (by exact_mod_cast hk₃), V.map_zero]
    have hprod : (∏ _j : Fin k, ‖V‖) ≤ 1 := by
      simpa using pow_le_one₀ (norm_nonneg V) (ContinuousLinearMap.norm_snd_le (𝕜 := ℝ)
        (E := Pos) (F := Pos)) (n := k)
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hprod).trans hVk)
  constructor
  · change ‖iteratedFDeriv ℝ k (G ∘ L) 0‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hG 0 (i := k) (by exact_mod_cast hk₃), L.map_zero]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k G 0‖ * ∏ _j : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ C * ∏ _j : Fin k, (2 : ℝ) := by gcongr
      _ = C * 2 ^ k := by simp
      _ ≤ 8 * C := by
        rw [mul_comm 8 C]
        exact mul_le_mul_of_nonneg_left (by interval_cases k <;> norm_num) hC
  · change ‖iteratedFDeriv ℝ k (P ∘ L) 0‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hP 0 (i := k) (by exact_mod_cast hk₃), L.map_zero]
    let D := iteratedFDeriv ℝ k P 0
    let DL := D.compContinuousLinearMap (fun _ => L)
    let DO := D.compContinuousLinearMap (fun _ => O)
    change ‖DL‖ ≤ 13 * C * l
    have hsub : ‖DL - DO‖ ≤ 12 * ‖D‖ * l := mthree_spatial_scale_multilinear_sub hl hl₂ hk₃ D
    calc
      _ = ‖(DL - DO) + DO‖ := by rw [sub_add_cancel]
      _ ≤ ‖DL - DO‖ + ‖DO‖ := norm_add_le _ _
      _ ≤ 12 * ‖D‖ * l + C * u := add_le_add hsub hOk
      _ ≤ 12 * C * l + C * l := by
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPk (by norm_num)) hl)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr.le) hC)
      _ = _ := by ring

end RieszChaos.ProofsB
