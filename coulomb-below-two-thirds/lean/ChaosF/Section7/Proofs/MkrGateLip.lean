module

public import ChaosF.Section6.Proofs.RestoreMultiplier
public import ChaosF.Section6.Proofs.PiAdd

/-! # Part F, marker block: the multiplier as a function of the frozen offsets (MkrGateLip)

* `mkr_chi_lipschitz`: the cutoff `χ` of `Prof.Ok` is globally Lipschitz (it is smooth, equal to `1` on `(-∞,1]`, `0` on `[2,∞)`).
* `mkr_mult_mem`: the multiplier `c_{ij}^s` lies in `[0,1]`.
* `mkr_mult_lip`: the change of the multiplier between two offset arrays is bounded by the sum of `B_{ik}` over the moved labels (from `restore_mult_price`).
-/

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped NNReal

theorem mkr_chi_lipschitz (P : Prof) (hP : P.Ok) : ∃ L : ℝ≥0, LipschitzWith L P.χ := by
  have hd : Continuous (deriv P.χ) := hP.χ.smooth.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.continuousOn (s := Icc (1:ℝ) 2))
  have hzero : ∀ r, r ∉ Icc (1:ℝ) 2 → deriv P.χ r = 0 := by
    intro r hr
    by_cases h1 : r < 1
    · have hev : P.χ =ᶠ[nhds r] fun _ => (1:ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) (fun x hx => hP.χ.inner x (le_of_lt hx))
      rw [hev.deriv_eq, deriv_const]
    · have h2 : 2 < r := by
        by_contra h2
        exact hr ⟨not_lt.mp h1, not_lt.mp h2⟩
      have hev : P.χ =ᶠ[nhds r] fun _ => (0:ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) (fun x hx => hP.χ.outer x (le_of_lt hx))
      rw [hev.deriv_eq, deriv_const]
  refine ⟨Real.toNNReal (max M 0), lipschitzWith_of_nnNorm_deriv_le
    (hP.χ.smooth.differentiable (by simp)) (fun x => ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  by_cases hx : x ∈ Icc (1:ℝ) 2
  · exact (hM x hx).trans (le_max_left M 0)
  · rw [hzero x hx, norm_zero]
    exact le_max_right M 0

theorem mkr_mult_mem {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (i j : Fin N) :
    0 ≤ F.mult s Z i j ∧ F.mult s Z i j ≤ 1 := by
  unfold Pred.mult
  constructor
  · exact Finset.prod_nonneg fun k _ => mul_nonneg (hP.χ.range _).1 (hP.χ.range _).1
  · apply Finset.prod_le_one₀
    · intro k _
      exact mul_nonneg (hP.χ.range _).1 (hP.χ.range _).1
    · intro k _
      exact mul_le_one₀ (hP.χ.range _).2 (hP.χ.range _).1 (hP.χ.range _).2

/-- The change of the multiplier when the offsets of the moved labels `U` change, the offsets of `i, j` being equal: `≤ K ∑_{k∈U} (B_{ik}+B_{jk})` with the constant of `restore_mult_price`. -/
theorem mkr_mult_lip {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) {Lφ Lχ : ℝ≥0} (hφ : LipschitzWith Lφ F.P.φ) (hχ : LipschitzWith Lχ F.P.χ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i j : Fin N)
    (U : Finset (Fin N)) (hi : ξ i = ξ' i) (hj : ξ j = ξ' j)
    (hU : ∀ k ∉ U, ξ k = ξ' k)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N) :
    |F.mult s (shift Zh ξ) i j - F.mult s (shift Zh ξ') i j| ≤
      ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))*gz 2 N) *
        ∑ k ∈ U, (F.Bw s Zh (Icc F.α F.θ) i k + F.Bw s Zh (Icc F.α F.θ) j k) :=
  restore_mult_price s Zh ξ ξ' P Bs T pad Cf cf h hP hφ hχ hexp hξ hξ' i j U hi hj hU hR hτ hRf hRv hVU

end ChaosF.S6
