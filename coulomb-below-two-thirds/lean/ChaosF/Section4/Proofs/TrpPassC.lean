module
public import ChaosF.Section4.Proofs.TrpPassB

/-! # `trp_pass_stmt`: the bound of one pair term by the kernel `trpV` (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

theorem trp_V_nonneg {N : ℕ} {I : Step N} {E : Env} {χ : ℝ → ℝ} {K : Pos → Pos} {back : Bool}
    {g : Phase → Phase → ℝ} (hh : 0 ≤ I.h) (z z' : Phase) : 0 ≤ trpV I E χ K back g z z' :=
  mul_nonneg hh (integral_nonneg fun t => norm_nonneg _)

theorem trp_W_nonneg {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 1 ≤ N) (I : Step N) (hh : 0 ≤ I.h) :
    0 ≤ trpW I E := by
  obtain ⟨hε0, _, hr0, _⟩ := trp_eps_facts hβ hN
  unfold trpW
  exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hh) (inv_nonneg.2 (sq_nonneg _)))
    (Real.rpow_nonneg (div_nonneg hε0.le hr0.le) _)

/-- **One pair term.** If the impulse at `(i,j)` is bounded by `s` for all times, the term is bounded by
`s` times the kernel `trpV`. -/
theorem trp_T_bound {N : ℕ} {E : Env} {pad Cf cf T CK : ℝ} {χ : ℝ → ℝ} {K : Pos → Pos}
    {g : Phase → Phase → ℝ} (hE : E.Good pad Cf cf) {I : Step N} (hχ : RadialCutoff χ)
    (hH : TrpHyp I E T CK K g) (hT : E.T = T) (hβ : BetaRange E.β) (hN : 1 ≤ N) (hC : 0 ≤ CK)
    (back : Bool) (Z : Config N) (i j : Fin N) (hh : 0 ≤ I.h) (s : ℝ)
    (hP : ∀ t ∈ Ioc I.a I.b, ‖trpP I E χ back ((univ.erase i).erase j) Z t i‖ ≤ s) :
    |trpT I E χ back (fun t => trpM I E χ K back g t (Z i) (Z j)) Z i j| ≤
      s * trpV I E χ K back g (Z i) (Z j) := by
  have htE : I.InTime E.T := by rw [hT]; exact hH.time
  obtain ⟨hε0, hε1, hr0, hrε⟩ := trp_eps_facts hβ hN
  obtain ⟨MB, hMB⟩ := trpM_bounded hE htE hχ back hH.kernel hC hε0 hε1 hr0 hrε hH.bound
  have hmeas : ∀ z z' : Phase, Measurable (fun t => trpM I E χ K back g t z z') := fun z z' =>
    (trpM_meas hE htE hχ back hH.meas).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hintM : Integrable (fun t => ‖trpM I E χ K back g t (Z i) (Z j)‖) (trpNu I) := by
    refine (integrable_const MB).mono' (hmeas (Z i) (Z j)).norm.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [norm_norm]
    exact hMB t _ _
  have hae0 : ∀ᵐ t ∂(trpNu I), t ∈ Ioc I.a I.b := ae_restrict_mem measurableSet_Ioc
  have hae : ∀ᵐ t ∂(trpNu I), ‖trpM I E χ K back g t (Z i) (Z j) (trpP I E χ back ((univ.erase i).erase j) Z t i)‖
      ≤ s * ‖trpM I E χ K back g t (Z i) (Z j)‖ := by
    filter_upwards [hae0] with t ht'
    calc ‖trpM I E χ K back g t (Z i) (Z j) (trpP I E χ back ((univ.erase i).erase j) Z t i)‖
        ≤ ‖trpM I E χ K back g t (Z i) (Z j)‖ * ‖trpP I E χ back ((univ.erase i).erase j) Z t i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖trpM I E χ K back g t (Z i) (Z j)‖ * s := mul_le_mul_of_nonneg_left (hP t ht') (norm_nonneg _)
      _ = s * ‖trpM I E χ K back g t (Z i) (Z j)‖ := mul_comm _ _
  have hnorm : ‖∫ t, trpM I E χ K back g t (Z i) (Z j) (trpP I E χ back ((univ.erase i).erase j) Z t i)
      ∂(trpNu I)‖ ≤ ∫ t, s * ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I) :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) (hintM.const_mul s) hae)
  have hint : ∫ t, s * ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I)
      = s * ∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I) := integral_const_mul _ _
  unfold trpT trpV
  dsimp only
  rw [abs_mul, abs_of_nonneg hh]
  have h1 : |∫ t, trpM I E χ K back g t (Z i) (Z j) (trpP I E χ back ((univ.erase i).erase j) Z t i)
      ∂(trpNu I)| ≤ s * ∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I) := by
    rw [← Real.norm_eq_abs]
    exact hnorm.trans hint.le
  calc I.h * |∫ t, trpM I E χ K back g t (Z i) (Z j) (trpP I E χ back ((univ.erase i).erase j) Z t i)
      ∂(trpNu I)| ≤ I.h * (s * ∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I)) :=
        mul_le_mul_of_nonneg_left h1 hh
    _ = s * (I.h * ∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I)) := by ring

end ChaosF.Proofs
