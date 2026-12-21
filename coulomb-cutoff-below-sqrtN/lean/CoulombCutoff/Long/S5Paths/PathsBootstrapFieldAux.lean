module

public import CoulombCutoff.Long.S5Paths.FarField
public import CoulombCutoff.Long.S5Paths.SlowPartners
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- An exceptional set of small measure contributes at most its measure times the crude bound. -/
theorem pathsBootstrap_exception_integral {a b d M : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hM : 0 ≤ M) {S : Set ℝ} (hS : MeasurableSet S) (hvol : volume S ≠ ⊤)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hbound : ∀ t ∈ Set.Icc a b, g t ≤ M)
    (hgood : ∀ t ∈ Set.Icc a b, t ∉ S → g t ≤ d) :
    (∫ t in a..b, g t) ≤ (b - a) * d + M * (volume S).toReal := by
  let F : ℝ → ℝ := S.indicator (fun _ => M)
  have hF : IntervalIntegrable F volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      (continuous_const.intervalIntegrable a b)).indicator hS)
  calc
    _ ≤ ∫ t in a..b, d + F t := intervalIntegral.integral_mono_on hab hg
        ((continuous_const.intervalIntegrable a b).add hF) (fun t ht => by
      by_cases hs : t ∈ S
      · rw [show F t = M from Set.indicator_of_mem hs _]
        linarith only [hbound t ht, hd]
      · rw [show F t = 0 from Set.indicator_of_notMem hs _, add_zero]
        exact hgood t ht hs)
    _ = (b-a)*d + ∫ t in a..b, F t := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hF,
        intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      rw [intervalIntegral.integral_of_le hab, show F = S.indicator (fun _ => M) from rfl,
        setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right hvol) hM

/-- A pointwise bound on the far kernel bounds its empirical field uniformly. -/
theorem pathsBootstrap_far_error_bound {N : ℕ} (hN : 0 < N) (Z : Config N)
    (ω : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (Kε : Pos → Pos) (b t : ℝ)
    (i : Fin N) {K M : ℝ} (hK : 0 ≤ K) (hk : ∀ x, ‖farKernelLong χ Kε b x‖ ≤ K)
    (he : ‖selfField ω f t (Z i).1‖ ≤ M) :
    farError ω f χ Kε b t Z i ≤ K + M := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans_eq (by simp)
  have hsum : ‖∑ k ∈ Finset.univ.erase i, farKernelLong χ Kε b ((Z i).1 - (Z k).1)‖ ≤
      (N : ℝ) * K :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => hk ((Z i).1 - (Z k).1))).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hK))
  unfold farError
  refine (norm_sub_le _ _).trans (add_le_add ?_ he)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * K) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = _ := by field_simp

/-- Uniform-in-window integration of the far-field deviation from the Vlasov field. -/
theorem pathsBootstrap_far_integral {N : ℕ} {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hsol : IsClassicalVPSolution ω f) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {Kε : Pos → Pos} {ε C₀ : ℝ} (hK : IsCutoffKernel ω ε C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N)
    (b : ℝ) {a t ts d M : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ ts)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (i : Fin N)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) ts, farError ω f χ Kε b s (Φ s Z₀) i ≤ M) :
    let S := {s ∈ Set.Icc (0 : ℝ) ts | ∃ j, d < farError ω f χ Kε b s (Φ s Z₀) j}
    (∫ s in a..t, farError ω f χ Kε b s (Φ s Z₀) i) ≤ (t - a) * d + M * (volume S).toReal := by
  dsimp only
  let S := {s ∈ Set.Icc (0 : ℝ) ts | ∃ j, d < farError ω f χ Kε b s (Φ s Z₀) j}
  let g (j : Fin N) (s : ℝ) := farError ω f χ Kε b s (Φ s Z₀) j
  have hc (j : Fin N) : Continuous (fun r => Φ r Z₀ j) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) j).continuousAt)
  have hker : Continuous (farKernelLong χ Kε b) := by
    unfold farKernelLong
    exact hK.continuous.sub ((hχ.contDiff.continuous.comp
      ((continuous_const.mul continuous_norm).div_const b)).smul hK.continuous)
  have hg (j : Fin N) : Continuous (g j) := by
    have hsum : Continuous (fun r : ℝ => ∑ k ∈ Finset.univ.erase j,
        farKernelLong χ Kε b ((Φ r Z₀ j).1 - (Φ r Z₀ k).1)) :=
      continuous_finsetSum _ (fun k _ => hker.comp ((continuous_fst.comp (hc j)).sub
        (continuous_fst.comp (hc k))))
    exact ((hsum.const_smul ((N : ℝ)⁻¹)).sub (hsol.field_continuous.comp
      (continuous_id.prodMk (continuous_fst.comp (hc j))))).norm
  have hS : MeasurableSet S := by
    change MeasurableSet (Set.Icc (0 : ℝ) ts ∩ {s | ∃ j, d < g j s})
    rw [Set.ofPred_exists]
    exact measurableSet_Icc.inter (MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (hg j).measurable))
  have hSvol : volume S ≠ ⊤ := ne_of_lt
    ((measure_mono (show S ⊆ Set.Icc (0 : ℝ) ts from fun _ hs => hs.1)).trans_lt measure_Icc_lt_top)
  change (∫ s in a..t, g i s) ≤ _ + M * (volume S).toReal
  refine pathsBootstrap_exception_integral hat hd hM hS hSvol ((hg i).intervalIntegrable a t)
    (fun s hs => hbound s ⟨ha.trans hs.1, hs.2.trans ht⟩) ?_
  intro s hs hsn
  apply le_of_not_gt
  exact fun h => hsn ⟨⟨ha.trans hs.1, hs.2.trans ht⟩, i, h⟩

/-- Polynomial factors times an exponentially small exceptional duration are negligible at
the tracking scale. Neither the good threshold nor the crude bound need be optimal. -/
theorem pathsBootstrap_field_budget {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (D K : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      D * lScale N ^ (-(rangeOf β).eFar) +
        K * lScale N ^ (25 : ℝ) * Real.exp (-(c * (rangeOf β).Pcal N)) ≤ etaScale β N := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (36 : ℝ) c hc).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, h₁⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 * (K + 1))⁻¹ by positivity)))
  obtain ⟨N₂, h₂⟩ := lScale_rpow_eventually (e := 1) (by norm_num) (2 * D)
  refine ⟨max 2 (max N₁ N₂), fun N hN => ?_⟩
  let L := lScale N
  have hL : 1 < L := one_lt_lScale (show 2 ≤ N by omega)
  have hL0 : 0 < L := by linarith
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  have hq : QExp β ≤ 10.5 := by unfold QExp; linarith [hβ.1]
  have hη : L ^ (-(10.5 : ℝ)) ≤ etaScale β N := by
    rw [etaScale_eq β (show 0 < N by omega)]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  have hFar : (rangeOf β).eFar ≥ 11.5 := by
    rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
  have hgood : D * L ^ (-(rangeOf β).eFar) ≤ L ^ (-(10.5 : ℝ)) / 2 := by
    calc
      _ ≤ (L ^ (1 : ℝ) / 2) * L ^ (-(11.5 : ℝ)) :=
        mul_le_mul (by simpa only [Real.rpow_one] using (show D ≤ L / 2 by
          have hh := h₂ N (by omega)
          rw [Real.rpow_one] at hh
          linarith)) (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)) (by positivity) (by positivity)
      _ = (L ^ (1 : ℝ) * L ^ (-(11.5 : ℝ))) / 2 := by ring
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  have hP : L ≤ (rangeOf β).Pcal N := by
    rw [← Real.rpow_one L, PathRange.Pcal]
    apply Real.rpow_le_rpow_of_exponent_le hL.le
    rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
  have hprod : L ^ (36 : ℝ) * Real.exp (-(c * L)) < (2 * (K + 1))⁻¹ := by simpa [L, lScale, neg_mul] using h₁ N (by omega)
  have hfac : K * (L ^ (36 : ℝ) * Real.exp (-(c * L))) ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hprod.le hK
    have hm : K * (2 * (K + 1))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    exact hh.trans hm
  have hbad : K * L ^ (25 : ℝ) * Real.exp (-(c * (rangeOf β).Pcal N)) ≤ L ^ (-(10.5 : ℝ)) / 2 := by
    have hh := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hP hc.le))
    calc
      _ ≤ K * L ^ (25.5 : ℝ) * Real.exp (-(c * L)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)) hK) hh (Real.exp_pos _).le (by positivity)
      _ = K * (L ^ (36 : ℝ) * L ^ (-(10.5 : ℝ))) * Real.exp (-(c * L)) := by
        rw [← Real.rpow_add hL0]
        norm_num
      _ = (K * (L ^ (36 : ℝ) * Real.exp (-(c * L)))) * L ^ (-(10.5 : ℝ)) := by ring
      _ ≤ (1/2 : ℝ) * L ^ (-(10.5 : ℝ)) := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = _ := by ring
  have hh := add_le_add hgood hbad
  exact hh.trans (by linarith [hη])

end CoulombCutoff
