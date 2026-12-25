module

public import ChaosF.Section4.Proofs.RatioDwell

/-! # Dwell bound at the exterior cutoff for a reference pair -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

/-- Capping the reference separation below at the step radius gives the
same dwell estimate with the capped radius and its effective speed. -/
theorem out_imp_dwell (pad Cf cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → ∀ d : ℝ, I.d ≤ d →
      ∀ E : Env, E.Good pad Cf cf → I.InTime E.T → ∀ b : Bool, ∀ z z' : Phase,
        let y := max d (I.pr E b z z')
        let u := max (y / I.h) ‖z.2 - z'.2‖
        (∫ t in I.a..I.b, charge N / max d ‖(I.path E b t z).1 - (I.path E b t z').1‖ ^ 2) ≤
          32 * (charge N / (y * u)) := by
  obtain ⟨N₁, hsmall⟩ := ratio_small_steps Cf hCf
  obtain ⟨N₂, hcore⟩ := miss_core_small
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hN2 I hI d hid E hE ht b z z' y u
  obtain ⟨hh, hh1, hid₀, _, _⟩ := miss_step_scales I hN2 hI
  have hd := hid₀.trans_le hid
  obtain ⟨hsm1, hsm2⟩ := hsmall N (by omega) hN2 I hI
  have hεd : E.ε N ≤ d :=
    (hcore N (by omega) hN2 E.β hE.beta I hI).trans (by linarith only [hd,hid])
  have hy : 0 < y := hd.trans_le (le_max_left _ _)
  have hu : 0 < u := (div_pos hy hh).trans_le (le_max_left _ _)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  obtain ⟨_, _, hmin, _, hgap⟩ := ratio_time_gap_speed I E hE ht hN2 hh hh1 hsm1 hsm2 b z z'
  let ρ := fun t => max d ‖(I.path E b t z).1 - (I.path E b t z').1‖
  have hρ (t : ℝ) : ratioRho I E b z z' t ≤ ρ t := max_le_max hεd le_rfl
  have hyρ (t : ℝ) (ht' : t ∈ Icc I.a I.b) : y ≤ ρ t :=
    max_le (le_max_left _ _) ((hmin t ht').trans (hρ t))
  have hgapρ (t : ℝ) (ht' : t ∈ Icc I.a I.b) (s : ℝ) (hs : s ∈ Icc I.a I.b) :
      |t - s| ≤ 2 * (ρ t + ρ s) / u := by
    by_cases hvel : ‖z.2 - z'.2‖ ≤ y / I.h
    · have huEq : u = y / I.h := max_eq_left hvel
      have hts : |t - s| ≤ I.h := abs_le.mpr
        ⟨by linarith only [ht'.1, hs.2, ht.length], by linarith only [ht'.2, hs.1, ht.length]⟩
      refine hts.trans ((le_div_iff₀ hu).mpr ?_)
      rw [huEq, mul_div_cancel₀ _ hh.ne']
      linarith only [hyρ t ht', hyρ s hs, hy]
    · have huEq : I.pu E b z z' = u := by
        have hvel' := (lt_of_not_ge hvel).le
        have hle : I.pr E b z z' / I.h ≤ ‖z.2 - z'.2‖ :=
          (div_le_div_of_nonneg_right (le_max_right _ _ : I.pr E b z z' ≤ y) hh.le).trans hvel'
        unfold Step.pu u
        rw [max_eq_left hle, max_eq_right hvel']
      rw [← huEq]
      exact (hgap t ht' s hs).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (hρ t) (hρ s)) (by norm_num))
        (by rw [huEq]; exact hu.le))
  let ρc := fun t => ρ (max I.a (min t I.b))
  have hmem (t : ℝ) : max I.a (min t I.b) ∈ Icc I.a I.b :=
    ⟨le_max_left _ _, max_le ht.order (min_le_right _ _)⟩
  have hcont : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I E hE ht b z).fst.sub
      (ratio_path_cont I E hE ht b z').fst).norm
  have hc : Continuous ρc :=
    hcont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have heq (t : ℝ) (ht' : t ∈ Icc I.a I.b) : ρc t = ρ t := by
    simp [ρc, min_eq_left ht'.2, max_eq_right ht'.1]
  have hpos (t : ℝ) : 0 < ρc t := hy.trans_le (hyρ _ (hmem t))
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hc).bddAbove
  obtain ⟨J, hJ⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (Filter.eventually_gt_atTop (M / y))).exists
  have hmax (t : ℝ) (ht' : t ∈ Icc I.a I.b) : ρc t < 2 ^ J * y :=
    (hM ⟨t, ht', rfl⟩).trans_lt ((div_lt_iff₀ hy).mp hJ)
  have hgapc (t : ℝ) (ht' : t ∈ Icc I.a I.b) (s : ℝ) (hs : s ∈ Icc I.a I.b) :
      |t - s| ≤ 2 * (ρc t + ρc s) / u := by
    rw [heq t ht', heq s hs]
    exact hgapρ t ht' s hs
  have hBound := (ratio_real_dwell_bounds I.a I.b u 2 (charge N) y hu (by norm_num) hq hy J
    ρc hc hpos (fun t _ => hyρ _ (hmem t)) hmax hgapc).1
  change (∫ t in I.a..I.b, charge N / (ρ t) ^ 2) ≤ _
  rw [intervalIntegral.integral_of_le ht.order, ← integral_Icc_eq_integral_Ioc]
  have hIntegral : (∫ t in Icc I.a I.b, charge N / (ρ t) ^ 2) =
      ∫ t in Icc I.a I.b, charge N / (ρc t) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht'
    change charge N / (ρ t) ^ 2 = charge N / (ρc t) ^ 2
    rw [heq t ht']
  rw [hIntegral]
  exact hBound.trans (by
    rw [show 8 * (2 : ℝ) * charge N / (y * u) = 16 * (charge N / (y * u)) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem out_small_dwell (pad Cf cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N →
      ∀ E : Env, E.Good pad Cf cf → I.InTime E.T → ∀ b : Bool, ∀ z z' : Phase,
        ‖z.2‖ ≤ 2 * logScale N ^ 2 → ‖z'.2‖ ≤ 2 * logScale N ^ 2 →
        let y := max I.d (I.pr E b z z')
        let u := max (y / I.h) ‖z.2 - z'.2‖
        (∫ t in I.a..I.b, charge N / max I.d ‖(I.path E b t z).1 - (I.path E b t z').1‖ ^ 2) ≤
          32 * (charge N / (y * u)) := by
  obtain ⟨n,h⟩ := out_imp_dwell pad Cf cf hCf
  exact ⟨n,fun N hn hN I hs _ E hE ht b z w _ _ => h N hn hN I hs I.d le_rfl E hE ht b z w⟩

end ChaosF.Proofs
