module

public import VPFPChaos.Infra.Dynkin.Mesh
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Window averages and Lebesgue differentiation (freeze lemma)

Blueprint `harness/blueprint/GIRSANOV.md`, section "freeze": `winAvg T n f m` is the average of
`f` over the previous mesh interval `[t_{m-1}, t_m)` of the uniform mesh of `[0, T]` with `n`
steps (zero for `m = 0`).

Main declarations:
* `winAvg`: the window average.
* `coe_mesh_real`, `coe_mesh_div`: the mesh points of `[0, T]` as real numbers.
* `winAvg_real_bound`: the real estimate `|avg - f s| ≤ 4 ⨍_{B(s,2h)} |f - f s|` for a window
  `[b-h, b] ⊂ B(s, 2h)` with `b ≤ s < b + h`.
* `norm_winAvg_le`: the elementary bound `‖winAvg T n f m‖ ≤ B` when `‖f‖ ≤ B`.
* `winAvg_tendsto`: for almost every `s`, the window average at the mesh cell containing `s`
  tends to `f s` (Lebesgue differentiation along the left window).
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open MeasureTheory Filter Topology Metric
open scoped NNReal
open VPFPChaos.Dynkin

/-- Window average of `f` over the previous mesh interval `[t_{m-1}, t_m)`, `t_m = ⌊s/h⌋ h`;
zero on the first interval. -/
noncomputable def winAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0) (n : ℕ)
    (f : ℝ → E) (m : ℕ) : E :=
  if m = 0 then 0 else (((T / n : ℝ≥0) : ℝ))⁻¹ • ∫ u in (mesh 0 T n (m - 1) : ℝ)..(mesh 0 T n m : ℝ), f u

/-- The mesh points of `[0, T]` as real numbers. -/
theorem coe_mesh_real (T : ℝ≥0) (n m : ℕ) :
    ((mesh 0 T n m : ℝ≥0) : ℝ) = (T : ℝ) / n * m := by
  rw [coe_mesh 0 T (by positivity) n m]
  simp

/-- The mesh points of `[0, T]` as real numbers, with the step written as `((T / n : ℝ≥0) : ℝ)`. -/
theorem coe_mesh_div (T : ℝ≥0) (n m : ℕ) :
    ((mesh 0 T n m : ℝ≥0) : ℝ) = ((T / n : ℝ≥0) : ℝ) * m := by
  rw [coe_mesh_real, NNReal.coe_div, NNReal.coe_natCast]

/-- Real window estimate: if the window `[b-h, b]` lies in `[s-2h, s+2h]` (which holds when
`b ≤ s < b + h`), the window average of `f` differs from `f s` by at most `4` times the average of
`‖f - f s‖` over the ball `B(s, 2h)`. -/
theorem winAvg_real_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (s h b : ℝ) (hh : 0 < h)
    (hb : b ≤ s) (hb' : s < b + h) :
    ‖h⁻¹ • (∫ u in (b - h)..b, f u) - f s‖
      ≤ 4 * ⨍ y in closedBall s (2 * h), ‖f y - f s‖ := by
  have hfi : IntervalIntegrable f volume (b - h) b :=
    intervalIntegrable_iff.2 ((hf.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  have hfs : IntegrableOn (fun y => ‖f y - f s‖) (closedBall s (2 * h)) volume := by
    have h1 : IntegrableOn f (closedBall s (2 * h)) volume :=
      hf.integrableOn_isCompact (isCompact_closedBall s (2 * h))
    have h2 : IntegrableOn (fun _ : ℝ => f s) (closedBall s (2 * h)) volume :=
      (continuousOn_const).integrableOn_compact (isCompact_closedBall s (2 * h))
    exact (h1.sub h2).norm
  have e : ∫ u in (b - h)..b, (f u - f s) = (∫ u in (b - h)..b, f u) - h • f s := by
    rw [intervalIntegral.integral_sub hfi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => f s) volume (b - h) b),
      intervalIntegral.integral_const, show b - (b - h) = h by ring]
  have e2 : h⁻¹ • (∫ u in (b - h)..b, f u) - f s = h⁻¹ • ∫ u in (b - h)..b, (f u - f s) := by
    rw [e, smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  have hX : ‖∫ u in (b - h)..b, (f u - f s)‖ ≤ ∫ u in (b - h)..b, ‖f u - f s‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hmono : ∫ u in (b - h)..b, ‖f u - f s‖ ≤ ∫ y in closedBall s (2 * h), ‖f y - f s‖ := by
    rw [intervalIntegral.integral_of_le (by linarith : b - h ≤ b)]
    refine setIntegral_mono_set hfs (ae_of_all _ fun x => norm_nonneg _)
      (ae_of_all _ fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := hx
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith
  have hL : ‖h⁻¹ • (∫ u in (b - h)..b, f u) - f s‖
      ≤ h⁻¹ * ∫ y in closedBall s (2 * h), ‖f y - f s‖ := by
    rw [e2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
    exact mul_le_mul_of_nonneg_left (hX.trans hmono) (inv_nonneg.2 hh.le)
  have hvol : volume.real (closedBall s (2 * h)) = 4 * h := by
    rw [Real.volume_real_closedBall (by positivity)]
    ring
  rw [setAverage_eq, hvol, smul_eq_mul]
  have key : 4 * ((4 * h)⁻¹ * ∫ y in closedBall s (2 * h), ‖f y - f s‖)
      = h⁻¹ * ∫ y in closedBall s (2 * h), ‖f y - f s‖ := by
    field_simp
  rw [key]
  exact hL

/-- Elementary bound: if `‖f‖ ≤ B` everywhere, every window average has norm at most `B`. -/
theorem norm_winAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (T : ℝ≥0) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ‖winAvg T n f m‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases eq_or_ne T 0 with rfl | hT
  · unfold winAvg
    split_ifs <;> simp [hB0]
  · unfold winAvg
    split_ifs with hm
    · rw [norm_zero]
      exact hB0
    · have hh : 0 < ((T / n : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.2 (div_pos (pos_iff_ne_zero.2 hT) (Nat.cast_pos.2 hn))
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
      have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      have hlen : ((mesh 0 T n m : ℝ≥0) : ℝ) - ((mesh 0 T n (m - 1) : ℝ≥0) : ℝ)
          = ((T / n : ℝ≥0) : ℝ) := by
        rw [coe_mesh_div, coe_mesh_div, hc]
        ring
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (mesh 0 T n (m - 1) : ℝ)) (b := (mesh 0 T n m : ℝ)) (C := B)
        (f := f) (fun x _ => hB x)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
      have habs : |((mesh 0 T n m : ℝ≥0) : ℝ) - ((mesh 0 T n (m - 1) : ℝ≥0) : ℝ)|
          = ((T / n : ℝ≥0) : ℝ) := by
        rw [hlen, abs_of_pos hh]
      rw [habs] at hI
      calc ((T / n : ℝ≥0) : ℝ)⁻¹ * ‖∫ u in (mesh 0 T n (m - 1) : ℝ)..(mesh 0 T n m : ℝ), f u‖
          ≤ ((T / n : ℝ≥0) : ℝ)⁻¹ * (B * ((T / n : ℝ≥0) : ℝ)) :=
            mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hh.le)
        _ = B := by field_simp

/-- **Lebesgue differentiation along the left window**: for bounded measurable `f` and almost
every `s`, the previous-window average at the mesh interval containing `s` tends to `f s`. -/
theorem winAvg_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (T : ℝ≥0) :
    ∀ᵐ s : ℝ, 0 < s → s < T →
      Tendsto (fun n : ℕ => winAvg T n f (⌊s / ((T / n : ℝ≥0) : ℝ)⌋₊)) atTop (𝓝 (f s)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure ℝ)) hf 1]
    with s hs
  intro hs0 hsT
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le hs0 hsT.le
  have hHn : ∀ m : ℕ, ((T / m : ℝ≥0) : ℝ) = (T : ℝ) / m := fun m => by
    rw [NNReal.coe_div, NNReal.coe_natCast]
  have hlim : Tendsto (fun n : ℕ => (T : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have hδ : Tendsto (fun n : ℕ => 2 * ((T : ℝ) / n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hlim.const_mul 2
      rwa [mul_zero] at this
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      exact mul_pos two_pos (div_pos hTpos hnpos)
  have havg := hs (ι := ℕ) (l := atTop) (fun _ => s) (fun n : ℕ => 2 * ((T : ℝ) / n)) hδ
    (Eventually.of_forall fun n => by
      show s ∈ closedBall s (1 * (2 * ((T : ℝ) / n)))
      rw [one_mul]
      exact mem_closedBall_self (by positivity))
  have hbound : Tendsto (fun n : ℕ => 4 * ⨍ y in closedBall s (2 * ((T : ℝ) / n)), ‖f y - f s‖)
      atTop (𝓝 0) := by
    have := havg.const_mul 4
    rwa [mul_zero] at this
  have hev : ∀ᶠ n : ℕ in atTop, (T : ℝ) / n < s := hlim.eventually (gt_mem_nhds hs0)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hev, eventually_ge_atTop 1] with n hn1 hn2
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hh : 0 < (T : ℝ) / n := div_pos hTpos hnpos
  unfold winAvg
  rw [hHn n]
  have hk1 : 1 ≤ ⌊s / ((T : ℝ) / n)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hh, one_mul]; exact hn1.le)
  rw [if_neg (by omega), coe_mesh_real, coe_mesh_real]
  set h : ℝ := (T : ℝ) / n with hhdef
  have hkle : (⌊s / h⌋₊ : ℝ) * h ≤ s := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hs0.le hh.le))
  have hklt : s < ((⌊s / h⌋₊ : ℝ) + 1) * h :=
    (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (s / h))
  have hc : ((⌊s / h⌋₊ - 1 : ℕ) : ℝ) = (⌊s / h⌋₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [hc, show h * ((⌊s / h⌋₊ : ℝ) - 1) = h * (⌊s / h⌋₊ : ℝ) - h by ring]
  refine winAvg_real_bound hf s h (h * (⌊s / h⌋₊ : ℝ)) hh ?_ ?_
  · rw [mul_comm]
    exact hkle
  · linarith [show ((⌊s / h⌋₊ : ℝ) + 1) * h = h * (⌊s / h⌋₊ : ℝ) + h by ring]

end VPFPChaos.Girsanov
