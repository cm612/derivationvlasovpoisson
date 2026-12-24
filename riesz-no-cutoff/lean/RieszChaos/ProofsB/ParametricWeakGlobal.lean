module

public import RieszChaos.ProofsB.ParametricWeak
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Global joint continuity of the differentiated interval integral

Variant of `m6_continuousOn_intervalIntegral_fderiv` on all of `ℝ × Phase`,
assuming joint continuity of `h` and a uniform bound on `fderiv (h s)` for all
real times `s` (no continuity of `fderiv (h s)` in `s`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology

namespace RieszChaos.ProofsB

local instance m6_finite_uIoc_g (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
  unfold Set.uIoc
  infer_instance

theorem m6_continuous_intervalIntegral_fderiv
    {h : ℝ → Phase → ℝ} {t₀ C : ℝ}
    (hh : Continuous fun p : ℝ × Phase => h p.1 p.2)
    (hdiff : ∀ s : ℝ, ContDiff ℝ 1 (fun z' => h s z'))
    (hbdd : ∀ s : ℝ, ∀ w : Phase,
      ‖fderiv ℝ (fun z' => h s z') w‖ ≤ C) :
    Continuous (fun p : ℝ × Phase =>
      ∫ s in t₀..p.1, fderiv ℝ (fun z' => h s z') p.2) := by
  set dh : ℝ → Phase → (Phase →L[ℝ] ℝ) :=
    fun s z => fderiv ℝ (fun z' => h s z') z with hdhdef
  have hmeas : Measurable (fun p : ℝ × Phase => dh p.1 p.2) :=
    measurable_fderiv_with_param (𝕜 := ℝ) hh
  have hmz : ∀ z : Phase, Measurable fun s : ℝ => dh s z := by
    intro z
    exact hmeas.comp (measurable_id.prodMk measurable_const)
  have hcont_s : ∀ s : ℝ, Continuous fun z : Phase => dh s z := by
    intro s
    exact (hdiff s).continuous_fderiv (by norm_num)
  have hdh_int : ∀ z : Phase, ∀ a b : ℝ,
      IntervalIntegrable (fun s : ℝ => dh s z) volume a b := by
    intro z a b
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound (hmz z).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun s => hbdd s z
  -- global continuity of `H (t,z) = ∫ s in 0..t, dh s z`
  have hHcont : Continuous (fun p : ℝ × Phase => ∫ s in (0 : ℝ)..p.1, dh s p.2) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    set t₀ : ℝ := p₀.1
    set z₀ : Phase := p₀.2
    let a : ℝ := min 0 t₀
    let b : ℝ := max 0 t₀
    have hab : a ≤ b := min_le_max
    let E : Phase → ℝ := fun z => ∫ s in a..b, ‖dh s z - dh s z₀‖
    have hEcont : Continuous E := by
      refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
        (F := fun z s => ‖dh s z - dh s z₀‖) (bound := fun _ => 2 * C)
        (a := a) (b := b) ?_ ?_ intervalIntegrable_const ?_
      · intro z
        have hm : Measurable fun s : ℝ => ‖dh s z - dh s z₀‖ :=
          ((hmz z).sub (hmz z₀)).norm
        exact hm.aestronglyMeasurable
      · intro z
        refine Filter.Eventually.of_forall fun s hs => ?_
        have h1 := hbdd s z
        have h2 := hbdd s z₀
        rw [norm_norm]
        calc ‖dh s z - dh s z₀‖ ≤ ‖dh s z‖ + ‖dh s z₀‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add h1 h2
          _ = 2 * C := by ring
      · refine Filter.Eventually.of_forall fun s hs => ?_
        have h := ((hcont_s s).sub
          (continuous_const : Continuous fun _ : Phase => dh s z₀)).norm
        simpa using h
    have hE0 : E z₀ = 0 := by
      have : (fun s : ℝ => ‖dh s z₀ - dh s z₀‖) = fun _ => (0 : ℝ) := by
        funext s; simp
      simp [E, this]
    have hlim1 : Tendsto (fun p : ℝ × Phase => C * |p.1 - t₀|) (𝓝 p₀) (𝓝 0) := by
      have hc : Continuous fun p : ℝ × Phase => C * |p.1 - t₀| :=
        continuous_const.mul ((continuous_fst.sub continuous_const).abs)
      have := hc.tendsto p₀
      have h0 : C * |t₀ - t₀| = 0 := by simp
      rwa [h0] at this
    have hlim2 : Tendsto (fun p : ℝ × Phase => E p.2) (𝓝 p₀) (𝓝 0) := by
      have := hEcont.tendsto p₀.2
      rw [hE0] at this
      exact this.comp (continuous_snd.tendsto p₀)
    have hlim : Tendsto (fun p : ℝ × Phase => C * |p.1 - t₀| + E p.2)
        (𝓝 p₀) (𝓝 0) := by
      simpa using hlim1.add hlim2
    have hbound : ∀ p : ℝ × Phase,
        ‖(∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s z₀)‖ ≤
          C * |p.1 - t₀| + E p.2 := by
      intro p
      have hsplit1 : (∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s p.2)
          = ∫ s in t₀..p.1, dh s p.2 :=
        intervalIntegral.integral_interval_sub_left (hdh_int p.2 0 p.1) (hdh_int p.2 0 t₀)
      have h1 : ‖(∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s p.2)‖ ≤
          C * |p.1 - t₀| := by
        rw [hsplit1]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s : ℝ => dh s p.2) (a := t₀) (b := p.1) (C := C)
          (fun s hs => hbdd s p.2)
        simpa using hb
      have hsplit2 : (∫ s in (0 : ℝ)..t₀, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s z₀)
          = ∫ s in (0 : ℝ)..t₀, (dh s p.2 - dh s z₀) := by
        rw [← intervalIntegral.integral_sub (hdh_int p.2 0 t₀) (hdh_int z₀ 0 t₀)]
      have h2 : ‖(∫ s in (0 : ℝ)..t₀, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s z₀)‖ ≤ E p.2 := by
        rw [hsplit2]
        by_cases ht : 0 ≤ t₀
        · have hnorm := intervalIntegral.norm_integral_le_integral_norm
            (μ := volume) (f := fun s : ℝ => dh s p.2 - dh s z₀) ht
          have hEeq : E p.2 = ∫ s in (0 : ℝ)..t₀, ‖dh s p.2 - dh s z₀‖ := by
            simp [E, a, b, min_eq_left ht, max_eq_right ht]
          rw [hEeq]
          exact hnorm
        · push Not at ht
          have hsymm : (∫ s in (0 : ℝ)..t₀, (dh s p.2 - dh s z₀))
              = -∫ s in t₀..0, (dh s p.2 - dh s z₀) := by
            simpa using (intervalIntegral.integral_symm (a := t₀) (b := 0)
              (f := fun s : ℝ => dh s p.2 - dh s z₀))
          rw [hsymm, norm_neg]
          have hnorm := intervalIntegral.norm_integral_le_integral_norm
            (μ := volume) (f := fun s : ℝ => dh s p.2 - dh s z₀) ht.le
          have hEeq : E p.2 = ∫ s in t₀..0, ‖dh s p.2 - dh s z₀‖ := by
            simp [E, a, b, min_eq_right ht.le, max_eq_left ht.le]
          rw [hEeq]
          exact hnorm
      calc ‖(∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s z₀)‖
          = ‖((∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s p.2)) +
              ((∫ s in (0 : ℝ)..t₀, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s z₀))‖ := by
              congr 1; abel
        _ ≤ ‖(∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s p.2)‖ +
              ‖(∫ s in (0 : ℝ)..t₀, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s z₀)‖ :=
              norm_add_le _ _
        _ ≤ C * |p.1 - t₀| + E p.2 := add_le_add h1 h2
    have hzero : Tendsto (fun p : ℝ × Phase =>
        ‖(∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s z₀)‖) (𝓝 p₀) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun p => norm_nonneg _) hbound
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hzero
  -- subtraction of the t₀-independent integral
  have hfixed : Continuous fun z : Phase => ∫ s in (0 : ℝ)..t₀, dh s z := by
    refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
      (F := fun z s => dh s z) (bound := fun _ => C) (a := 0) (b := t₀) ?_ ?_ ?_ ?_
    · intro z
      exact (hmz z).aestronglyMeasurable
    · intro z
      exact Filter.Eventually.of_forall fun s hs => hbdd s z
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun s hs => ?_
      exact hcont_s s
  have hsub : (fun p : ℝ × Phase => ∫ s in t₀..p.1, dh s p.2)
      = fun p : ℝ × Phase => (∫ s in (0 : ℝ)..p.1, dh s p.2) -
          (∫ s in (0 : ℝ)..t₀, dh s p.2) := by
    funext p
    exact (intervalIntegral.integral_interval_sub_left
      (hdh_int p.2 0 p.1) (hdh_int p.2 0 t₀)).symm
  rw [hsub]
  exact hHcont.sub (hfixed.comp continuous_snd)

end RieszChaos.ProofsB
