module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform mesh and Riemann sums

Blueprint `harness/blueprint/DYNKIN.md`, section D7 (mesh part). The mesh points
`t_m = s + m (t - s) / n` of `[s, t]` (`mesh`), their basic properties (`mesh_zero`, `mesh_last`,
`mesh_step`), and the Riemann lemma `tendsto_riemann_mesh`: for a bounded measurable `f` which is
continuous except at one point, the left-endpoint Riemann sums over the uniform mesh converge to
the integral.

The proof writes the left mesh point of `u` as `riemannPt`, which equals `a + h (⌈(u-a)/h⌉₊ - 1)`
with `h = (b-a)/n`; the Riemann sum is the integral of `f ∘ riemannPt`, and dominated convergence
applies since `riemannPt n u → u` for `u > a`.

Main declarations: `mesh`, `mesh_zero`, `mesh_last`, `mesh_step`, `coe_mesh`, `riemannPt`,
`tendsto_riemann_mesh`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open MeasureTheory Filter Topology
open scoped NNReal

/-- Mesh points `t_m = s + m (t - s) / n`. -/
noncomputable def mesh (s t : ℝ≥0) (n m : ℕ) : ℝ≥0 := s + (t - s) * m / n

/-- The first mesh point is `s`. -/
theorem mesh_zero (s t : ℝ≥0) (n : ℕ) : mesh s t n 0 = s := by
  simp [mesh]

/-- The last mesh point is `t` (for `n > 0` and `s ≤ t`). -/
theorem mesh_last (s t : ℝ≥0) {n : ℕ} (hn : 0 < n) (hst : s ≤ t) : mesh s t n n = t := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [mesh, mul_div_assoc, div_self hn', mul_one, add_tsub_cancel_of_le hst]

/-- Consecutive mesh points differ by the step `(t - s) / n`. -/
theorem mesh_step (s t : ℝ≥0) {n : ℕ} (hn : 0 < n) (hst : s ≤ t) (m : ℕ) :
    mesh s t n (m + 1) = mesh s t n m + (t - s) / n := by
  rw [mesh, mesh, Nat.cast_succ, mul_add, mul_one, add_div, add_assoc]

/-- The mesh points as real numbers. -/
theorem coe_mesh (s t : ℝ≥0) (hst : s ≤ t) (n m : ℕ) :
    ((mesh s t n m : ℝ≥0) : ℝ) = (s : ℝ) + ((t : ℝ) - s) / n * m := by
  simp only [mesh, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hst,
    NNReal.coe_natCast]
  ring

/-- The left mesh point (in `ℝ`) of the cell containing `u`, for the grid `a + k (b-a)/n`. -/
noncomputable def riemannPt (a b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  a + (b - a) / n * ((⌈(u - a) / ((b - a) / n)⌉₊ : ℕ) : ℝ) - (b - a) / n

theorem measurable_riemannPt (a b : ℝ) (n : ℕ) : Measurable (riemannPt a b n) := by
  unfold riemannPt
  fun_prop

/-- On the cell `(a + hm, a + h(m+1)]` the left point is `a + hm`. -/
theorem riemannPt_eq_of_mem {a b : ℝ} {n : ℕ} (hh : 0 < (b - a) / n) (m : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioc (a + (b - a) / n * m) (a + (b - a) / n * ((m + 1 : ℕ) : ℝ))) :
    riemannPt a b n u = a + (b - a) / n * m := by
  obtain ⟨hu1, hu2⟩ := hu
  push_cast at hu1 hu2
  have hx : ⌈(u - a) / ((b - a) / n)⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]
    constructor
    · simp only [Nat.succ_sub_one]
      rw [lt_div_iff₀ hh]
      push_cast
      linarith
    · push_cast
      rw [div_le_iff₀ hh]
      linarith
  unfold riemannPt
  rw [hx]
  push_cast
  ring

/-- The left points converge to `u` for `u > a`. -/
theorem tendsto_riemannPt {a b u : ℝ} (hab : a < b) (hu : a < u) :
    Tendsto (fun n : ℕ => riemannPt a b n u) atTop (𝓝 u) := by
  have hh0 : Tendsto (fun n : ℕ => (b - a) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (b - a)
  have hlo : Tendsto (fun n : ℕ => u - (b - a) / (n : ℝ)) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).sub hh0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hh : 0 < (b - a) / n := div_pos (by linarith) hnpos
    have hx : 0 ≤ (u - a) / ((b - a) / n) := div_nonneg (by linarith) hh.le
    have h1 := Nat.le_ceil ((u - a) / ((b - a) / n))
    have hmul : (b - a) / n * ((u - a) / ((b - a) / n)) = u - a := mul_div_cancel₀ _ hh.ne'
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    unfold riemannPt
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hh : 0 < (b - a) / n := div_pos (by linarith) hnpos
    have hx : 0 ≤ (u - a) / ((b - a) / n) := div_nonneg (by linarith) hh.le
    have h1 := Nat.ceil_lt_add_one hx
    have hmul : (b - a) / n * ((u - a) / ((b - a) / n)) = u - a := mul_div_cancel₀ _ hh.ne'
    have h2 := mul_le_mul_of_nonneg_left h1.le hh.le
    unfold riemannPt
    nlinarith

theorem measurable_piece_aux (a b : ℝ) (n : ℕ) : Measurable (fun u : ℝ => (b - a) / n) :=
  measurable_const

/-- Riemann sum of a bounded measurable function over the uniform grid equals the integral of the
composition with the left point map. -/
theorem sum_eq_integral_riemannPt {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ u, |f u| ≤ B) {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Finset.range n, (b - a) / n * f (a + (b - a) / n * m)
      = ∫ u in a..b, f (riemannPt a b n u) := by
  have hh : 0 < (b - a) / n := div_pos (by linarith) (Nat.cast_pos.2 hn)
  have hmeas : Measurable (fun u => f (riemannPt a b n u)) :=
    hf.comp (measurable_riemannPt a b n)
  have hint : ∀ (c d : ℝ), IntervalIntegrable (fun u => f (riemannPt a b n u)) volume c d := by
    intro c d
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => B) volume c d) hmeas.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by
      show ‖f (riemannPt a b n u)‖ ≤ B
      rw [Real.norm_eq_abs]
      exact hB _
  have hpiece : ∀ m ∈ Finset.range n,
      (b - a) / n * f (a + (b - a) / n * m)
        = ∫ u in (a + (b - a) / n * m)..(a + (b - a) / n * ((m + 1 : ℕ) : ℝ)),
            f (riemannPt a b n u) := by
    intro m _
    have hle : a + (b - a) / n * m ≤ a + (b - a) / n * ((m + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := mul_le_mul_of_nonneg_left this hh.le
      linarith
    have hcongr : ∫ u in (a + (b - a) / n * m)..(a + (b - a) / n * ((m + 1 : ℕ) : ℝ)),
        f (riemannPt a b n u)
        = ∫ _ in (a + (b - a) / n * m)..(a + (b - a) / n * ((m + 1 : ℕ) : ℝ)),
            f (a + (b - a) / n * m) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
      rw [Set.uIoc_of_le hle] at hu
      exact congrArg f (riemannPt_eq_of_mem hh m hu)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  have hP0 : a + (b - a) / n * ((0 : ℕ) : ℝ) = a := by simp
  have hPn : a + (b - a) / n * ((n : ℕ) : ℝ) = b := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [div_mul_cancel₀ _ hn']
    ring
  calc ∑ m ∈ Finset.range n, (b - a) / n * f (a + (b - a) / n * m)
      = ∑ m ∈ Finset.range n, ∫ u in (a + (b - a) / n * (m : ℝ))..
          (a + (b - a) / n * ((m + 1 : ℕ) : ℝ)), f (riemannPt a b n u) :=
        Finset.sum_congr rfl fun m hm => hpiece m hm
    _ = ∫ u in (a + (b - a) / n * ((0 : ℕ) : ℝ))..(a + (b - a) / n * ((n : ℕ) : ℝ)),
          f (riemannPt a b n u) :=
        intervalIntegral.sum_integral_adjacent_intervals
          (a := fun m : ℕ => a + (b - a) / n * (m : ℝ))
          (fun k _ => hint _ _)
    _ = ∫ u in a..b, f (riemannPt a b n u) := by rw [hP0, hPn]

/-- **Riemann lemma** (real version): for `f` bounded, measurable and continuous except at one
point, the left Riemann sums over the uniform grid of `[a,b]` converge to the integral. -/
theorem tendsto_riemann_real {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ u, |f u| ≤ B) (u0 : ℝ) (hcont : ∀ u, u ≠ u0 → ContinuousAt f u) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, (b - a) / n * f (a + (b - a) / n * m)) atTop
      (𝓝 (∫ u in a..b, f u)) := by
  have hlim : Tendsto (fun n : ℕ => ∫ u in a..b, f (riemannPt a b n u)) atTop
      (𝓝 (∫ u in a..b, f u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => (hf.comp (measurable_riemannPt a b n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun u _ => by
        show ‖f (riemannPt a b n u)‖ ≤ B
        rw [Real.norm_eq_abs]
        exact hB _)
      intervalIntegrable_const ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton u0)] with u hu hmem
    rw [Set.uIoc_of_le hab.le] at hmem
    have hne : u ≠ u0 := Set.mem_compl_singleton_iff.1 hu
    exact (hcont u hne).tendsto.comp (tendsto_riemannPt hab hmem.1)
  have hsum : (fun n : ℕ => ∫ u in a..b, f (riemannPt a b n u)) =ᶠ[atTop]
      (fun n : ℕ => ∑ m ∈ Finset.range n, (b - a) / n * f (a + (b - a) / n * m)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (sum_eq_integral_riemannPt hab f hf hB (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)).symm
  exact hlim.congr' hsum

/-- **Riemann lemma** (paper's form, `D7`): for `f` bounded, measurable and continuous except at
one point, the left-endpoint Riemann sums over the mesh of `[s,t]` converge to `∫_s^t f`. -/
theorem tendsto_riemann_mesh (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ u, |f u| ≤ B) (u0 : ℝ) (hcont : ∀ u, u ≠ u0 → ContinuousAt f u) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
      ((t - s : ℝ≥0) / n : ℝ) * f (mesh s t n m)) atTop (𝓝 (∫ u in (s : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_lt_of_le hst with h | h
  · subst h
    simp
  · have hlt : (s : ℝ) < t := by exact_mod_cast h
    refine Tendsto.congr (fun n => ?_) (tendsto_riemann_real hlt f hf hB u0 hcont)
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coe_mesh s t hst n m, NNReal.coe_sub hst]

end VPFPChaos.Dynkin
