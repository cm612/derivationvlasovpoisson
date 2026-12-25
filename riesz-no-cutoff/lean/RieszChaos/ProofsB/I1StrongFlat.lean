module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import RieszChaos.Variants.ZeroDensityDefs

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Real BigOperators

namespace RieszChaos.I1

open RieszChaos

/-- A strong profile is in particular a flat profile. -/
theorem strongProfile_to_flatProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : StrongProfile α T f) : FlatProfile α T f := by
  have hbase : BaseProfile α T f := h.toBaseProfile
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hpos0 : ∀ z : Phase, 0 < f 0 z := fun z => hbase.positive 0 h0 z
  let logf0 : Phase → ℝ := fun z => Real.log (f 0 z)
  have hlog_top : ContDiff ℝ (⊤ : ℕ∞) logf0 := hbase.log_contDiff 0 h0
  have hfun : (Real.exp ∘ logf0) = f 0 := by
    funext z
    exact Real.exp_log (hpos0 z)
  -- derivative bounds of `log f_0` for positive orders
  have hderiv : ∀ i : ℕ, 1 ≤ i → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ i logf0 z‖ ≤ C := by
    intro i hi
    obtain ⟨C, hC0, hC⟩ := h.strong_log_derivatives.bound i hi
    refine ⟨C, hC0, fun z => ?_⟩
    simpa [logf0] using hC 0 h0 z
  -- uniform bound on `f_0`
  obtain ⟨M, hM0, hM⟩ := hbase.schwartz.bound 0 0
  let M0 : ℝ := max M 1
  have hM01 : 1 ≤ M0 := le_max_right _ _
  have hM0nonneg : 0 ≤ M0 := le_trans zero_le_one hM01
  have hMbound : ∀ z : Phase, f 0 z ≤ M0 := by
    intro z
    have hb := hM 0 h0 z
    have hnorm : ‖iteratedFDeriv ℝ 0 (f 0) z‖ ≤ M := by
      simpa using hb
    rw [norm_iteratedFDeriv_zero] at hnorm
    have hle : ‖f 0 z‖ ≤ M := hnorm
    rw [Real.norm_eq_abs, abs_of_pos (hpos0 z)] at hle
    exact hle.trans (le_max_left _ _)
  refine
    { hT := hbase.hT
      nonnegative := fun t ht z => le_of_lt (hbase.positive t ht z)
      classical := hbase.classical
      schwartz := hbase.schwartz
      initial_mass_one := hbase.initial_mass_one
      flat := ?_ }
  intro n hn ell hell
  have hell0 : 0 ≤ ell := hell.1.le
  -- choose the derivative constant `D` for `log f_0` up to order `n`
  let Ccoef : ℕ → ℝ := fun i =>
    if hi : 1 ≤ i then Classical.choose (hderiv i hi) else 0
  have hCcoef_nonneg : ∀ i : ℕ, 0 ≤ Ccoef i := by
    intro i
    unfold Ccoef
    by_cases hi : 1 ≤ i
    · rw [dif_pos hi]
      exact (Classical.choose_spec (hderiv i hi)).1
    · rw [dif_neg hi]
  have hCcoef_bound : ∀ i : ℕ, 1 ≤ i → ∀ z : Phase,
      ‖iteratedFDeriv ℝ i logf0 z‖ ≤ Ccoef i := by
    intro i hi z
    unfold Ccoef
    rw [dif_pos hi]
    exact (Classical.choose_spec (hderiv i hi)).2 z
  let D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), Ccoef i
  have hD1 : 1 ≤ D := by
    unfold D
    have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1), Ccoef i :=
      Finset.sum_nonneg fun i _ => hCcoef_nonneg i
    linarith
  have hD_le : ∀ i : ℕ, 1 ≤ i → i ≤ n → Ccoef i ≤ D := by
    intro i hi1 hin
    have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hin)
    have hle : Ccoef i ≤ ∑ j ∈ Finset.range (n + 1), Ccoef j :=
      Finset.single_le_sum (fun j _ => hCcoef_nonneg j) hmem
    unfold D
    linarith
  have hDpow : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ z : Phase,
      ‖iteratedFDeriv ℝ i logf0 z‖ ≤ D ^ i := by
    intro i hi1 hin z
    have h1 := hCcoef_bound i hi1 z
    have h2 : Ccoef i ≤ D ^ i := by
      have hle := hD_le i hi1 hin
      have hpow : D ≤ D ^ i := le_self_pow₀ hD1 (by omega)
      exact hle.trans hpow
    exact h1.trans h2
  refine ⟨(n.factorial : ℝ) * M0 ^ ell * D ^ n, by positivity, fun z => ?_⟩
  have hexp_norm : ∀ i : ℕ, i ≤ n →
      ‖iteratedFDeriv ℝ i Real.exp (logf0 z)‖ ≤ f 0 z := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp]
    rw [show logf0 z = Real.log (f 0 z) from rfl, Real.exp_log (hpos0 z)]
    rw [Real.norm_eq_abs, abs_of_pos (hpos0 z)]
  have hcomp := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
    (g := Real.exp) (f := logf0) Real.contDiff_exp hlog_top (by simp) z
    (C := f 0 z) (D := D) hexp_norm
    (fun i hi1 hin => hDpow i hi1 hin z)
  have hcomp_f : ‖iteratedFDeriv ℝ n (f 0) z‖ ≤
      (n.factorial : ℝ) * (f 0 z) * D ^ n := by
    rwa [hfun] at hcomp
  have hsplit : f 0 z = (f 0 z) ^ ell * (f 0 z) ^ (1 - ell) := by
    rw [← Real.rpow_add (hpos0 z)]
    have : ell + (1 - ell) = 1 := by ring
    rw [this, Real.rpow_one]
  have hpow_le : (f 0 z) ^ ell ≤ M0 ^ ell :=
    Real.rpow_le_rpow (hpos0 z).le (hMbound z) hell0
  have habsorb : f 0 z ≤ M0 ^ ell * (f 0 z) ^ (1 - ell) := by
    calc f 0 z = (f 0 z) ^ ell * (f 0 z) ^ (1 - ell) := hsplit
      _ ≤ M0 ^ ell * (f 0 z) ^ (1 - ell) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (hpos0 z).le _)
  have hstep : (n.factorial : ℝ) * (f 0 z) * D ^ n ≤
      (n.factorial : ℝ) * (M0 ^ ell * (f 0 z) ^ (1 - ell)) * D ^ n := by
    have hfac : 0 ≤ (n.factorial : ℝ) * D ^ n := by positivity
    calc (n.factorial : ℝ) * (f 0 z) * D ^ n =
        ((n.factorial : ℝ) * D ^ n) * (f 0 z) := by ring
      _ ≤ ((n.factorial : ℝ) * D ^ n) * (M0 ^ ell * (f 0 z) ^ (1 - ell)) :=
          mul_le_mul_of_nonneg_left habsorb hfac
      _ = (n.factorial : ℝ) * (M0 ^ ell * (f 0 z) ^ (1 - ell)) * D ^ n := by ring
  calc ‖iteratedFDeriv ℝ n (f 0) z‖
      ≤ (n.factorial : ℝ) * (f 0 z) * D ^ n := hcomp_f
    _ ≤ (n.factorial : ℝ) * (M0 ^ ell * (f 0 z) ^ (1 - ell)) * D ^ n := hstep
    _ = ((n.factorial : ℝ) * M0 ^ ell * D ^ n) * (f 0 z) ^ (1 - ell) := by ring

/-- `exists_flatProfile` reduces to `exists_strongProfile`. -/
theorem exists_flatProfile_of_exists_strongProfile (α : ℝ) (hα1 : 1 < α)
    (hα2 : α ≤ 2) (hstrong : ∃ (T : ℝ) (f : ℝ → Phase → ℝ),
      0 < T ∧ StrongProfile α T f) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ FlatProfile α T f := by
  obtain ⟨T, f, hT, hf⟩ := hstrong
  exact ⟨T, f, hT, strongProfile_to_flatProfile hf⟩

end RieszChaos.I1
