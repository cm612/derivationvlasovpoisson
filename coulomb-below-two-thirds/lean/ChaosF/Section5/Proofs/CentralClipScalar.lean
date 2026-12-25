module
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

noncomputable def centralCapNorm {V : Type} [NormedAddCommGroup V] (x : V) : ℝ := min 1 ‖x‖
noncomputable def centralF1 (u : ℝ) : ℝ := min u (u^3)

theorem central_cap_nonneg {V : Type} [NormedAddCommGroup V] (x : V) : 0≤centralCapNorm x :=
  le_min zero_le_one (norm_nonneg _)

theorem central_cap_le_one {V : Type} [NormedAddCommGroup V] (x : V) : centralCapNorm x≤1 := min_le_left _ _

theorem central_cap_add {V : Type} [NormedAddCommGroup V] (x y : V) :
    centralCapNorm (x+y)≤centralCapNorm x+centralCapNorm y := by
  unfold centralCapNorm
  by_cases hx : 1≤‖x‖
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one (norm_nonneg _)))
  · by_cases hy : 1≤‖y‖
    · rw [min_eq_left hy]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one (norm_nonneg _)))
    · rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
      exact (min_le_right _ _).trans (norm_add_le _ _)

theorem central_cap_sum {ι V : Type} [NormedAddCommGroup V] (S : Finset ι) (a : ι→V) :
    centralCapNorm (∑ i∈S,a i)≤∑ i∈S,centralCapNorm (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [centralCapNorm]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (central_cap_add _ _).trans (add_le_add_right ih _)

theorem central_cap_sub_le {V : Type} [NormedAddCommGroup V] {x y : V} {R : ℝ} (h : ‖x-y‖≤R) :
    centralCapNorm x≤min 1 R+centralCapNorm y := by
  have h₁ := central_cap_add (x-y) y
  rw [sub_add_cancel] at h₁
  exact h₁.trans (add_le_add (min_le_min le_rfl h) le_rfl)

theorem central_F1_nonneg {u : ℝ} (hu : 0≤u) : 0≤centralF1 u := le_min hu (by positivity)

theorem central_F1_large {u : ℝ} (hu : 1/4≤u) : (1/64:ℝ)≤centralF1 u ∧ u≤16*centralF1 u := by
  have hu0 : 0≤u := by linarith
  have hcube : (1/4:ℝ)^3≤u^3 := pow_le_pow_left₀ (by norm_num) hu 3
  have hsq : (1/4:ℝ)^2≤u^2 := pow_le_pow_left₀ (by norm_num) hu 2
  unfold centralF1
  refine ⟨le_min (by linarith) (by linarith),?_⟩
  rcases le_total u (u^3) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_right hsq hu0]

/-- A selected edge with normalized norm at least 1/(2L) carries
enough square weight to pay its small residual increments. -/
theorem central_cap_large_edge {V : Type} [NormedAddCommGroup V] (x : V) (L : ℝ) (hL : 1≤L)
    (hx : 1/(2*L)≤‖x‖) :
    1≤4*L^2*(centralCapNorm x)^2 := by
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have h₁ : 1/(2*L)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₂ : 1/(2*L)≤centralCapNorm x := le_min h₁ hx
  have h₃ : (1/(2*L))^2≤(centralCapNorm x)^2 := pow_le_pow_left₀ (by positivity) h₂ 2
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0≤4*L^2 by positivity)
  have he : 4*L^2*(1/(2*L))^2=1 := by field_simp; norm_num
  rwa [he] at h₄

end ChaosF.Proofs
