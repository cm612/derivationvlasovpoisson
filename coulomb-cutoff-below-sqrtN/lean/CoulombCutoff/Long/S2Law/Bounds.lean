module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Long.S2Law.BoundsAux
public import CoulombCutoff.Long.S2Law.VPBoundsLong

/-!
# Bounds on the solution on `[-1, T+1]` for rev3 data (R3.2.1, `eq:weight`)

Realises the paragraph "The reference density" of rev3 §2.1 before `eq:g` (L514-540; node B.2.9,
R3.2.1): for a datum of `eq:data` the global classical solution (cited from Graß/Horst,
L516-519) satisfies, with constants depending on `[-1, T+1]`: bounded field and spatial density,
`eq:weight` `W_t(x, v) ≍ W(x - tv, v) ≲ ⟨v⟩^{-n}`, and the regularity "recalled briefly" at
L526-540: `E_t ∈ C²` with bounded `∇E_t`, `∇²E_t`; a Hölder spatial density with bounded
gradient; a `C²` flow with bounded first and second derivatives and Hölder first derivatives; and
a weighted spatial `C^α` bound on `∇f_t`.

Lean form:
* `VPBoundsLong ω W n f φ T C α`: the list above for a solution `f`, its characteristics `φ` and
  all times in `[-1, T+1]` (the analogue of `VPBounds`, Stage A, for rev3 data), with
  `W_t = W ∘ φ_{0,t}`;
* `vp_bounds_long`: for every datum there are `C`, `α ∈ (0,1)` such that every classical solution
  with `f 0 = f_in` and every family of characteristics satisfies `VPBoundsLong`;
* `weight_bound`: `eq:weight` alone, `C⁻¹ W(x - tv, v) ≤ W_t(x, v) ≤ C W(x - tv, v)` and
  `W(x - tv, v) ≤ C ⟨v⟩^{-n}`.
Differs from the paper: the bounds are not cited but derived (the paper recalls them from
Graß/Horst and a sketch, L514-540), as for rev4 (D4, `vp_bounds_holds`); `f_in + |∇f_in| ≲ W`
is part of the conclusion `f_t ≤ C W_t`, `|∇f_t| ≤ C W_t` at `t = 0` and transported; the
constants depend on `ω, T` and the datum `(W, n, f_in)` only, not on `f`, `φ`; `α` is a single
common exponent (the paper's exponents are all "some positive"); "Hölder" is `HolderWith`.
Reuses `angleBr` (`⟨v⟩`) and `spatialDensity`, `selfField`.

`VPBoundsLong` and `vp_bounds_long` live in `VPBoundsLong.lean` (imported here) so that the
reference density can use them.

Main declarations: `weight_bound` (and, re-exported, `VPBoundsLong`, `vp_bounds_long`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:weight`** (rev3 L521-523, R3.2.1; B.2.9): `W_t(x, v) ≍ W(x - tv, v) ≲ ⟨v⟩^{-n}` for
`t ∈ [-1, T+1]`, with `W_t = W ∘ φ_{0,t}`; "the two arguments of `W` differ by a bounded amount". -/
theorem weight_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f →
      f 0 = fin → ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x v : Pos,
        C⁻¹ * W (x - t • v, v) ≤ W (φ 0 t (x, v)) ∧ W (φ 0 t (x, v)) ≤ C * W (x - t • v, v) ∧
        W (x - t • v, v) ≤ C * angleBr v ^ (-n) := by
  intro ω hω T hT W n fin hD
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨Cw, hCw⟩ := hD.W_grad
  obtain ⟨Cd, hCd⟩ := hD.W_decay
  set D := |C1| * (T + 2) * (T + 1) with hDdef
  set K := Real.exp (|Cw| * D) with hK
  have hK0 : 0 < K := Real.exp_pos _
  refine ⟨max K |Cd| + 1, by positivity, fun f hf h0 φ hφ t ht x v => ?_⟩
  have hVB := hV f hf h0 φ hφ
  have hE : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ y, ‖selfField ω f τ y‖ ≤ |C1| :=
    fun τ hτ y => (hVB.field_le τ hτ y).trans (le_abs_self _)
  have h0m : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hdist := char_free_dist_le hφ hE (abs_nonneg _) (by linarith) h0m ht (x, v)
  have htT : |t| ≤ T + 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hDb : ‖φ 0 t (x, v) - (x - t • v, v)‖ ≤ D := by
    refine hdist.trans ?_
    have : T + 1 - -1 = T + 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left htT (by positivity)
  have hH1 := harnack_of_grad_le hD.W_contDiff hD.W_pos hCw (x - t • v, v) (φ 0 t (x, v))
  have hH2 := harnack_of_grad_le hD.W_contDiff hD.W_pos hCw (φ 0 t (x, v)) (x - t • v, v)
  have hn1 : ‖φ 0 t (x, v) - (x - t • v, v)‖ ≤ D := hDb
  have hn2 : ‖(x - t • v, v) - φ 0 t (x, v)‖ ≤ D := by rwa [norm_sub_rev]
  have hKe1 : Real.exp (|Cw| * ‖φ 0 t (x, v) - (x - t • v, v)‖) ≤ K :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn1 (abs_nonneg _))
  have hKe2 : Real.exp (|Cw| * ‖(x - t • v, v) - φ 0 t (x, v)‖) ≤ K :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn2 (abs_nonneg _))
  have hWp := hD.W_pos (x - t • v, v)
  have hWq := hD.W_pos (φ 0 t (x, v))
  have hC : K ≤ max K |Cd| + 1 := by linarith [le_max_left K |Cd|]
  have hCpos : 0 < max K |Cd| + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hCpos]
    calc W (x - t • v, v) ≤ K * W (φ 0 t (x, v)) :=
          hH2.trans (mul_le_mul_of_nonneg_right hKe2 hWq.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hWq.le
  · calc W (φ 0 t (x, v)) ≤ K * W (x - t • v, v) :=
          hH1.trans (mul_le_mul_of_nonneg_right hKe1 hWp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hWp.le
  · refine (hCd (x - t • v, v)).trans ?_
    have hpos : 0 ≤ angleBr v ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have : Cd ≤ max K |Cd| + 1 := by linarith [le_abs_self Cd, le_max_right K |Cd|]
    exact mul_le_mul_of_nonneg_right this hpos

end CoulombCutoff
