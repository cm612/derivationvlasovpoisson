module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.Support.SupportWeights
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# H4 energy support: spatial-weight derivative

Partial proof support toward `trkH4_Yineq`: the derivative of the spatial weight
`𝒲_k = ∏ ⟨x_i⟩^{m(q-1)}` in one position and its logarithmic bound.  These are
the spatial terms in the H4 energy bracket.

Main declarations: `trkH4_Wcal_x_hasFDerivAt`, `trkH4_Wcal_x_gradient`,
`trkH4_Wcal_x_log_gradient`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Power factor `(1 + ‖x‖²)^c` used in `𝒲_k`. -/
private lemma trkH4_one_add_norm_sq_rpow_hasFDerivAt (c : ℝ) (x : Pos) :
    HasFDerivAt (fun y : Pos => (1 + ‖y‖ ^ 2) ^ c)
      (innerSL ℝ ((2 * c * (1 + ‖x‖ ^ 2) ^ (c - 1)) • x)) x := by
  have hq : HasFDerivAt (fun y : Pos => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)
    simpa using h
  have hpos : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h := hq.rpow_const (p := c) (Or.inl hpos)
  convert h using 1
  · ext u
    simp [innerSL_apply_apply]
    ring

/-- The product of all factors of `𝒲_k` except the `i`-th one. -/
noncomputable def trkH4_WcalOther (m : ℝ) (q : ℕ) {k : ℕ} (z : Fin k → Phase)
    (i : Fin k) : ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    (1 + ‖(z j).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)

/-- Splitting `𝒲_k` after replacing the `i`-th position. -/
lemma trkH4_Wcal_update_eq (m : ℝ) (q : ℕ) {k : ℕ} (z : Fin k → Phase)
    (i : Fin k) (x : Pos) :
    trkH4_Wcal m q k (Function.update z i (x, (z i).2)) =
      (1 + ‖x‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) * trkH4_WcalOther m q z i := by
  unfold trkH4_Wcal trkH4_WcalOther
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (f := fun j => (1 + ‖(Function.update z i (x, (z i).2) j).1‖ ^ 2) ^
      (m * ((q : ℝ) - 1) / 2)) (a := i) (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Derivative of `𝒲_k` with respect to the `i`-th position. -/
lemma trkH4_Wcal_x_hasFDerivAt (m : ℝ) (q : ℕ) {k : ℕ} (z : Fin k → Phase)
    (i : Fin k) :
    HasFDerivAt (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
      (innerSL ℝ (((2 * (m * ((q : ℝ) - 1) / 2) *
          (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2 - 1)) *
          trkH4_WcalOther m q z i) • (z i).1)) (z i).1 := by
  let c : ℝ := m * ((q : ℝ) - 1) / 2
  have hfun : (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
      = fun x => (1 + ‖x‖ ^ 2) ^ c * trkH4_WcalOther m q z i := by
    funext x
    exact trkH4_Wcal_update_eq m q z i x
  rw [hfun]
  have hpow := trkH4_one_add_norm_sq_rpow_hasFDerivAt c (z i).1
  have hmul := hpow.mul_const (trkH4_WcalOther m q z i)
  convert hmul using 1
  ext u
  simp [innerSL_apply_apply, c]
  ring

/-- Gradient form of `trkH4_Wcal_x_hasFDerivAt`. -/
lemma trkH4_Wcal_x_gradient (m : ℝ) (q : ℕ) {k : ℕ} (z : Fin k → Phase)
    (i : Fin k) :
    gradient (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
        (z i).1
      = ((2 * (m * ((q : ℝ) - 1) / 2) *
          (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2 - 1)) *
          trkH4_WcalOther m q z i) • (z i).1 := by
  unfold gradient
  rw [(trkH4_Wcal_x_hasFDerivAt m q z i).fderiv]
  exact (InnerProductSpace.toDual ℝ Pos).symm_apply_apply _

/-- Scalar-normalised `x_i`-gradient of `𝒲_k`: it equals
`m(q-1) ⟨x_i⟩^{-2} x_i`. -/
lemma trkH4_Wcal_x_log_gradient (m : ℝ) (q : ℕ) {k : ℕ} (z : Fin k → Phase)
    (i : Fin k) :
    (trkH4_Wcal m q k z)⁻¹ •
        gradient (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
          (z i).1
      = (m * ((q : ℝ) - 1) * (1 + ‖(z i).1‖ ^ 2)⁻¹) • (z i).1 := by
  have hpos : 1 + ‖(z i).1‖ ^ 2 > 0 := by positivity
  have hne : (1 + ‖(z i).1‖ ^ 2) ≠ 0 := hpos.ne'
  have hWpos : 0 < trkH4_Wcal m q k z :=
    VPFPChaos.Tracking.Support.trkSupport_trkH4_Wcal_pos m q k z
  have heq : 2 * (m * ((q : ℝ) - 1) / 2) *
        (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2 - 1) *
        trkH4_WcalOther m q z i
      = m * ((q : ℝ) - 1) * trkH4_Wcal m q k z * (1 + ‖(z i).1‖ ^ 2)⁻¹ := by
    have hW : trkH4_Wcal m q k z =
        (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) * trkH4_WcalOther m q z i := by
      have := trkH4_Wcal_update_eq m q z i (z i).1
      simpa using this
    have hrpow : (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) =
        (1 + ‖(z i).1‖ ^ 2) * (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2 - 1) := by
      calc
        (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)
            = (1 + ‖(z i).1‖ ^ 2) ^
                ((m * ((q : ℝ) - 1) / 2 - 1) + 1) := by
                congr 1; ring
        _ = (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2 - 1) *
              (1 + ‖(z i).1‖ ^ 2) ^ (1 : ℝ) := Real.rpow_add hpos _ _
        _ = (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2 - 1) *
              (1 + ‖(z i).1‖ ^ 2) := by rw [Real.rpow_one]
        _ = (1 + ‖(z i).1‖ ^ 2) *
              (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2 - 1) := mul_comm _ _
    rw [hW, hrpow]
    field_simp [hne]
  rw [trkH4_Wcal_x_gradient, smul_smul, heq]
  congr 1
  field_simp [hWpos.ne']

/-- Bound on one spatial-weight transport term:
`|⟨v_i, 𝒲_k^{-1} ∇_{x_i} 𝒲_k⟩| ≤ m(q-1) |v_i|` for `m ≥ 0`, `q ≥ 1`. -/
lemma trkH4_Wcal_x_log_inner_bound {m : ℝ} (hm : 0 ≤ m) {q : ℕ} (hq : 1 ≤ q)
    {k : ℕ} (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    |inner ℝ v ((trkH4_Wcal m q k z)⁻¹ •
      gradient (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
        (z i).1)|
      ≤ m * ((q : ℝ) - 1) * ‖v‖ := by
  rw [trkH4_Wcal_x_log_gradient]
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hc0 : 0 ≤ m * ((q : ℝ) - 1) * (1 + ‖(z i).1‖ ^ 2)⁻¹ := by positivity
  rw [real_inner_smul_right, abs_mul, abs_of_nonneg hc0]
  have hinner : |inner ℝ v (z i).1| ≤ ‖v‖ * ‖(z i).1‖ := abs_real_inner_le_norm v (z i).1
  have hratio : ‖(z i).1‖ * (1 + ‖(z i).1‖ ^ 2)⁻¹ ≤ 1 := by
    have hpos : 0 < 1 + ‖(z i).1‖ ^ 2 := by positivity
    rw [mul_inv_le_iff₀ hpos]
    nlinarith [sq_nonneg (‖(z i).1‖ - 1), norm_nonneg (z i).1]
  calc m * ((q : ℝ) - 1) * (1 + ‖(z i).1‖ ^ 2)⁻¹ * |inner ℝ v (z i).1|
      ≤ m * ((q : ℝ) - 1) * (1 + ‖(z i).1‖ ^ 2)⁻¹ *
          (‖v‖ * ‖(z i).1‖) := by
        gcongr
    _ = m * ((q : ℝ) - 1) * (‖(z i).1‖ * (1 + ‖(z i).1‖ ^ 2)⁻¹) * ‖v‖ := by ring
    _ ≤ m * ((q : ℝ) - 1) * 1 * ‖v‖ := by
        gcongr
    _ = m * ((q : ℝ) - 1) * ‖v‖ := by ring

/-- Scalar-division form of the spatial transport term, matching the H1 bracket. -/
lemma trkH4_Wcal_x_transport_bound {m : ℝ} (hm : 0 ≤ m) {q : ℕ} (hq : 1 ≤ q)
    {k : ℕ} (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    |inner ℝ v
        (gradient (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
          (z i).1) / trkH4_Wcal m q k z|
      ≤ m * ((q : ℝ) - 1) * ‖v‖ := by
  have heq : inner ℝ v
        (gradient (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
          (z i).1) / trkH4_Wcal m q k z
      = inner ℝ v ((trkH4_Wcal m q k z)⁻¹ •
          gradient (fun x : Pos => trkH4_Wcal m q k (Function.update z i (x, (z i).2)))
            (z i).1) := by
    rw [real_inner_smul_right, div_eq_mul_inv]
    ring
  rw [heq]
  exact trkH4_Wcal_x_log_inner_bound hm hq z i v

end VPFPChaos.Tracking.H4
