module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S1Intro.Occupation

/-!
# Auxiliary lemmas for `weight_bound` (rev3 `eq:weight`)

Harnack inequality for a weight with `|∇W| ≤ C W`, and the displacement of a Vlasov
characteristic from the free flow when the field is bounded.
-/

@[expose] public section

namespace CoulombCutoff

open Set

/-- Harnack inequality from `|∇W| ≤ C W`: `W z' ≤ e^{|C| ‖z' - z‖} W z`. -/
theorem harnack_of_grad_le {W : Phase → ℝ} (hW : ContDiff ℝ 2 W) (hpos : ∀ z, 0 < W z) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ W z‖ ≤ C * W z) (z z' : Phase) :
    W z' ≤ Real.exp (|C| * ‖z' - z‖) * W z := by
  have hd : ∀ x, HasFDerivAt (fun x => Real.log (W x)) ((W x)⁻¹ • fderiv ℝ W x) x := fun x =>
    ((hW.differentiable (by norm_num)) x).hasFDerivAt.log (hpos x).ne'
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => Real.log (W x))
    (s := univ) (C := |C|) (fun x _ => (hd x).differentiableAt)
    (fun x _ => by
      rw [(hd x).fderiv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos x)]
      calc (W x)⁻¹ * ‖fderiv ℝ W x‖ ≤ (W x)⁻¹ * (C * W x) :=
            mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.2 (hpos x).le)
        _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ (hpos x).ne', one_mul]
        _ ≤ |C| := le_abs_self _)
    convex_univ (mem_univ z) (mem_univ z')
  have h1 : Real.log (W z') - Real.log (W z) ≤ |C| * ‖z' - z‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
  have h2 : Real.log (W z') ≤ |C| * ‖z' - z‖ + Real.log (W z) := by linarith
  calc W z' = Real.exp (Real.log (W z')) := (Real.exp_log (hpos z')).symm
    _ ≤ Real.exp (|C| * ‖z' - z‖ + Real.log (W z)) := Real.exp_le_exp.2 h2
    _ = _ := by rw [Real.exp_add, Real.exp_log (hpos z)]

variable {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}

/-- Displacement of the characteristic from the free flow, with `|E| ≤ C` on `[a, b]`,
`b - a ≥ 1`: `‖φ_{0,t}(x,v) - (x - t v, v)‖ ≤ C (b - a) |t|` for `0, t ∈ [a, b]`. -/
theorem char_free_dist_le (hφ : IsVlasovCharacteristic ω f φ) {a b C : ℝ}
    (hE : ∀ τ ∈ Icc a b, ∀ x, ‖selfField ω f τ x‖ ≤ C) (hC : 0 ≤ C) (hab : 1 ≤ b - a) {t : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (ht : t ∈ Icc a b) (z : Phase) :
    ‖φ 0 t z - (z.1 - t • z.2, z.2)‖ ≤ C * (b - a) * |t| := by
  have hv := char_snd_sub_le hφ hE ht h0 t z
  rw [hφ.self] at hv
  have hv' : ‖(φ 0 t z).2 - z.2‖ ≤ C * |t| := by simpa using hv
  have hd : ∀ r, HasDerivAt (fun r => (φ r t z).1 - (z.1 + (r - t) • z.2))
      ((φ r t z).2 - z.2) r := by
    intro r
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ r t z)).comp_hasDerivAt r (hφ.deriv t z r)
    have h3 := (((hasDerivAt_id r).sub_const t).smul_const z.2).const_add z.1
    have h2 : HasDerivAt (fun r : ℝ => z.1 + (r - t) • z.2) z.2 r := by simpa using h3
    exact h1.sub h2
  have hb : ∀ r ∈ uIcc t 0, ‖(φ r t z).2 - z.2‖ ≤ C * (b - a) := by
    intro r hr
    have hr' : r ∈ Icc a b := by
      rcases le_total t 0 with h | h
      · rw [uIcc_of_le h] at hr; exact ⟨ht.1.trans hr.1, hr.2.trans h0.2⟩
      · rw [uIcc_of_ge h] at hr; exact ⟨h0.1.trans hr.1, hr.2.trans ht.2⟩
    have := char_snd_sub_le hφ hE ht hr' t z
    rw [hφ.self] at this
    refine this.trans ?_
    have : |r - t| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hr'.1, hr'.2, ht.1, ht.2]
    exact mul_le_mul_of_nonneg_left this hC
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r => (φ r t z).1 - (z.1 + (r - t) • z.2)) (f' := fun r => (φ r t z).2 - z.2)
    (s := uIcc t 0) (x := t) (y := 0) (C := C * (b - a))
    (fun r _ => (hd r).hasDerivWithinAt) hb (convex_uIcc _ _) Set.left_mem_uIcc
    Set.right_mem_uIcc
  have hx : ‖(φ 0 t z).1 - (z.1 - t • z.2)‖ ≤ C * (b - a) * |t| := by
    have e : (φ 0 t z).1 - (z.1 + (0 - t) • z.2) = (φ 0 t z).1 - (z.1 - t • z.2) := by
      simp [sub_eq_add_neg]
    simp only [hφ.self, sub_self, add_zero, zero_smul, sub_zero, e] at hm
    simpa [mul_comm, abs_sub_comm] using hm
  have hv2 : ‖(φ 0 t z).2 - z.2‖ ≤ C * (b - a) * |t| := by
    refine hv'.trans ?_
    have : C * 1 ≤ C * (b - a) := mul_le_mul_of_nonneg_left hab hC
    nlinarith [abs_nonneg t]
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simpa [Prod.fst_sub] using hx
  · simpa [Prod.snd_sub] using hv2

end CoulombCutoff
