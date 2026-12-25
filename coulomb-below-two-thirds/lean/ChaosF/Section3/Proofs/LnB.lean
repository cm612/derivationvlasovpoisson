module

public import ChaosF.Section3.SparseDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Exponential

/-! # Part F, Section 3: the exponential weights of the local line action (prefix `la_`, file LnB)

Parameters `H V a : ℝ` (`H, V > 0`), a centre `c : Phase`, a time `t`. For `z = (x, v)`:
`P = V⁻¹ • (mark(z).1 - c.1)`, `Q = V⁻¹ • (v - c.2)`, `Σ = √(1 + |P|² + |Q|²)`,
`χ_ϑ = exp(-ϑ Σ)`, and `la_grad = (ϑ/V) (χ_ϑ/Σ) • (κ P - Q)` with `κ = (t - a)/H`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

/-- The scaled position offset `P` (the transported mark minus the centre, divided by `V`). -/
noncomputable def la_P (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : Pos :=
  V⁻¹ • ((mark H a t z).1 - c.1)

/-- The scaled velocity offset `Q`. -/
noncomputable def la_Q (V : ℝ) (c z : Phase) : Pos := V⁻¹ • (z.2 - c.2)

/-- `Σ = √(1 + |P|² + |Q|²)`. -/
noncomputable def la_Sig (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : ℝ :=
  √(1 + ‖la_P H V a c t z‖ ^ 2 + ‖la_Q V c z‖ ^ 2)

/-- The weight `χ_ϑ = exp(-ϑ Σ)`. -/
noncomputable def la_chi (ϑ H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : ℝ :=
  exp (-ϑ * la_Sig H V a c t z)

/-- The gradient `(ϑ/V)(χ_ϑ/Σ)(κ P - Q)`, `κ = (t-a)/H`. -/
noncomputable def la_grad (ϑ H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : Pos :=
  (ϑ / V * (la_chi ϑ H V a c t z / la_Sig H V a c t z)) •
    (((t - a) / H) • la_P H V a c t z - la_Q V c z)

lemma la_Sig_sq (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    la_Sig H V a c t z ^ 2 = 1 + ‖la_P H V a c t z‖ ^ 2 + ‖la_Q V c z‖ ^ 2 := by
  unfold la_Sig
  exact Real.sq_sqrt (by positivity)

lemma la_Sig_ge_one (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : 1 ≤ la_Sig H V a c t z := by
  unfold la_Sig
  have h0 : (1 : ℝ) ≤ 1 + ‖la_P H V a c t z‖ ^ 2 + ‖la_Q V c z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖la_P H V a c t z‖, sq_nonneg ‖la_Q V c z‖]
  have := Real.sqrt_le_sqrt h0
  rwa [Real.sqrt_one] at this

lemma la_P_le_Sig (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    ‖la_P H V a c t z‖ ≤ la_Sig H V a c t z := by
  have h := Real.abs_le_sqrt (x := ‖la_P H V a c t z‖) (y := 1 + ‖la_P H V a c t z‖ ^ 2 + ‖la_Q V c z‖ ^ 2)
    (by nlinarith [sq_nonneg ‖la_Q V c z‖])
  rw [abs_of_nonneg (norm_nonneg _)] at h
  exact h

lemma la_Q_le_Sig (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    ‖la_Q V c z‖ ≤ la_Sig H V a c t z := by
  have h := Real.abs_le_sqrt (x := ‖la_Q V c z‖) (y := 1 + ‖la_P H V a c t z‖ ^ 2 + ‖la_Q V c z‖ ^ 2)
    (by nlinarith [sq_nonneg ‖la_P H V a c t z‖])
  rw [abs_of_nonneg (norm_nonneg _)] at h
  exact h

/-- `exp` is Lipschitz in the sense `|e^b - e^a| ≤ |b - a| (e^a + e^b)`. -/
lemma la_exp_sub_le (a b : ℝ) : |exp b - exp a| ≤ |b - a| * (exp a + exp b) := by
  have ha := exp_pos a
  have hb := exp_pos b
  rcases le_total a b with h | h
  · have h1 := Real.add_one_le_exp (a - b)
    have h2 : exp b * exp (a - b) = exp a := by rw [← exp_add]; ring_nf
    have h3 : 0 ≤ b - a := by linarith
    rw [abs_of_nonneg (by linarith [exp_le_exp.mpr h]), abs_of_nonneg h3]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - exp (a - b) ≤ b - a by linarith) hb.le]
  · have h1 := Real.add_one_le_exp (b - a)
    have h2 : exp a * exp (b - a) = exp b := by rw [← exp_add]; ring_nf
    have h3 : 0 ≤ a - b := by linarith
    rw [abs_of_nonpos (show exp b - exp a ≤ 0 by linarith [exp_le_exp.mpr h]),
      abs_of_nonpos (show b - a ≤ 0 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - exp (b - a) ≤ a - b by linarith) ha.le]


/-- Derivative of the scaled offset `P` along a trajectory (`x' = v`, `v' = α`). -/
lemma la_P_hasDeriv {H V a : ℝ} {c : Phase} {S : Set ℝ} {x v α : ℝ → Pos} {s : ℝ}
    (hx : HasDerivWithinAt x (v s) S s) (hv : HasDerivWithinAt v (α s) S s) :
    HasDerivWithinAt (fun u => V⁻¹ • (H⁻¹ • (x u - (u - a) • v u) - c.1))
      (-((V⁻¹ * (H⁻¹ * (s - a))) • α s)) S s := by
  have h1 : HasDerivWithinAt (fun u : ℝ => u - a) 1 S s :=
    ((hasDerivAt_id s).sub_const a).hasDerivWithinAt
  have h2 := h1.smul hv
  have h4 := ((((hx.sub h2).const_smul H⁻¹).sub_const c.1)).const_smul V⁻¹
  have key : -((V⁻¹ * (H⁻¹ * (s - a))) • α s)
      = V⁻¹ • (H⁻¹ • (v s - ((s - a) • α s + (1 : ℝ) • v s))) := by module
  rw [key]
  convert h4 using 1

/-- Derivative of the scaled velocity offset `Q` along a trajectory. -/
lemma la_Q_hasDeriv {V : ℝ} {c : Phase} {S : Set ℝ} {v α : ℝ → Pos} {s : ℝ}
    (hv : HasDerivWithinAt v (α s) S s) :
    HasDerivWithinAt (fun u => V⁻¹ • (v u - c.2)) (V⁻¹ • α s) S s :=
  (hv.sub_const c.2).const_smul V⁻¹

/-- Derivative of the weight `χ_ϑ` along a trajectory `x' = v`, `v' = α`, with the time
dependence of the transported mark included. This is the chain rule behind `la_grad`. -/
lemma la_chi_hasDeriv (ϑ H V a : ℝ) (c : Phase) (hH : H ≠ 0) (hV : V ≠ 0)
    {S : Set ℝ} {x v α : ℝ → Pos} {s : ℝ}
    (hx : HasDerivWithinAt x (v s) S s) (hv : HasDerivWithinAt v (α s) S s) :
    HasDerivWithinAt (fun u => la_chi ϑ H V a c u (x u, v u))
      (inner ℝ (la_grad ϑ H V a c s (x s, v s)) (α s)) S s := by
  have hP : HasDerivWithinAt (fun u => la_P H V a c u (x u, v u))
      (-((V⁻¹ * (H⁻¹ * (s - a))) • α s)) S s := la_P_hasDeriv hx hv
  have hQ : HasDerivWithinAt (fun u => la_Q V c (x u, v u)) (V⁻¹ • α s) S s :=
    la_Q_hasDeriv hv
  have hS : HasDerivWithinAt (fun u => 1 + ‖la_P H V a c u (x u, v u)‖ ^ 2 + ‖la_Q V c (x u, v u)‖ ^ 2)
      (0 + 2 * inner ℝ (la_P H V a c s (x s, v s)) (-((V⁻¹ * (H⁻¹ * (s - a))) • α s))
        + 2 * inner ℝ (la_Q V c (x s, v s)) (V⁻¹ • α s)) S s :=
    ((hasDerivWithinAt_const s S (1 : ℝ)).add hP.norm_sq).add hQ.norm_sq
  have hpos : 1 + ‖la_P H V a c s (x s, v s)‖ ^ 2 + ‖la_Q V c (x s, v s)‖ ^ 2 ≠ 0 := by
    have := la_Sig_sq H V a c s (x s, v s)
    have h1 := la_Sig_ge_one H V a c s (x s, v s)
    nlinarith
  have hsq := hS.sqrt hpos
  have hexp := (hsq.const_mul (-ϑ)).exp
  refine hexp.congr_deriv ?_
  have hSg : la_Sig H V a c s (x s, v s) ≠ 0 := by
    have := la_Sig_ge_one H V a c s (x s, v s); positivity
  unfold la_grad la_chi
  unfold la_Sig at hSg ⊢
  simp only [real_inner_smul_left, real_inner_smul_right, inner_neg_right, inner_sub_left]
  field_simp
  ring


/-! ### Elementary bounds (B2) -/

lemma la_kappa_abs {t H a : ℝ} (hH : 0 < H) (hκ : |t - a| ≤ 3 * H) : |(t - a) / H| ≤ 3 := by
  rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
  linarith

lemma la_grad_norm_le (ϑ H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) (hϑ : 0 ≤ ϑ) (hV : 0 < V)
    (hH : 0 < H) (hκ : |t - a| ≤ 3 * H) :
    ‖la_grad ϑ H V a c t z‖ ≤ 4 * ϑ * la_chi ϑ H V a c t z / V := by
  have hSg := la_Sig_ge_one H V a c t z
  have hW : ‖((t - a) / H) • la_P H V a c t z - la_Q V c z‖ ≤ 4 * la_Sig H V a c t z := by
    calc ‖((t - a) / H) • la_P H V a c t z - la_Q V c z‖
        ≤ ‖((t - a) / H) • la_P H V a c t z‖ + ‖la_Q V c z‖ := norm_sub_le _ _
      _ = |(t - a) / H| * ‖la_P H V a c t z‖ + ‖la_Q V c z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 3 * la_Sig H V a c t z + la_Sig H V a c t z := by
          gcongr
          · exact la_kappa_abs hH hκ
          · exact la_P_le_Sig H V a c t z
          · exact la_Q_le_Sig H V a c t z
      _ = 4 * la_Sig H V a c t z := by ring
  unfold la_grad
  rw [norm_smul, Real.norm_of_nonneg (by have := exp_pos (-ϑ * la_Sig H V a c t z); unfold la_chi; positivity)]
  have hc : 0 ≤ la_chi ϑ H V a c t z := (exp_pos _).le
  have hS0 : 0 < la_Sig H V a c t z := by linarith
  calc ϑ / V * (la_chi ϑ H V a c t z / la_Sig H V a c t z) * ‖((t - a) / H) • la_P H V a c t z - la_Q V c z‖
      ≤ ϑ / V * (la_chi ϑ H V a c t z / la_Sig H V a c t z) * (4 * la_Sig H V a c t z) := by
        gcongr
    _ = 4 * ϑ * la_chi ϑ H V a c t z / V := by field_simp

/-- `Σ χ_1 ≤ χ_{1/2}` (the bound used for `Σ e^{-Σ} ≤ e^{-Σ/2}`). -/
lemma la_sig_chi_le (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    la_Sig H V a c t z * la_chi 1 H V a c t z ≤ la_chi (1 / 2) H V a c t z := by
  set S := la_Sig H V a c t z with hSdef
  have hS0 : 0 ≤ S := by linarith [la_Sig_ge_one H V a c t z]
  have hq := Real.quadratic_le_exp_of_nonneg (x := S / 2) (by linarith)
  have hE : exp (S / 2) ≥ S := by nlinarith [sq_nonneg (S - 2)]
  have hprod : exp (-(S / 2)) * exp (S / 2) = 1 := by rw [← exp_add]; simp
  have hEpos := exp_pos (S / 2)
  have hsE : S * exp (-(S / 2)) ≤ 1 := by
    nlinarith [exp_pos (-(S / 2)), mul_le_mul_of_nonneg_left hE (exp_pos (-(S / 2))).le]
  have hsplit : la_chi 1 H V a c t z = exp (-(S / 2)) * exp (-(S / 2)) := by
    unfold la_chi; rw [← exp_add]; congr 1; ring
  have heta : la_chi (1 / 2) H V a c t z = exp (-(S / 2)) := by
    unfold la_chi; congr 1; ring
  rw [hsplit, heta]
  have := exp_pos (-(S / 2))
  nlinarith [mul_le_mul_of_nonneg_left hsE this.le]

/-- `‖v - c.2‖ ≤ V Σ`. -/
lemma la_vel_le (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) (hV : 0 < V) :
    ‖z.2 - c.2‖ ≤ V * la_Sig H V a c t z := by
  have h := la_Q_le_Sig H V a c t z
  unfold la_Q at h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le)] at h
  have : ‖z.2 - c.2‖ = V * (V⁻¹ * ‖z.2 - c.2‖) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h hV.le

/-- The transported mark minus the centre is `V P` in its first component. -/
lemma la_mark_fst (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) (hV : V ≠ 0) :
    (mark H a t z).1 - c.1 = V • la_P H V a c t z := by
  unfold la_P
  rw [smul_smul, mul_inv_cancel₀ hV, one_smul]

/-- If the transported mark is far from the centre, then `Σ` is large. -/
lemma la_sig_of_far (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) (ρ : ℝ) (hV : 0 < V)
    (hfar : ρ * V < ‖mark H a t z - c‖) : ρ < la_Sig H V a c t z := by
  have hn : ‖mark H a t z - c‖ ≤ V * la_Sig H V a c t z := by
    rw [Prod.norm_def]
    apply max_le
    · show ‖(mark H a t z).1 - c.1‖ ≤ _
      rw [la_mark_fst H V a c t z hV.ne', norm_smul, Real.norm_of_nonneg hV.le]
      exact mul_le_mul_of_nonneg_left (la_P_le_Sig H V a c t z) hV.le
    · show ‖(mark H a t z).2 - c.2‖ ≤ _
      exact la_vel_le H V a c t z hV
  have : ρ * V < V * la_Sig H V a c t z := lt_of_lt_of_le hfar hn
  nlinarith


end ChaosF.Proofs
