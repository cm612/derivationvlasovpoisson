module

public import ChaosF.Section3.Proofs.MxLineE

/-! # Part F, Section 3: helpers for the mixed term `mx_ga_b4` (file F)

The diagonal of the second `v`-derivative of `fderiv_x mx_ga` at `v` is expressed through the
profile `r̃(s) = √s · r(s)` (smooth, compactly supported) and two profiles `F1`, `F2`. -/

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The profile `r̃(s) = √s · r(s)`. -/
noncomputable def mx_l4_rt (s : ℝ) : ℝ := √s * mx_r s

lemma mx_l4_rt_zero {s : ℝ} (hs : s ≤ 1 / 16) : mx_l4_rt s = 0 := by
  simp [mx_l4_rt, mx_r_zero_of_le hs]

lemma mx_l4_rt_contDiff : ContDiff ℝ (⊤ : ℕ∞) mx_l4_rt := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s < 1 / 16
  · have hev : mx_l4_rt =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact mx_l4_rt_zero (le_of_lt ht)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs (by norm_num)
    exact (Real.contDiffAt_sqrt hs0).mul mx_r_contDiff.contDiffAt

lemma mx_l4_rt_cs : HasCompactSupport mx_l4_rt := by
  refine HasCompactSupport.intro (K := Icc (1 / 16 : ℝ) 16) isCompact_Icc fun s hs => ?_
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with h | h
  · exact mx_l4_rt_zero h.le
  · simp [mx_l4_rt, mx_r_zero_of_ge h.le]

lemma mx_l4_rt_sq {U : ℝ} (hU : 0 < U) (v : Pos) :
    mx_r (‖v‖ ^ 2 / U ^ 2) * ‖v‖ = U * mx_l4_rt (‖v‖ ^ 2 / U ^ 2) := by
  have h1 : √(‖v‖ ^ 2 / U ^ 2) = ‖v‖ / U := by
    rw [← div_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg v) hU.le)]
  unfold mx_l4_rt
  rw [h1]
  have hUne : U ≠ 0 := hU.ne'
  field_simp

/-- The two profiles of the diagonal term: `H(v') = -(s2/hh) F1 - (s2/B') F2` for `v' ≠ 0`. -/
noncomputable def mx_l4_F1 (U hh B' : ℝ) (x v : Pos) : ℝ :=
  mx_l4_rt (‖v‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) *
    deriv mx_t1 (mx_sig x v / hh) * mx_t2 (mx_sig x v / B')

noncomputable def mx_l4_F2 (U hh B' : ℝ) (x v : Pos) : ℝ :=
  mx_l4_rt (‖v‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) *
    mx_t1 (mx_sig x v / hh) * deriv mx_t2 (mx_sig x v / B')

lemma mx_l4_H_eq (U hh B' s2 : ℝ) (x v : Pos) (hU : 0 < U) (hB : 0 < B') (hv : v ≠ 0) :
    fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v) x v =
      -(s2 / hh) * mx_l4_F1 U hh B' x v - (s2 / B') * mx_l4_F2 U hh B' x v := by
  rw [mx_lc_D_self U hh B' s2 x v hB hv]
  unfold mx_l4_F1 mx_l4_F2
  have key := mx_l4_rt_sq hU v
  have hsU : s2 / U * U = s2 := div_mul_cancel₀ s2 hU.ne'
  linear_combination
    (-(s2 / U) * (mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) * deriv mx_t1 (mx_sig x v / hh) *
      mx_t2 (mx_sig x v / B') / hh + mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) *
      mx_t1 (mx_sig x v / hh) * deriv mx_t2 (mx_sig x v / B') / B')) * key +
    (-(mx_l4_rt (‖v‖ ^ 2 / U ^ 2) * (mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) *
      deriv mx_t1 (mx_sig x v / hh) * mx_t2 (mx_sig x v / B') / hh +
      mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x v / hh) *
      deriv mx_t2 (mx_sig x v / B') / B'))) * hsU

lemma mx_l4_F1_zero {U hh B' : ℝ} (hB : 0 < B') (hhB : 1000 * B' ≤ hh) (x v : Pos)
    (hv : v ≠ 0) (hx : 3 * hh ≤ ‖x‖) : mx_l4_F1 U hh B' x v = 0 := by
  have hh0 : 0 < hh := by linarith
  by_contra hne
  have hO : mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) ≠ 0 := by
    intro h; apply hne; simp [mx_l4_F1, h]
  have hd : deriv mx_t1 (mx_sig x v / hh) ≠ 0 := by
    intro h; apply hne; simp [mx_l4_F1, h]
  have ht : mx_t2 (mx_sig x v / B') ≠ 0 := by
    intro h; apply hne; simp [mx_l4_F1, h]
  have h1 := mx_h_ne hO
  have hc : ¬ (mx_sig x v / hh < -2 ∨ -1 < mx_sig x v / hh) := fun h => hd (mx_t1_deriv_zero h)
  rw [not_or, not_lt, not_lt] at hc
  have h2 := mx_t2_ne ht
  have hσ1 : -2 * hh ≤ mx_sig x v := (le_div_iff₀ hh0).1 hc.1
  have hσ2 : mx_sig x v ≤ -1 * hh := (div_le_iff₀ hh0).1 hc.2
  have hσ3 : mx_sig x v < 60 * B' := (div_lt_iff₀ hB).1 h2
  have hn : ‖B'⁻¹ • mx_p x v‖ = ‖mx_p x v‖ / B' := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le)]; ring
  have h3 : (‖mx_p x v‖ / B') ^ 2 < 10000 := by rw [hn] at h1; linarith
  rw [div_pow, div_lt_iff₀ (by positivity)] at h3
  have hsq := mx_lc_sq_id (x := x) hv
  have hxn : (3 * hh) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hσsq : mx_sig x v ^ 2 ≤ 4 * hh ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ mx_sig x v + 2 * hh)
      (by linarith : (0 : ℝ) ≤ 2 * hh - mx_sig x v)]
  have hB2 : 10000 * B' ^ 2 ≤ hh ^ 2 / 10 := by nlinarith
  nlinarith

lemma mx_l4_F2_zero {U hh B' : ℝ} (hB : 0 < B') (hhB : 1000 * B' ≤ hh) (x v : Pos)
    (hv : v ≠ 0) (hx : 170 * B' ≤ ‖x‖) : mx_l4_F2 U hh B' x v = 0 := by
  have hh0 : 0 < hh := by linarith
  by_contra hne
  have hO : mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) ≠ 0 := by
    intro h; apply hne; simp [mx_l4_F2, h]
  have hd : deriv mx_t2 (mx_sig x v / B') ≠ 0 := by
    intro h; apply hne; simp [mx_l4_F2, h]
  have h1 := mx_h_ne hO
  have hbp : mx_bp (mx_sig x v / B') ≠ 0 := by
    intro h; apply hd; rw [mx_t2_deriv, h]; simp
  have hc : ¬ (mx_sig x v / B' ≤ -60 ∨ 60 ≤ mx_sig x v / B') := fun h => hbp (mx_bp_zero h)
  rw [not_or, not_le, not_le] at hc
  have hσ1 : -60 * B' < mx_sig x v := (lt_div_iff₀ hB).1 hc.1
  have hσ2 : mx_sig x v < 60 * B' := (div_lt_iff₀ hB).1 hc.2
  have hn : ‖B'⁻¹ • mx_p x v‖ = ‖mx_p x v‖ / B' := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le)]; ring
  have h3 : (‖mx_p x v‖ / B') ^ 2 < 10000 := by rw [hn] at h1; linarith
  rw [div_pow, div_lt_iff₀ (by positivity)] at h3
  have hsq := mx_lc_sq_id (x := x) hv
  have hxn : (170 * B') ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hσsq : mx_sig x v ^ 2 < 3600 * B' ^ 2 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < mx_sig x v + 60 * B')
      (by linarith : (0 : ℝ) < 60 * B' - mx_sig x v)]
  nlinarith

/-- Local smoothness of the two profiles at a point `v ≠ 0`. -/
lemma mx_l4_F_cd (U hh B' : ℝ) (x v : Pos) (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mx_l4_F1 U hh B' x) v ∧ ContDiffAt ℝ (⊤ : ℕ∞) (mx_l4_F2 U hh B' x) v := by
  have hpOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_p x y) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_p_contDiffAt x hw).contDiffWithinAt
  have hsOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_sig x y) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_sig_contDiffAt x hw).contDiffWithinAt
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_l4_rt (‖y‖ ^ 2 / U ^ 2)) {w : Pos | w ≠ 0} :=
    (mx_l4_rt_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)).contDiffOn
  have hO : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_h (‖B'⁻¹ • mx_p x y‖ ^ 2 / 50 ^ 2))
      {w : Pos | w ≠ 0} :=
    mx_O_contDiff.comp_contDiffOn (hpOn.const_smul B'⁻¹)
  have hT1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_t1 (mx_sig x y / hh)) {w : Pos | w ≠ 0} :=
    mx_t1_contDiff.comp_contDiffOn (hsOn.div_const hh)
  have hT2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_t2 (mx_sig x y / B')) {w : Pos | w ≠ 0} :=
    mx_t2_contDiff.comp_contDiffOn (hsOn.div_const B')
  have hD1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => deriv mx_t1 (mx_sig x y / hh)) {w : Pos | w ≠ 0} :=
    (contDiff_infty_iff_deriv.1 mx_t1_contDiff).2.comp_contDiffOn (hsOn.div_const hh)
  have hD2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => deriv mx_t2 (mx_sig x y / B')) {w : Pos | w ≠ 0} :=
    (contDiff_infty_iff_deriv.1 mx_t2_contDiff).2.comp_contDiffOn (hsOn.div_const B')
  have hU := isOpen_ne.mem_nhds hv
  exact ⟨(((hR.mul hO).mul hD1).mul hT2).contDiffAt hU, (((hR.mul hO).mul hT1).mul hD2).contDiffAt hU⟩

/-- Linear combinations: the norm of the second derivative. -/
lemma mx_l4_comb {f g : Pos → ℝ} {v : Pos} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f v)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g v) (a b : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => a * f y + b * g y) v‖ ≤
      |a| * ‖iteratedFDeriv ℝ n f v‖ + |b| * ‖iteratedFDeriv ℝ n g v‖ := by
  have hf' : ContDiffAt ℝ n f v := hf.of_le (by exact_mod_cast le_top)
  have hg' : ContDiffAt ℝ n g v := hg.of_le (by exact_mod_cast le_top)
  have e : (fun y => a * f y + b * g y) = (fun y => a • f y) + (fun y => b • g y) := by
    funext y; simp [smul_eq_mul]
  rw [e, iteratedFDeriv_add_apply (hf'.const_smul a) (hg'.const_smul b)]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [mx_smul_norm hf a n, mx_smul_norm hg b n]

/-- Applied second derivative. -/
lemma mx_l4_app2 (f : Pos → ℝ) (v k l : Pos) :
    ‖iteratedFDeriv ℝ 2 f v ![k, l]‖ ≤ ‖iteratedFDeriv ℝ 2 f v‖ * ‖k‖ * ‖l‖ := by
  have h := (iteratedFDeriv ℝ 2 f v).le_opNorm ![k, l]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  simpa [mul_assoc] using h

/-- Applied first derivative. -/
lemma mx_l4_app1 (f : Pos → ℝ) (v k : Pos) :
    ‖fderiv ℝ f v k‖ ≤ ‖iteratedFDeriv ℝ 1 f v‖ * ‖k‖ := by
  have h := (iteratedFDeriv ℝ 1 f v).le_opNorm (fun _ : Fin 1 => k)
  rw [iteratedFDeriv_one_apply] at h
  simpa using h

lemma mx_l4_K : ∃ K : ℝ,
    (∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_l4_rt y‖ ≤ K) ∧
    (∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i (deriv mx_t1) y‖ ≤ K) ∧
    (∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t1 y‖ ≤ K) ∧
    (∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t2 y‖ ≤ K) ∧
    (∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i (deriv mx_t2) y‖ ≤ K) ∧
    (∀ i : ℕ, i ≤ 3 → ∀ y : Pos,
      ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) y‖ ≤ K) := by
  obtain ⟨A1, h1⟩ := mx_le_cs_bdd mx_l4_rt_contDiff mx_l4_rt_cs
  obtain ⟨A2, h2⟩ := mx_le_cs_bdd (contDiff_infty_iff_deriv.1 mx_t1_contDiff).2 mx_t1_deriv_compact
  obtain ⟨A3, h3⟩ := mx_bdd_all mx_t1_contDiff mx_t1_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_t1_bounds y).1]; exact (mx_t1_bounds y).2)
  obtain ⟨A4, h4⟩ := mx_bdd_all mx_t2_contDiff mx_t2_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_t2_bounds y).1]; exact (mx_t2_bounds y).2)
  obtain ⟨A5, h5⟩ := mx_le_cs_bdd (contDiff_infty_iff_deriv.1 mx_t2_contDiff).2 mx_t2_deriv_compact
  obtain ⟨A6, h6⟩ := mx_O_bound
  have e1 := le_abs_self A1
  have e2 := le_abs_self A2
  have e3 := le_abs_self A3
  have e4 := le_abs_self A4
  have e5 := le_abs_self A5
  have e6 := le_abs_self A6
  have n1 := abs_nonneg A1
  have n2 := abs_nonneg A2
  have n3 := abs_nonneg A3
  have n4 := abs_nonneg A4
  have n5 := abs_nonneg A5
  have n6 := abs_nonneg A6
  refine ⟨|A1| + |A2| + |A3| + |A4| + |A5| + |A6|, fun i hi y => by linarith [h1 i hi y],
    fun i hi y => by linarith [h2 i hi y], fun i hi y => by linarith [h3 i hi y],
    fun i hi y => by linarith [h4 i hi y], fun i hi y => by linarith [h5 i hi y],
    fun i hi y => by linarith [h6 i hi y]⟩

/-- Outside the indicator, `x`-derivative of `mx_ga` in every direction vanishes near `v`. -/
lemma mx_l4_nS {U hh B' s2 : ℝ} (hU : 0 < U) (hB : 0 < B') (hh0 : 0 < hh) {x v : Pos}
    (hS : ¬ (U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B')) (y : Pos) :
    ∀ᶠ w in 𝓝 v, fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' w) x y = 0 := by
  filter_upwards [mx_le_nS_ev hU x v hS] with w hw
  rw [mx_lc_fderiv_x U hh B' s2 x y w hB]
  rcases hw with h | h | h | h | h
  · have hr : mx_r (‖w‖ ^ 2 / U ^ 2) = 0 :=
      mx_r_zero_of_le (by rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w])
    rw [hr]; simp
  · have hr : mx_r (‖w‖ ^ 2 / U ^ 2) = 0 :=
      mx_r_zero_of_ge (by rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg w])
    rw [hr]; simp
  · have hz' : 100 < ‖B'⁻¹ • mx_p x w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le), ← div_eq_inv_mul, lt_div_iff₀ hB]
      linarith
    have hO0 : mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) = 0 :=
      mx_h_zero (by rw [le_div_iff₀ (by norm_num)]; nlinarith)
    simp only [mx_le_fderiv_decomp, Fin.sum_univ_three, mx_le_Dc_zero 0 hz', mx_le_Dc_zero 1 hz',
      mx_le_Dc_zero 2 hz', hO0]
    simp
  · have hl : mx_sig x w / hh < -2 := by rw [div_lt_iff₀ hh0]; linarith
    simp [mx_t1_zero hl.le, mx_t1_deriv_zero (Or.inl hl)]
  · have hl : 60 ≤ mx_sig x w / B' := by rw [le_div_iff₀ hB]; linarith
    simp [mx_t2_zero hl, mx_t2_deriv, mx_bp_zero (Or.inr hl)]

end ChaosF.Proofs
