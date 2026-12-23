module

public import VPFPChaos.Stops.AngularDeriv
public import VPFPChaos.Stops.AngularAlgebra

/-!
# Pointwise bounds for the incoming test function (`VPFP-rev1.tex` L627-690)

Part 1: uniform bounds on the derivatives of the profile `h0`, and the slice derivatives of
`S(r,s) = r^γ h0(s/r^γ)`.
-/

@[expose] public section

namespace VPFPChaos

open Real CoulombCutoff

/-- A continuous function which is bounded outside `[1,2]` is bounded. -/
lemma bdd_of_outside {f : ℝ → ℝ} (hf : Continuous f) {K0 : ℝ}
    (h : ∀ t : ℝ, (t < 1 ∨ 2 < t) → |f t| ≤ K0) : ∃ K : ℝ, ∀ t, |f t| ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max K0 C, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
  · have := hC t ht
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_right _ _)
  · have h' : t < 1 ∨ 2 < t := by
      rcases le_or_gt 1 t with h1 | h1
      · right
        by_contra h2
        exact ht ⟨h1, not_lt.mp h2⟩
      · left; exact h1
    exact le_trans (h t h') (le_max_left _ _)

lemma deriv_angH0_of_lt {t : ℝ} (h : t < 1) : deriv angH0 t = 0 := by
  have hev : angH0 =ᶠ[nhds t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds h) (fun x hx => angH0_eq_one hx.le)
  rw [hev.deriv_eq, deriv_const]

lemma deriv_angH0_of_gt {t : ℝ} (h : 2 < t) : deriv angH0 t = 1 := by
  have hev : angH0 =ᶠ[nhds t] id :=
    Filter.eventually_of_mem (Ioi_mem_nhds h) (fun x hx => angH0_eq_self (le_of_lt hx))
  rw [hev.deriv_eq, deriv_id]

lemma deriv2_angH0_of_lt {t : ℝ} (h : t < 1) : deriv (deriv angH0) t = 0 := by
  have hev : deriv angH0 =ᶠ[nhds t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds h) (fun x hx => deriv_angH0_of_lt hx)
  rw [hev.deriv_eq, deriv_const]

lemma deriv2_angH0_of_gt {t : ℝ} (h : 2 < t) : deriv (deriv angH0) t = 0 := by
  have hev : deriv angH0 =ᶠ[nhds t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds h) (fun x hx => deriv_angH0_of_gt hx)
  rw [hev.deriv_eq, deriv_const]

lemma continuous_deriv_angH0 : Continuous (deriv angH0) :=
  (contDiff_angH0 (n := ⊤)).continuous_deriv (by exact_mod_cast le_top)

lemma continuous_deriv2_angH0 : Continuous (deriv (deriv angH0)) :=
  ((contDiff_infty_iff_deriv.mp (contDiff_angH0 (n := ⊤))).2).continuous_deriv
    (by exact_mod_cast le_top)

/-- The derivative of `h0` is bounded. -/
lemma angH0_deriv_bdd : ∃ K : ℝ, ∀ t, |deriv angH0 t| ≤ K :=
  bdd_of_outside continuous_deriv_angH0 (K0 := 1) (fun t ht => by
    rcases ht with h | h
    · rw [deriv_angH0_of_lt h]; simp
    · rw [deriv_angH0_of_gt h]; simp)

/-- The second derivative of `h0` is bounded. -/
lemma angH0_deriv2_bdd : ∃ K : ℝ, ∀ t, |deriv (deriv angH0) t| ≤ K :=
  bdd_of_outside continuous_deriv2_angH0 (K0 := 0) (fun t ht => by
    rcases ht with h | h
    · rw [deriv2_angH0_of_lt h]; simp
    · rw [deriv2_angH0_of_gt h]; simp)

/-- `|t h0'(t)| ≤ K h0(t)` for a uniform `K`. -/
lemma angH0_tderiv_bdd : ∃ K : ℝ, 1 ≤ K ∧ ∀ t, |t * deriv angH0 t| ≤ K * angH0 t := by
  have hcont : Continuous (fun t : ℝ => t * deriv angH0 t) :=
    continuous_id.mul continuous_deriv_angH0
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun t => ?_⟩
  have hK : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hh1 := one_le_angH0 t
  by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
  · have := hC t ht
    rw [Real.norm_eq_abs] at this
    have hCK : C ≤ max 1 C := le_max_right _ _
    calc |t * deriv angH0 t| ≤ C := this
      _ ≤ max 1 C := hCK
      _ ≤ max 1 C * angH0 t := le_mul_of_one_le_right (by linarith) hh1
  · rcases le_or_gt t 1 with h1 | h1
    · have ht1 : t < 1 ∨ t = 1 := by
        rcases lt_or_eq_of_le h1 with h | h
        · exact Or.inl h
        · exact Or.inr h
      rcases ht1 with h | h
      · rw [deriv_angH0_of_lt h]; simp only [mul_zero, abs_zero]
        exact mul_nonneg (by linarith) (by linarith)
      · exfalso; apply ht; subst h; exact ⟨le_refl _, by norm_num⟩
    · have h2 : 2 < t := by
        by_contra h2
        exact ht ⟨h1.le, not_lt.mp h2⟩
      rw [deriv_angH0_of_gt h2, angH0_eq_self h2.le, mul_one, abs_of_pos (by linarith)]
      exact le_mul_of_one_le_left (by linarith) hK

section Slices

lemma hasDerivAt_angH0 (t : ℝ) : HasDerivAt angH0 (deriv angH0 t) t :=
  ((contDiff_angH0 (n := ⊤)).differentiable (by simp)).differentiableAt.hasDerivAt

/-- `∂_s S = h0'(s/r^γ)`. -/
lemma hasDerivAt_angS_s {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (fun y => angS r y) (deriv angH0 (s / r ^ angGamma)) s := by
  have h1 : HasDerivAt (fun y : ℝ => y / r ^ angGamma) (1 / r ^ angGamma) s :=
    (hasDerivAt_id s).div_const _
  have h2 := (hasDerivAt_angH0 (s / r ^ angGamma)).comp s h1
  have h3 := h2.const_mul (r ^ angGamma)
  have hpos : r ^ angGamma ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  unfold angS
  exact h3.congr_deriv (by field_simp)

/-- `r ∂_r S = γ (S - s h0'(s/r^γ))`. -/
lemma hasDerivAt_angS_r {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (fun x => angS x s)
      (angGamma / r * (angS r s - s * deriv angH0 (s / r ^ angGamma))) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ angGamma) (angGamma * r ^ (angGamma - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hpos : r ^ angGamma ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have h2 : HasDerivAt (fun x : ℝ => s / x ^ angGamma)
      (-(s * (angGamma * r ^ (angGamma - 1))) / (r ^ angGamma) ^ 2) r := by
    have := (hasDerivAt_const r s).div h1 hpos
    convert this using 1
    ring
  have h3 := (hasDerivAt_angH0 (s / r ^ angGamma)).comp r h2
  have h4 := h1.mul h3
  have key : angGamma / r * (angS r s - s * deriv angH0 (s / r ^ angGamma))
      = angGamma * r ^ (angGamma - 1) * angH0 (s / r ^ angGamma)
        + r ^ angGamma * (deriv angH0 (s / r ^ angGamma)
          * (-(s * (angGamma * r ^ (angGamma - 1))) / (r ^ angGamma) ^ 2)) := by
    unfold angS
    rw [Real.rpow_sub_one hr.ne']
    field_simp
    ring
  rw [key]
  exact h4

/-- The cut `A = 8σr³/(3S)`, so that `Θ = d² + A`. -/
noncomputable def angA (σ r s : ℝ) : ℝ := 8 * σ * r ^ 3 / (3 * angS r s)

lemma angTheta_eq_add (d σ r s : ℝ) : angTheta d σ r s = d ^ 2 + angA σ r s := rfl

/-- `∂_s Θ = -A h0'/S`. -/
lemma hasDerivAt_angTheta_s {d σ r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (fun y => angTheta d σ r y)
      (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s) s := by
  have hS : angS r s ≠ 0 := (angS_pos hr s).ne'
  have h1 := (hasDerivAt_angS_s hr s).const_mul (3 : ℝ)
  have h2 := (hasDerivAt_const s (8 * σ * r ^ 3)).div h1 (by
    have := angS_pos hr s
    positivity)
  have h3 := h2.const_add (d ^ 2)
  unfold angTheta angA
  convert h3 using 1
  field_simp
  ring

/-- `∂_r Θ = A (3/r - γ(1 - s h0'/S)/r)`. -/
lemma hasDerivAt_angTheta_r {d σ : ℝ} {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (fun x => angTheta d σ x s)
      (angA σ r s * (3 / r - angGamma / r * (1 - s * deriv angH0 (s / r ^ angGamma) / angS r s)))
      r := by
  have hS : angS r s ≠ 0 := (angS_pos hr s).ne'
  have h1 := hasDerivAt_angS_r hr s
  have h2 := (hasDerivAt_const r (8 * σ)).mul ((hasDerivAt_id r).pow 3)
  have h3 := h2.div (h1.const_mul (3 : ℝ)) (by
    have := angS_pos hr s
    positivity)
  have h4 := h3.const_add (d ^ 2)
  refine h4.congr_deriv ?_
  unfold angA
  simp only [Pi.mul_apply, Pi.pow_apply, id, Nat.cast_ofNat]
  field_simp
  ring

end Slices

section Bounds

/-- `|s h0'(s/r^γ)| ≤ K S(r,s)` with a uniform `K`. -/
lemma exists_abs_s_h0'_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ r s : ℝ, 0 < r →
    |s * deriv angH0 (s / r ^ angGamma)| ≤ K * angS r s := by
  obtain ⟨K, hK1, hK⟩ := angH0_tderiv_bdd
  refine ⟨K, hK1, fun r s hr => ?_⟩
  have hpos : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  have hs : s * deriv angH0 (s / r ^ angGamma)
      = r ^ angGamma * ((s / r ^ angGamma) * deriv angH0 (s / r ^ angGamma)) := by
    field_simp
  have h := hK (s / r ^ angGamma)
  unfold angS
  rw [hs, abs_mul, abs_of_pos hpos]
  calc r ^ angGamma * |(s / r ^ angGamma) * deriv angH0 (s / r ^ angGamma)|
      ≤ r ^ angGamma * (K * angH0 (s / r ^ angGamma)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = K * (r ^ angGamma * angH0 (s / r ^ angGamma)) := by ring

/-- `|h0'| ≤ K` with a uniform `K`. -/
lemma exists_abs_h0'_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |deriv angH0 t| ≤ K := by
  obtain ⟨K, hK⟩ := angH0_deriv_bdd
  exact ⟨max K 0, le_max_right _ _, fun t => le_trans (hK t) (le_max_left _ _)⟩

lemma angA_nonneg {σ r s : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) : 0 ≤ angA σ r s := by
  unfold angA
  have := angS_pos hr s
  positivity

/-- `A ≤ (8σ/3) r^{23/8}`, since `S ≥ r^γ`. -/
lemma angA_le {σ r s : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) :
    angA σ r s ≤ 8 / 3 * σ * r ^ (23 / 8 : ℝ) := by
  have hpos : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  have h23 : r ^ (23 / 8 : ℝ) = r ^ (3 : ℝ) / r ^ angGamma := by
    rw [show (23 / 8 : ℝ) = (3 : ℝ) - angGamma by unfold angGamma; norm_num,
      Real.rpow_sub hr]
  have h3 : r ^ (3 : ℝ) = r ^ 3 := by exact_mod_cast Real.rpow_natCast r 3
  rw [h23, h3]
  unfold angA
  have hS := one_le_angS hr s
  have hSpos := angS_pos hr s
  rw [div_le_iff₀ (by positivity)]
  have : 8 * σ * r ^ 3 ≤ 8 / 3 * σ * (r ^ 3 / r ^ angGamma) * (3 * angS r s) := by
    rw [show 8 / 3 * σ * (r ^ 3 / r ^ angGamma) * (3 * angS r s)
        = 8 * σ * r ^ 3 * (angS r s / r ^ angGamma) by ring]
    have hratio : 1 ≤ angS r s / r ^ angGamma := by
      rw [le_div_iff₀ hpos]; linarith
    have hnn : 0 ≤ 8 * σ * r ^ 3 := by positivity
    nlinarith
  linarith

/-- The number `τ = A/Θ` is at most one. -/
lemma tau_le_one {d σ r s : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    angA σ r s / angTheta d σ r s ≤ 1 := by
  have hA := angA_nonneg (s := s) hσ hr
  have hd2 : 0 < d ^ 2 := by positivity
  rw [angTheta_eq_add, div_le_one (add_pos_of_pos_of_nonneg hd2 hA)]
  linarith

/-- `τ ≤ A/d²`. -/
lemma tau_le_div {d σ r s : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    angA σ r s / angTheta d σ r s ≤ angA σ r s / d ^ 2 := by
  have hA := angA_nonneg (s := s) hσ hr
  have hd2 : 0 < d ^ 2 := by positivity
  rw [angTheta_eq_add]
  apply div_le_div_of_nonneg_left hA hd2
  linarith

/-- `min(1,y) ≤ y^θ` for `y ≥ 0` and `θ ∈ [0,1]`. -/
lemma min_one_le_rpow {y θ : ℝ} (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min 1 y ≤ y ^ θ := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0]; exact Real.rpow_nonneg le_rfl _
    · calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ θ := Real.rpow_le_rpow_of_exponent_ge h0 h hθ1
  · rw [min_eq_left h]
    exact Real.one_le_rpow h hθ0

end Bounds

section Numerics

/-- `τ ≤ (C₁ r^{23/8}/d²)^{10/23}`, with `C₁ = 8σ/3`. -/
lemma tau_le_rpow {d σ r s : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    angA σ r s / angTheta d σ r s ≤ (8 / 3 * σ * r ^ (23 / 8 : ℝ) / d ^ 2) ^ (10 / 23 : ℝ) := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hY : 0 ≤ 8 / 3 * σ * r ^ (23 / 8 : ℝ) / d ^ 2 := by positivity
  calc angA σ r s / angTheta d σ r s
      ≤ min 1 (8 / 3 * σ * r ^ (23 / 8 : ℝ) / d ^ 2) := by
        apply le_min (tau_le_one hr hσ hd)
        exact (tau_le_div hr hσ hd).trans
          (div_le_div_of_nonneg_right (angA_le hσ hr) hd2.le)
    _ ≤ _ := min_one_le_rpow hY (by norm_num) (by norm_num)

/-- `d² = 1/(N² log N)` for `N ≥ 3`. -/
lemma dStar_sq {N : ℕ} (hN : 3 ≤ N) : dStar N ^ 2 = 1 / ((N : ℝ) ^ 2 * logN N) := by
  have hLpos : 0 < logN N := Real.log_pos (by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold dStar rStar
  rw [mul_pow, Real.sq_sqrt hLpos.le]
  field_simp

/-- `(2c/N)^{23/10} ≤ (10/3)(2c)^{23/10} d²` for `N ≥ 3`, `d = dStar N`. -/
lemma a_rpow_le {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 3 ≤ N) :
    (2 * c / (N : ℝ)) ^ (23 / 10 : ℝ) ≤ 10 / 3 * (2 * c) ^ (23 / 10 : ℝ) * dStar N ^ 2 := by
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hLpos : 0 < logN N := Real.log_pos (by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hLle : logN N ≤ 10 / 3 * (N : ℝ) ^ (3 / 10 : ℝ) := by
    unfold logN
    have h := Real.log_le_rpow_div (x := (N : ℝ)) hNpos.le (by norm_num : (0 : ℝ) < 3 / 10)
    have e : (N : ℝ) ^ (3 / 10 : ℝ) / (3 / 10) = 10 / 3 * (N : ℝ) ^ (3 / 10 : ℝ) := by ring
    linarith
  have hd := dStar_sq hN
  have hP : 0 < (N : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hN23 : (N : ℝ) ^ (23 / 10 : ℝ) = (N : ℝ) ^ 2 * (N : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hNpos]
    norm_num
  have hK : 0 ≤ (2 * c) ^ (23 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [hd, Real.div_rpow (by linarith) hNpos.le, hN23]
  set K := (2 * c) ^ (23 / 10 : ℝ)
  set P := (N : ℝ) ^ (3 / 10 : ℝ)
  set L := logN N
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have key : 0 ≤ 10 / 3 * (1 / ((N : ℝ) ^ 2 * L)) - 1 / ((N : ℝ) ^ 2 * P) := by
    have e : 10 / 3 * (1 / ((N : ℝ) ^ 2 * L)) - 1 / ((N : ℝ) ^ 2 * P)
        = (10 / 3 * P - L) / ((N : ℝ) ^ 2 * L * P) := by
      field_simp
    rw [e]
    apply div_nonneg (by linarith) (by positivity)
  have e1 : K / ((N : ℝ) ^ 2 * P) = K * (1 / ((N : ℝ) ^ 2 * P)) := by ring
  have e2 : 10 / 3 * K * (1 / ((N : ℝ) ^ 2 * L)) = K * (10 / 3 * (1 / ((N : ℝ) ^ 2 * L))) := by
    ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left (by linarith [key] : 1 / ((N : ℝ) ^ 2 * P)
    ≤ 10 / 3 * (1 / ((N : ℝ) ^ 2 * L))) hK
  exact this

/-- The power bound `a · τ ≤ K r^{5/4}` with `a = 2c/N` and `d = dStar N`, uniformly in `r`. -/
lemma a_tau_le {c σ : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ) {N : ℕ} (hN : 3 ≤ N) {r s : ℝ} (hr : 0 < r) :
    (2 * c / (N : ℝ)) * (angA σ r s / angTheta (dStar N) σ r s)
      ≤ (10 / 3 * (2 * c) ^ (23 / 10 : ℝ) * (8 / 3 * σ)) ^ (10 / 23 : ℝ) * r ^ (5 / 4 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hLpos : 0 < logN N := Real.log_pos (by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hD : dStar N ≠ 0 := by
    unfold dStar rStar
    have : 0 < Real.sqrt (logN N) := Real.sqrt_pos.mpr hLpos
    have : 0 < ((N : ℝ) * logN N)⁻¹ := by positivity
    positivity
  have hD2 : 0 < dStar N ^ 2 := by positivity
  set a := 2 * c / (N : ℝ) with ha_def
  have ha0 : 0 ≤ a := by positivity
  set K0 := 10 / 3 * (2 * c) ^ (23 / 10 : ℝ) with hK0
  set X := 8 / 3 * σ * r ^ (23 / 8 : ℝ) / dStar N ^ 2 with hX
  have hK0nn : 0 ≤ K0 := by
    have : 0 ≤ (2 * c) ^ (23 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hpow : a = (a ^ (23 / 10 : ℝ)) ^ (10 / 23 : ℝ) := by
    rw [← Real.rpow_mul ha0]; norm_num
  have hle : a ^ (23 / 10 : ℝ) ≤ K0 * dStar N ^ 2 := a_rpow_le hc hN
  have hmono : (a ^ (23 / 10 : ℝ)) ^ (10 / 23 : ℝ) ≤ (K0 * dStar N ^ 2) ^ (10 / 23 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg ha0 _) hle (by norm_num)
  have hτ := tau_le_rpow (s := s) hr hσ hD
  have hXnn : 0 ≤ X := by positivity
  have hDX : K0 * dStar N ^ 2 * X = K0 * (8 / 3 * σ * r ^ (23 / 8 : ℝ)) := by
    rw [hX]; field_simp
  calc a * (angA σ r s / angTheta (dStar N) σ r s)
      ≤ a * X ^ (10 / 23 : ℝ) := mul_le_mul_of_nonneg_left hτ ha0
    _ = (a ^ (23 / 10 : ℝ)) ^ (10 / 23 : ℝ) * X ^ (10 / 23 : ℝ) := by
        rw [← hpow]
    _ ≤ (K0 * dStar N ^ 2) ^ (10 / 23 : ℝ) * X ^ (10 / 23 : ℝ) :=
        mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hXnn _)
    _ = (K0 * dStar N ^ 2 * X) ^ (10 / 23 : ℝ) :=
        (Real.mul_rpow (by positivity) hXnn).symm
    _ = (K0 * (8 / 3 * σ * r ^ (23 / 8 : ℝ))) ^ (10 / 23 : ℝ) := by rw [hDX]
    _ = (K0 * (8 / 3 * σ)) ^ (10 / 23 : ℝ) * r ^ (5 / 4 : ℝ) := by
        rw [show K0 * (8 / 3 * σ * r ^ (23 / 8 : ℝ)) = (K0 * (8 / 3 * σ)) * r ^ (23 / 8 : ℝ)
          by ring, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le]
        norm_num

/-- Gaussian decay: `x^j e^{-x} ≤ 2^j j! e^{-x/2}` for `x ≥ 0`. -/
lemma gauss_decay (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    x ^ j * Real.exp (-x) ≤ 2 ^ j * (j.factorial : ℝ) * Real.exp (-x / 2) := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by positivity) j
  have hj : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have h2 : (x / 2) ^ j ≤ Real.exp (x / 2) * (j.factorial : ℝ) := (div_le_iff₀ hj).mp h
  have h3 : x ^ j = 2 ^ j * (x / 2) ^ j := by
    rw [← mul_pow]; congr 1; ring
  have he : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  calc 2 ^ j * (x / 2) ^ j * Real.exp (-x)
      ≤ 2 ^ j * (Real.exp (x / 2) * (j.factorial : ℝ)) * Real.exp (-x) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ j * (j.factorial : ℝ) * (Real.exp (x / 2) * Real.exp (-x)) := by ring
    _ = 2 ^ j * (j.factorial : ℝ) * Real.exp (-x / 2) := by rw [he]

end Numerics

section Majorant

/-- `Φ ≤ G := (d²/Θ) e^{-q/(2Θ)}`, pointwise, for `q ≥ 0`. -/
lemma angPsi_le_G {a d σ r0 r s q : ℝ} (hσ : 0 ≤ σ) (hd : d ≠ 0) (hr : 0 < r) (hq : 0 ≤ q) :
    angPsi a d σ r0 r s q
      ≤ d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s)) := by
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := angF_nonneg hr hσ hd
  have hexp : Real.exp (-q / angTheta d σ r s) ≤ Real.exp (-q / (2 * angTheta d σ r s)) := by
    apply Real.exp_le_exp.mpr
    have h1 : q / (2 * angTheta d σ r s) ≤ q / angTheta d σ r s :=
      div_le_div_of_nonneg_left hq hΘ (by linarith)
    rw [neg_div, neg_div]
    linarith
  have hF : angF d σ r s q ≤ d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s)) := by
    unfold angF
    exact mul_le_mul_of_nonneg_left hexp (div_nonneg (sq_nonneg d) hΘ.le)
  have hc := angChi_mem (r0 := r0) (r := r)
  have he := angEta_mem (s / angB a r)
  have hχη : angChi r0 r * angEta (s / angB a r) ≤ 1 := by
    nlinarith [hc.1, hc.2, he.1, he.2]
  unfold angPsi
  calc angChi r0 r * angEta (s / angB a r) * angF d σ r s q
      ≤ 1 * angF d σ r s q := mul_le_mul_of_nonneg_right hχη hF0
    _ = angF d σ r s q := one_mul _
    _ ≤ _ := hF

end Majorant

section Cutoffs

/-- `B τ ≤ C r^γ` from `a τ ≤ K₀ r^{5/4}` and `τ ∈ [0,1]`. -/
lemma B_tau_le {a r T K0 : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hK0 : 0 ≤ K0) (haT : a * T ≤ K0 * r ^ (5 / 4 : ℝ)) :
    angB a r * T ≤ (2 * K0 + 1) * r ^ angGamma := by
  have hp : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  have h2g : (2 * angGamma) = (1 / 4 : ℝ) := by unfold angGamma; norm_num
  have hq4 : r ^ (1 / 4 : ℝ) = (r ^ angGamma) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    unfold angGamma
    norm_num
  have h54 : r ^ (5 / 4 : ℝ) = r ^ (1 / 4 : ℝ) * r := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hr, Real.rpow_one]
  have hB2 : angB a r ^ 2 = 4 * a / r + (r ^ angGamma) ^ 2 := by
    unfold angB
    rw [Real.sq_sqrt (by positivity), ← hq4, h2g]
  have hBnn : 0 ≤ angB a r := Real.sqrt_nonneg _
  have hq4pos : 0 ≤ (r ^ angGamma) ^ 2 := by positivity
  have hfirst : 4 * a / r * T ^ 2 ≤ 4 * K0 * (r ^ angGamma) ^ 2 := by
    rw [← hq4, div_mul_eq_mul_div, div_le_iff₀ hr]
    have h1 : a * T * T ≤ a * T := by
      have := mul_le_mul_of_nonneg_left hT1 (mul_nonneg ha hT0)
      linarith
    rw [h54] at haT
    nlinarith
  have hsq : (angB a r * T) ^ 2 ≤ ((2 * K0 + 1) * r ^ angGamma) ^ 2 := by
    have e : (angB a r * T) ^ 2 = angB a r ^ 2 * T ^ 2 := by ring
    rw [e, hB2]
    have hT2 : (r ^ angGamma) ^ 2 * T ^ 2 ≤ (r ^ angGamma) ^ 2 := by
      have : T ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have : (4 * a / r + (r ^ angGamma) ^ 2) * T ^ 2 = 4 * a / r * T ^ 2 + (r ^ angGamma) ^ 2 * T ^ 2 := by
      ring
    rw [this]
    have h5 : (4 * K0 + 1) * (r ^ angGamma) ^ 2 ≤ ((2 * K0 + 1) * r ^ angGamma) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg K0) hq4pos]
    nlinarith
  have hM : 0 ≤ (2 * K0 + 1) * r ^ angGamma := by positivity
  have hX : 0 ≤ angB a r * T := mul_nonneg hBnn hT0
  nlinarith [hsq, hM, hX]

end Cutoffs

section Gauss

/-- The Gaussian factor as a function of `(θ,w)`: `g(θ,w) = (d²/θ) e^{-w/θ}`. -/
noncomputable def angg (d θ w : ℝ) : ℝ := d ^ 2 / θ * Real.exp (-w / θ)

lemma angF_eq_angg (d σ r s q : ℝ) : angF d σ r s q = angg d (angTheta d σ r s) q := rfl

lemma hasDerivAt_angg_theta {d θ w : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun θ' => angg d θ' w) (angg d θ w * (w / θ - 1) / θ) θ := by
  have := hasDerivAt_theta_gauss d w hθ
  unfold angg
  exact this.congr_deriv (by ring)

lemma hasDerivAt_angg_theta2 {d θ w : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun θ' => angg d θ' w * (w / θ' - 1) / θ')
      (angg d θ w * ((w / θ) ^ 2 - 4 * (w / θ) + 2) / θ ^ 2) θ := by
  have h1 := hasDerivAt_angg_theta (d := d) (w := w) hθ
  have h2 : HasDerivAt (fun θ' : ℝ => w / θ' - 1) (-(w / θ ^ 2)) θ := by
    have := ((hasDerivAt_const θ w).div (hasDerivAt_id θ) hθ).sub_const 1
    exact this.congr_deriv (by simp; ring)
  have h3 := (h1.mul h2).div (hasDerivAt_id θ) hθ
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  field_simp
  ring

lemma hasDerivAt_angg_w {d θ w : ℝ} :
    HasDerivAt (fun w' => angg d θ w') (-(angg d θ w) / θ) w := by
  unfold angg
  have h := ((hasDerivAt_id w).neg.div_const θ).exp.const_mul (d ^ 2 / θ)
  exact h.congr_deriv (by simp; ring)

lemma hasDerivAt_angg_w2 {d θ w : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun w' => -(angg d θ w') / θ) (angg d θ w / θ ^ 2) w := by
  have h := ((hasDerivAt_angg_w (d := d) (θ := θ) (w := w)).neg).div_const θ
  exact h.congr_deriv (by field_simp)

end Gauss

section ThetaSecond

lemma hasDerivAt_deriv_angH0 (t : ℝ) : HasDerivAt (deriv angH0) (deriv (deriv angH0) t) t :=
  ((contDiff_infty_iff_deriv.mp (contDiff_angH0 (n := ⊤))).2.differentiable (by simp)).differentiableAt.hasDerivAt

/-- Second `s`-derivative of `Θ`: the derivative of `y ↦ -(A(y)) h0'(y/r^γ)/S(y)`. -/
lemma hasDerivAt_angTheta_s2 {r : ℝ} (hr : 0 < r) (σ s : ℝ) :
    HasDerivAt (fun y => -(angA σ r y) * deriv angH0 (y / r ^ angGamma) / angS r y)
      (angA σ r s * (2 * (deriv angH0 (s / r ^ angGamma)) ^ 2 / angS r s ^ 2
        - deriv (deriv angH0) (s / r ^ angGamma) / r ^ angGamma / angS r s)) s := by
  have hpos : r ^ angGamma ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hSne : angS r s ≠ 0 := (angS_pos hr s).ne'
  have hh1 : HasDerivAt (fun y : ℝ => y / r ^ angGamma) (1 / r ^ angGamma) s :=
    (hasDerivAt_id s).div_const _
  have hh2 := (hasDerivAt_deriv_angH0 (s / r ^ angGamma)).comp s hh1
  have hS := hasDerivAt_angS_s hr s
  have hnum := hh2.const_mul (-(8 * σ * r ^ 3 / 3))
  have hden := hS.pow 2
  have hq := hnum.div hden (pow_ne_zero 2 hSne)
  have hfun : (fun y => -(angA σ r y) * deriv angH0 (y / r ^ angGamma) / angS r y)
      = (fun y => -(8 * σ * r ^ 3 / 3) * deriv angH0 (y / r ^ angGamma) / angS r y ^ 2) := by
    funext y
    have := angS_pos hr y
    unfold angA
    field_simp
  rw [hfun]
  refine hq.congr_deriv ?_
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat]
  norm_num
  unfold angA
  field_simp
  ring

end ThetaSecond

section FSlices

/-- The `θ`-derivative of `g`: `∂_θ g = g (w/θ - 1)/θ`. -/
noncomputable def angGt (d θ w : ℝ) : ℝ := angg d θ w * (w / θ - 1) / θ

/-- `∂_s F` at fixed `q`, with `Θ` and its `s`-derivative written out. -/
lemma hasDerivAt_F_s {d σ r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (q s : ℝ) :
    HasDerivAt (fun y => angg d (angTheta d σ r y) q)
      (angGt d (angTheta d σ r s) q * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s))
      s := by
  have hΘ := (angTheta_pos hr hσ hd (s := s)).ne'
  exact (hasDerivAt_angg_theta (d := d) (w := q) hΘ).comp s (hasDerivAt_angTheta_s (d := d) (σ := σ) hr s)

/-- `∂_s² F` at fixed `q`. -/
lemma hasDerivAt_F_ss {d σ r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (q s : ℝ) :
    HasDerivAt (fun y => angGt d (angTheta d σ r y) q * (-(angA σ r y) * deriv angH0 (y / r ^ angGamma) / angS r y))
      (angg d (angTheta d σ r s) q * (((q / angTheta d σ r s) ^ 2 - 4 * (q / angTheta d σ r s) + 2)
          / (angTheta d σ r s) ^ 2) * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
          * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
        + angGt d (angTheta d σ r s) q
          * (angA σ r s * (2 * (deriv angH0 (s / r ^ angGamma)) ^ 2 / angS r s ^ 2
            - deriv (deriv angH0) (s / r ^ angGamma) / r ^ angGamma / angS r s))) s := by
  have hΘ := (angTheta_pos hr hσ hd (s := s)).ne'
  have h1 := (hasDerivAt_angg_theta2 (d := d) (w := q) hΘ).comp s
    (hasDerivAt_angTheta_s (d := d) (σ := σ) hr s)
  have h2 := hasDerivAt_angTheta_s2 (r := r) hr σ s
  have h3 := h1.mul h2
  unfold angGt
  exact h3.congr_deriv (by simp only [Function.comp_apply]; ring)

/-- `∂_r F` at fixed `q`, `s`. -/
lemma hasDerivAt_F_r {d σ : ℝ} {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (q s : ℝ) :
    HasDerivAt (fun x => angg d (angTheta d σ x s) q)
      (angGt d (angTheta d σ r s) q
        * (angA σ r s * (3 / r - angGamma / r * (1 - s * deriv angH0 (s / r ^ angGamma) / angS r s))))
      r := by
  have hΘ := (angTheta_pos hr hσ hd (s := s)).ne'
  exact (hasDerivAt_angg_theta (d := d) (w := q) hΘ).comp r
    (hasDerivAt_angTheta_r (d := d) (σ := σ) hr s)

end FSlices

section Cutoff1

/-- Bounded-on-compact-and-outside criterion for a continuous function. -/
lemma bdd_of_outside_ab {f : ℝ → ℝ} (hf : Continuous f) {a b K0 : ℝ}
    (h : ∀ t : ℝ, (t < a ∨ b < t) → |f t| ≤ K0) : ∃ K : ℝ, ∀ t, |f t| ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max K0 C, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc a b
  · have := hC t ht
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_right _ _)
  · have h' : t < a ∨ b < t := by
      rcases lt_or_ge t a with h1 | h1
      · exact Or.inl h1
      · right
        by_contra h2
        exact ht ⟨h1, not_lt.mp h2⟩
    exact le_trans (h t h') (le_max_left _ _)

/-- If `f` is constant near every point of the open set `{t < a} ∪ {b < t}`, then `f'` and `f''`
are bounded. -/
lemma deriv_bdd_of_locally_const {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b : ℝ}
    (hloc : ∀ t : ℝ, (t < a ∨ b < t) → ∀ᶠ x in nhds t, f x = f t) :
    (∃ K : ℝ, ∀ t, |deriv f t| ≤ K) ∧ (∃ K : ℝ, ∀ t, |deriv (deriv f) t| ≤ K) := by
  have hd0 : ∀ t : ℝ, (t < a ∨ b < t) → deriv f t = 0 := fun t ht => by
    rw [Filter.EventuallyEq.deriv_eq (show f =ᶠ[nhds t] fun _ => f t from hloc t ht), deriv_const]
  have hdd0 : ∀ t : ℝ, (t < a ∨ b < t) → deriv (deriv f) t = 0 := fun t ht => by
    have hev : deriv f =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      rcases ht with h | h
      · filter_upwards [Iio_mem_nhds h] with x hx using hd0 x (Or.inl hx)
      · filter_upwards [Ioi_mem_nhds h] with x hx using hd0 x (Or.inr hx)
    rw [hev.deriv_eq, deriv_const]
  have hcont1 : Continuous (deriv f) := (hf.continuous_deriv (by exact_mod_cast le_top))
  have hcont2 : Continuous (deriv (deriv f)) :=
    ((contDiff_infty_iff_deriv.mp hf).2.continuous_deriv (by exact_mod_cast le_top))
  exact ⟨bdd_of_outside_ab hcont1 (K0 := 0) (fun t ht => by
      rw [hd0 t ht]; simp),
    bdd_of_outside_ab hcont2 (K0 := 0) (fun t ht => by
      rw [hdd0 t ht]; simp)⟩

lemma contDiff_top_angEta : ContDiff ℝ (⊤ : ℕ∞) angEta := by
  unfold angEta
  exact Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma contDiff_top_angChi (r0 : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun r => angChi r0 r) := by
  unfold angChi
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (2 * r - r0) / r0) := by fun_prop
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp hc)

/-- `η'` and `η''` are bounded, and `η` is locally constant outside `[-2,-1]`. -/
lemma angEta_deriv_bdd :
    (∃ K : ℝ, ∀ t, |deriv angEta t| ≤ K) ∧ (∃ K : ℝ, ∀ t, |deriv (deriv angEta) t| ≤ K) := by
  have h0 : ∀ y : ℝ, y < -2 → angEta y = 0 := fun y hy => by
    unfold angEta
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ y : ℝ, -1 < y → angEta y = 1 := fun y hy => by
    unfold angEta
    exact Real.smoothTransition.one_of_one_le (by linarith)
  apply deriv_bdd_of_locally_const contDiff_top_angEta
  intro t ht
  rcases ht with h | h
  · filter_upwards [Iio_mem_nhds h] with x hx
    exact (h0 x hx).trans (h0 t h).symm
  · filter_upwards [Ioi_mem_nhds h] with x hx
    exact (h1 x hx).trans (h1 t h).symm

end Cutoff1

section PsiSlices

lemma hasDerivAt_angEta' (t : ℝ) : HasDerivAt angEta (deriv angEta t) t :=
  (contDiff_top_angEta.differentiable (by simp)).differentiableAt.hasDerivAt

lemma hasDerivAt_deriv_angEta (t : ℝ) : HasDerivAt (deriv angEta) (deriv (deriv angEta) t) t :=
  ((contDiff_infty_iff_deriv.mp contDiff_top_angEta).2.differentiable (by simp)).differentiableAt.hasDerivAt

/-- `y ↦ η(y/B)` with `B` fixed. -/
lemma hasDerivAt_eta_div {B : ℝ} (s : ℝ) :
    HasDerivAt (fun y => angEta (y / B)) (deriv angEta (s / B) * (1 / B)) s := by
  have h := (hasDerivAt_angEta' (s / B)).comp s ((hasDerivAt_id s).div_const B)
  exact h

/-- `y ↦ η'(y/B)` with `B` fixed. -/
lemma hasDerivAt_deta_div {B : ℝ} (s : ℝ) :
    HasDerivAt (fun y => deriv angEta (y / B)) (deriv (deriv angEta) (s / B) * (1 / B)) s := by
  have h := (hasDerivAt_deriv_angEta (s / B)).comp s ((hasDerivAt_id s).div_const B)
  exact h

/-- `∂_q Ψ = χ η ∂_w F`. -/
lemma hasDerivAt_Psi_q {a d σ r0 : ℝ} {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    HasDerivAt (fun w => angPsi a d σ r0 r s w)
      (angChi r0 r * angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s)) q := by
  have hΘ := (angTheta_pos hr hσ hd (s := s)).ne'
  have h := (hasDerivAt_angg_w (d := d) (θ := angTheta d σ r s) (w := q)).const_mul
    (angChi r0 r * angEta (s / angB a r))
  unfold angPsi
  exact h

/-- `∂_q (∂_q Ψ) = χ η F/Θ²`. -/
lemma hasDerivAt_Psi_qq {a d σ r0 : ℝ} {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    HasDerivAt (fun w => angChi r0 r * angEta (s / angB a r) * (-(angF d σ r s w) / angTheta d σ r s))
      (angChi r0 r * angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2)) q := by
  have hΘ := (angTheta_pos hr hσ hd (s := s)).ne'
  have h := (hasDerivAt_angg_w2 (d := d) (θ := angTheta d σ r s) (w := q) hΘ).const_mul
    (angChi r0 r * angEta (s / angB a r))
  exact h

/-- `∂_s Ψ = χ (η'(t)/B · F + η · ∂_s F)` with `t = s/B`. -/
lemma hasDerivAt_Psi_s {a d σ r0 : ℝ} {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    HasDerivAt (fun y => angChi r0 r * (angEta (y / angB a r) * angg d (angTheta d σ r y) q))
      (angChi r0 r * (deriv angEta (s / angB a r) * (1 / angB a r) * angg d (angTheta d σ r s) q
        + angEta (s / angB a r) * (angGt d (angTheta d σ r s) q
          * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)))) s := by
  have h1 := (hasDerivAt_eta_div (B := angB a r) s).mul (hasDerivAt_F_s hr hσ hd q s)
  exact (h1.const_mul (angChi r0 r)).congr_deriv (by ring)

end PsiSlices

section PsiSlices2

/-- `∂_s² Ψ`. -/
lemma hasDerivAt_Psi_ss {a d σ r0 : ℝ} {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    HasDerivAt (fun y => angChi r0 r * (deriv angEta (y / angB a r) * (1 / angB a r)
        * angg d (angTheta d σ r y) q
        + angEta (y / angB a r) * (angGt d (angTheta d σ r y) q
          * (-(angA σ r y) * deriv angH0 (y / r ^ angGamma) / angS r y))))
      (angChi r0 r * (deriv (deriv angEta) (s / angB a r) * (1 / angB a r) * (1 / angB a r)
          * angg d (angTheta d σ r s) q
        + deriv angEta (s / angB a r) * (1 / angB a r)
          * (angGt d (angTheta d σ r s) q * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s))
        + (deriv angEta (s / angB a r) * (1 / angB a r)
          * (angGt d (angTheta d σ r s) q * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s))
          + angEta (s / angB a r) * (angg d (angTheta d σ r s) q
            * (((q / angTheta d σ r s) ^ 2 - 4 * (q / angTheta d σ r s) + 2)
              / (angTheta d σ r s) ^ 2)
            * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
            * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
            + angGt d (angTheta d σ r s) q
              * (angA σ r s * (2 * (deriv angH0 (s / r ^ angGamma)) ^ 2 / angS r s ^ 2
                - deriv (deriv angH0) (s / r ^ angGamma) / r ^ angGamma / angS r s)))))) s := by
  have hΘ := (angTheta_pos hr hσ hd (s := s)).ne'
  have A1 := (hasDerivAt_deta_div (B := angB a r) s).mul_const (1 / angB a r)
  have T1 := A1.mul (hasDerivAt_F_s hr hσ hd q s)
  have T2 := (hasDerivAt_eta_div (B := angB a r) s).mul (hasDerivAt_F_ss hr hσ hd q s)
  have S := (T1.add T2).const_mul (angChi r0 r)
  exact S.congr_deriv (by ring)

lemma hasDerivAt_angB {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    HasDerivAt (fun x => angB a x)
      ((-(4 * a / r ^ 2) + 2 * angGamma * r ^ (2 * angGamma - 1)) / (2 * angB a r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => 4 * a / x) (-(4 * a / r ^ 2)) r := by
    have := (hasDerivAt_const r (4 * a)).div (hasDerivAt_id r) hr.ne'
    exact this.congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun x : ℝ => x ^ (2 * angGamma)) (2 * angGamma * r ^ (2 * angGamma - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h3 := (h1.add h2)
  have hpos : 0 < 4 * a / r + r ^ (2 * angGamma) := by
    have : 0 < r ^ (2 * angGamma) := Real.rpow_pos_of_pos hr _
    have : 0 ≤ 4 * a / r := by positivity
    linarith
  have h4 := h3.sqrt hpos.ne'
  unfold angB
  exact h4

/-- `∂_r (η(s/B(r)))`. -/
lemma hasDerivAt_eta_r {a : ℝ} {r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (s : ℝ) :
    HasDerivAt (fun x => angEta (s / angB a x))
      (deriv angEta (s / angB a r)
        * (-(s * ((-(4 * a / r ^ 2) + 2 * angGamma * r ^ (2 * angGamma - 1)) / (2 * angB a r)))
          / angB a r ^ 2)) r := by
  have hB := hasDerivAt_angB ha hr
  have hBne : angB a r ≠ 0 := by
    unfold angB
    have : 0 < 4 * a / r + r ^ (2 * angGamma) := by
      have : 0 < r ^ (2 * angGamma) := Real.rpow_pos_of_pos hr _
      have : 0 ≤ 4 * a / r := by positivity
      linarith
    exact (Real.sqrt_pos.mpr this).ne'
  have hdiv := (hasDerivAt_const r s).div hB hBne
  have h := (hasDerivAt_angEta' (s / angB a r)).comp r hdiv
  exact h.congr_deriv (by ring)

end PsiSlices2

section Conversion

variable {G : ℝ × ℝ × ℝ → ℝ}

/-- Directional derivative of `G` along a line through `p`. -/
lemma hasDerivAt_G_along {p : ℝ × ℝ × ℝ} (hG : ContDiffAt ℝ 2 G p) {L : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ} {t0 : ℝ} (hL : HasDerivAt L v t0) (hLp : p = L t0) :
    HasDerivAt (fun t => G (L t)) (fderiv ℝ G p v) t0 := by
  have hd : HasFDerivAt G (fderiv ℝ G p) p := (hG.differentiableAt (by norm_num)).hasFDerivAt
  exact hd.comp_hasDerivAt_of_eq t0 hL hLp

lemma slice_fderiv_e1 (hG : ∀ q : ℝ × ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 G q) {p : ℝ × ℝ × ℝ}
    (hp : 0 < p.1) :
    fderiv ℝ G p (1, 0, 0) = deriv (fun x => G (x, p.2.1, p.2.2)) p.1 := by
  have hL : HasDerivAt (fun x : ℝ => ((x, p.2.1, p.2.2) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
  have h := hasDerivAt_G_along (hG p hp) hL rfl
  exact h.deriv.symm

lemma slice_fderiv_e2 (hG : ∀ q : ℝ × ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 G q) {p : ℝ × ℝ × ℝ}
    (hp : 0 < p.1) :
    fderiv ℝ G p (0, 1, 0) = deriv (fun y => G (p.1, y, p.2.2)) p.2.1 := by
  have hL : HasDerivAt (fun y : ℝ => ((p.1, y, p.2.2) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have h := hasDerivAt_G_along (hG p hp) hL rfl
  exact h.deriv.symm

lemma slice_fderiv_e3 (hG : ∀ q : ℝ × ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 G q) {p : ℝ × ℝ × ℝ}
    (hp : 0 < p.1) :
    fderiv ℝ G p (0, 0, 1) = deriv (fun w => G (p.1, p.2.1, w)) p.2.2 := by
  have hL : HasDerivAt (fun w : ℝ => ((p.1, p.2.1, w) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  have h := hasDerivAt_G_along (hG p hp) hL rfl
  exact h.deriv.symm

lemma slice_fderiv2_e2 (hG : ∀ q : ℝ × ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 G q) {p : ℝ × ℝ × ℝ}
    (hp : 0 < p.1) :
    fderiv ℝ (fderiv ℝ G) p (0, 1, 0) (0, 1, 0)
      = deriv (fun y => deriv (fun y' => G (p.1, y', p.2.2)) y) p.2.1 := by
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) p := (hG p hp).fderiv_right (m := 1) (by norm_num)
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hA := hD.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ), (0 : ℝ)) p)
  have hL : HasDerivAt (fun t : ℝ => ((p.1, t, p.2.2) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have hB := hA.comp_hasDerivAt_of_eq p.2.1 hL rfl
  have hfun : (fun t : ℝ => fderiv ℝ G (p.1, t, p.2.2) (0, 1, 0))
      = fun y => deriv (fun y' => G (p.1, y', p.2.2)) y := by
    funext t
    exact slice_fderiv_e2 hG (p := (p.1, t, p.2.2)) hp
  have hB' : HasDerivAt (fun t : ℝ => fderiv ℝ G (p.1, t, p.2.2) (0, 1, 0))
      (fderiv ℝ (fderiv ℝ G) p (0, 1, 0) (0, 1, 0)) p.2.1 := by
    convert hB using 1
    all_goals first | rfl | simp
  rw [← hfun, hB'.deriv]

lemma slice_fderiv2_e3 (hG : ∀ q : ℝ × ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ 2 G q) {p : ℝ × ℝ × ℝ}
    (hp : 0 < p.1) :
    fderiv ℝ (fderiv ℝ G) p (0, 0, 1) (0, 0, 1)
      = deriv (fun w => deriv (fun w' => G (p.1, p.2.1, w')) w) p.2.2 := by
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) p := (hG p hp).fderiv_right (m := 1) (by norm_num)
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hA := hD.clm_apply (hasFDerivAt_const ((0 : ℝ), (0 : ℝ), (1 : ℝ)) p)
  have hL : HasDerivAt (fun t : ℝ => ((p.1, p.2.1, t) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  have hB := hA.comp_hasDerivAt_of_eq p.2.2 hL rfl
  have hfun : (fun t : ℝ => fderiv ℝ G (p.1, p.2.1, t) (0, 0, 1))
      = fun w => deriv (fun w' => G (p.1, p.2.1, w')) w := by
    funext t
    exact slice_fderiv_e3 hG (p := (p.1, p.2.1, t)) hp
  have hB' : HasDerivAt (fun t : ℝ => fderiv ℝ G (p.1, p.2.1, t) (0, 0, 1))
      (fderiv ℝ (fderiv ℝ G) p (0, 0, 1) (0, 0, 1)) p.2.2 := by
    convert hB using 1
    all_goals first | rfl | simp
  rw [← hfun, hB'.deriv]


end Conversion

section PairSlices

lemma angG_contDiffAt {a d σ r0 : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hd : d ≠ 0) (hr0 : r0 ≠ 0)
    (p : ℝ × ℝ × ℝ) (hp : 0 < p.1) : ContDiffAt ℝ 2 (angG a d σ r0) p := by
  have h := cda_angPsi (n := 2) (f := fun q : ℝ × ℝ × ℝ => q.1) (g := fun q : ℝ × ℝ × ℝ => q.2.1)
    (h := fun q : ℝ × ℝ × ℝ => q.2.2) (x := p) contDiff_fst.contDiffAt
    (contDiff_fst.comp contDiff_snd).contDiffAt (contDiff_snd.snd).contDiffAt hp ha hσ hd hr0
  exact h

/-- The operator `𝒟` applied to the profile, written with the slice derivatives of `Ψ`
in the variables `(r, s, q)`. -/
lemma pairOp_angPhi_eq {a d σ r0 : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hd : d ≠ 0) (hr0 : r0 ≠ 0)
    (ε : ℝ) {z u : Pos} (hz : z ≠ 0) (r s q : ℝ) (hr : r = ‖z‖)
    (hs : s = -inner ℝ z u / ‖z‖) (hq : q = ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) :
    pairOp ε a σ (angPhi a d σ r0) z u =
      -s * deriv (fun x => angPsi a d σ r0 x s q) r
        - (q / r ^ 3 + ε * a / r ^ 2) * deriv (fun y => angPsi a d σ r0 r y q) s
        + 2 * σ * deriv (fun y => deriv (fun y' => angPsi a d σ r0 r y' q) y) s
        + 8 * σ * r ^ 2 * (deriv (fun w => angPsi a d σ r0 r s w) q
          + q * deriv (fun w => deriv (fun w' => angPsi a d σ r0 r s w') w) q) := by
  have hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 (angG a d σ r0) p :=
    fun p hp => angG_contDiffAt ha hσ hd hr0 p hp
  have hpos : 0 < (angCoord z u).1 := by
    show 0 < ‖z‖
    exact norm_pos_iff.mpr hz
  have e1 : fderiv ℝ (angG a d σ r0) (angCoord z u) (1, 0, 0)
      = deriv (fun x => angPsi a d σ r0 x (-inner ℝ z u / ‖z‖)
          (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) ‖z‖ :=
    slice_fderiv_e1 hG hpos
  have e2 : fderiv ℝ (angG a d σ r0) (angCoord z u) (0, 1, 0)
      = deriv (fun y => angPsi a d σ r0 ‖z‖ y (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
          (-inner ℝ z u / ‖z‖) :=
    slice_fderiv_e2 hG hpos
  have e3 : fderiv ℝ (angG a d σ r0) (angCoord z u) (0, 0, 1)
      = deriv (fun w => angPsi a d σ r0 ‖z‖ (-inner ℝ z u / ‖z‖) w)
          (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) :=
    slice_fderiv_e3 hG hpos
  have e4 : fderiv ℝ (fderiv ℝ (angG a d σ r0)) (angCoord z u) (0, 1, 0) (0, 1, 0)
      = deriv (fun y => deriv (fun y' => angPsi a d σ r0 ‖z‖ y' (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) y)
          (-inner ℝ z u / ‖z‖) :=
    slice_fderiv2_e2 hG hpos
  have e5 : fderiv ℝ (fderiv ℝ (angG a d σ r0)) (angCoord z u) (0, 0, 1) (0, 0, 1)
      = deriv (fun w => deriv (fun w' => angPsi a d σ r0 ‖z‖ (-inner ℝ z u / ‖z‖) w') w)
          (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) :=
    slice_fderiv2_e3 hG hpos
  subst hr hs hq
  show pairOp ε a σ (fun z' u' => angG a d σ r0 (angCoord z' u')) z u = _
  rw [pairOp_formula hG ε a σ hz u, e1, e2, e3, e4, e5]
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp
  ring

end PairSlices

section FBounds

/-- `|h0 · h0''|` is bounded. -/
lemma exists_abs_h0_h0''_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |angH0 t * deriv (deriv angH0) t| ≤ K := by
  have hcont : Continuous (fun t : ℝ => angH0 t * deriv (deriv angH0) t) :=
    (contDiff_angH0 (n := ⊤)).continuous.mul continuous_deriv2_angH0
  obtain ⟨K, hK⟩ := bdd_of_outside_ab hcont (K0 := 0) (fun t ht => by
    rcases ht with h | h
    · rw [deriv2_angH0_of_lt h]; simp
    · rw [deriv2_angH0_of_gt h]; simp)
  refine ⟨max K 0, le_max_right _ _, fun t => le_trans (hK t) (le_max_left _ _)⟩

/-- Bound on `(s/r^γ) h0'`-type quantities: `|h0'| ≤ Kd` is assumed. -/
lemma Fs_bound {d σ r : ℝ} (Kd : ℝ) (hKd : ∀ t, |deriv angH0 t| ≤ Kd) (hr : 0 < r) (hσ : 0 ≤ σ)
    (hd : d ≠ 0) (q s : ℝ) (hq : 0 ≤ q) :
    |angGt d (angTheta d σ r s) q * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)|
        * angS r s
      ≤ Kd * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s)
          * angg d (angTheta d σ r s) q := by
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hS := angS_pos hr s
  have hA := angA_nonneg (s := s) hσ hr
  have hF : 0 ≤ angg d (angTheta d σ r s) q := by
    unfold angg
    have : 0 ≤ d ^ 2 / angTheta d σ r s := div_nonneg (sq_nonneg d) hΘ.le
    exact mul_nonneg this (Real.exp_pos _).le
  have hKd0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd 0)
  have hx : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  unfold angGt
  set Θ := angTheta d σ r s
  set A := angA σ r s
  set S := angS r s
  set h := deriv angH0 (s / r ^ angGamma)
  set F := angg d Θ q
  set x := q / Θ
  have hexpr : |F * (x - 1) / Θ * (-A * h / S)| * S = F * |x - 1| / Θ * A * |h| := by
    simp only [abs_mul, abs_div, abs_neg, abs_of_pos hΘ, abs_of_pos hS, abs_of_nonneg hF,
      abs_of_nonneg hA]
    field_simp
  rw [hexpr]
  have hh := hKd s
  have h1 : |x - 1| ≤ 1 + x := by
    rw [abs_le]; constructor <;> linarith
  have hFΘ : 0 ≤ F / Θ := div_nonneg hF hΘ.le
  have hAΘ : 0 ≤ A / Θ := div_nonneg hA hΘ.le
  have h2 : |h| ≤ Kd := hKd _
  calc F * |x - 1| / Θ * A * |h| ≤ F * (1 + x) / Θ * A * Kd := by
        apply mul_le_mul _ h2 (abs_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hA
        apply div_le_div_of_nonneg_right _ hΘ.le
        exact mul_le_mul_of_nonneg_left h1 hF
    _ = Kd * (A / Θ) * (1 + x) * F := by ring

end FBounds

section FBounds2

/-- `|3 - γ(1 - y)| ≤ 4 + K` if `|y| ≤ K`, with `γ ∈ [0,1]`. -/
lemma abs_three_sub_gamma (y K : ℝ) (hK : 0 ≤ K) (hy : |y| ≤ K) :
    |3 - angGamma * (1 - y)| ≤ 4 + K := by
  have hg0 : 0 < angGamma := by unfold angGamma; norm_num
  have hg1 : angGamma ≤ 1 := by unfold angGamma; norm_num
  have hy' := abs_le.mp hy
  rw [abs_le]
  constructor <;> nlinarith [hy'.1, hy'.2]

/-- `r |∂_r F| ≤ (4+K) τ (1+x) F`, where `F = angg(Θ, q)`. -/
lemma Fr_bound {d σ r : ℝ} (K : ℝ) (hK : 0 ≤ K)
    (hKs : ∀ s, |s * deriv angH0 (s / r ^ angGamma)| ≤ K * angS r s)
    (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (q s : ℝ) (hq : 0 ≤ q) :
    |angGt d (angTheta d σ r s) q
        * (angA σ r s * (3 / r - angGamma / r * (1 - s * deriv angH0 (s / r ^ angGamma) / angS r s)))|
        * r
      ≤ (4 + K) * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s)
          * angg d (angTheta d σ r s) q := by
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hS := angS_pos hr s
  have hA := angA_nonneg (s := s) hσ hr
  have hF : 0 ≤ angg d (angTheta d σ r s) q := by
    unfold angg
    have : 0 ≤ d ^ 2 / angTheta d σ r s := div_nonneg (sq_nonneg d) hΘ.le
    exact mul_nonneg this (Real.exp_pos _).le
  have hx : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hy : |s * deriv angH0 (s / r ^ angGamma) / angS r s| ≤ K := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    exact hKs s
  have h3 := abs_three_sub_gamma _ K hK hy
  unfold angGt
  set Θ := angTheta d σ r s
  set A := angA σ r s
  set S := angS r s
  set F := angg d Θ q
  set x := q / Θ
  set y := s * deriv angH0 (s / r ^ angGamma) / S
  have hexpr : |F * (x - 1) / Θ * (A * (3 / r - angGamma / r * (1 - y)))| * r
      = F * |x - 1| / Θ * A * |3 - angGamma * (1 - y)| := by
    have : A * (3 / r - angGamma / r * (1 - y)) = A / r * (3 - angGamma * (1 - y)) := by ring
    rw [this]
    simp only [abs_mul, abs_div, abs_of_pos hΘ, abs_of_pos hr, abs_of_nonneg hF,
      abs_of_nonneg hA]
    field_simp
  rw [hexpr]
  have h1 : |x - 1| ≤ 1 + x := by
    rw [abs_le]; constructor <;> linarith
  calc F * |x - 1| / Θ * A * |3 - angGamma * (1 - y)| ≤ F * (1 + x) / Θ * A * (4 + K) := by
        apply mul_le_mul _ h3 (abs_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hA
        apply div_le_div_of_nonneg_right _ hΘ.le
        exact mul_le_mul_of_nonneg_left h1 hF
    _ = (4 + K) * (A / Θ) * (1 + x) * F := by ring

end FBounds2

section FBounds3

/-- `S² ∂_s²Θ = A (2 h0'² - h0 h0'')`. -/
lemma angS_sq_Thetass {σ r s : ℝ} (hr : 0 < r) :
    angS r s ^ 2 * (angA σ r s * (2 * (deriv angH0 (s / r ^ angGamma)) ^ 2 / angS r s ^ 2
        - deriv (deriv angH0) (s / r ^ angGamma) / r ^ angGamma / angS r s))
      = angA σ r s * (2 * (deriv angH0 (s / r ^ angGamma)) ^ 2
          - angH0 (s / r ^ angGamma) * deriv (deriv angH0) (s / r ^ angGamma)) := by
  have hpos : r ^ angGamma ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hh0 : angH0 (s / r ^ angGamma) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_angH0 _)).ne'
  have hSe : angS r s = r ^ angGamma * angH0 (s / r ^ angGamma) := rfl
  have hS : angS r s ≠ 0 := (angS_pos hr s).ne'
  rw [hSe] at hS ⊢
  field_simp

/-- Bound for the first term of the second `s`-derivative of `F`. -/
lemma term1_bound {F P h A Θ Kd x : ℝ} (hF : 0 ≤ F) (hA : 0 ≤ A) (hΘ : 0 < Θ)
    (hAΘ : A / Θ ≤ 1) (hP : |P| ≤ 4 * (1 + x) ^ 2) (hh : h ^ 2 ≤ Kd ^ 2) :
    |F * P * (A * h) ^ 2 / Θ ^ 2| ≤ 4 * Kd ^ 2 * (A / Θ) * (1 + x) ^ 2 * F := by
  have h1 : |F * P * (A * h) ^ 2 / Θ ^ 2| = F * |P| * (A ^ 2 * h ^ 2) / Θ ^ 2 := by
    simp only [abs_div, abs_mul, abs_of_nonneg hF, abs_of_nonneg (sq_nonneg (A * h)),
      abs_of_nonneg (sq_nonneg Θ)]
    ring
  rw [h1]
  have h2 : F * |P| * (A ^ 2 * h ^ 2) ≤ F * (4 * (1 + x) ^ 2) * (A ^ 2 * Kd ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP hF) (mul_le_mul_of_nonneg_left hh (sq_nonneg A))
      (by positivity) (mul_nonneg hF (by positivity))
  have hτ0 : 0 ≤ A / Θ := div_nonneg hA hΘ.le
  have hmm : (A / Θ) * (A / Θ) ≤ A / Θ := by nlinarith
  have hnn : 0 ≤ 4 * Kd ^ 2 * (1 + x) ^ 2 * F :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) hF
  calc F * |P| * (A ^ 2 * h ^ 2) / Θ ^ 2
      ≤ F * (4 * (1 + x) ^ 2) * (A ^ 2 * Kd ^ 2) / Θ ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg Θ)
    _ = (A / Θ) * (A / Θ) * (4 * Kd ^ 2 * (1 + x) ^ 2 * F) := by ring
    _ ≤ (A / Θ) * (4 * Kd ^ 2 * (1 + x) ^ 2 * F) := mul_le_mul_of_nonneg_right hmm hnn
    _ = 4 * Kd ^ 2 * (A / Θ) * (1 + x) ^ 2 * F := by ring

/-- Bound for the second term of the second `s`-derivative of `F`. -/
lemma term2_bound {F Q A Θ x K : ℝ} (hF : 0 ≤ F) (hA : 0 ≤ A) (hΘ : 0 < Θ) (hx : 0 ≤ x)
    (hxa : |x - 1| ≤ 1 + x) (hQ : |Q| ≤ K) :
    |F * (x - 1) / Θ * (A * Q)| ≤ K * (A / Θ) * (1 + x) * F := by
  have h1 : |F * (x - 1) / Θ * (A * Q)| = F * |x - 1| * A * |Q| / Θ := by
    simp only [abs_div, abs_mul, abs_of_nonneg hF, abs_of_pos hΘ, abs_of_nonneg hA]
    ring
  rw [h1]
  have h2 : F * |x - 1| * A * |Q| ≤ F * (1 + x) * A * K :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxa hF) hA) hQ
      (abs_nonneg _) (mul_nonneg (mul_nonneg hF (by linarith)) hA)
  calc F * |x - 1| * A * |Q| / Θ ≤ F * (1 + x) * A * K / Θ := div_le_div_of_nonneg_right h2 hΘ.le
    _ = K * (A / Θ) * (1 + x) * F := by ring

/-- `S² |∂_s² F| ≤ (6Kd² + Kh) τ (1+x)² F`. -/
lemma Fss_bound {d σ r : ℝ} (Kd Kh : ℝ) (hKd : ∀ t, |deriv angH0 t| ≤ Kd)
    (hKh : ∀ t, |angH0 t * deriv (deriv angH0) t| ≤ Kh)
    (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (q s : ℝ) (hq : 0 ≤ q) :
    |angg d (angTheta d σ r s) q
          * (((q / angTheta d σ r s) ^ 2 - 4 * (q / angTheta d σ r s) + 2) / angTheta d σ r s ^ 2)
          * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
          * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
        + angGt d (angTheta d σ r s) q
          * (angA σ r s * (2 * (deriv angH0 (s / r ^ angGamma)) ^ 2 / angS r s ^ 2
            - deriv (deriv angH0) (s / r ^ angGamma) / r ^ angGamma / angS r s))|
        * angS r s ^ 2
      ≤ (6 * Kd ^ 2 + Kh) * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s) ^ 2
          * angg d (angTheta d σ r s) q := by
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hS := angS_pos hr s
  have hA := angA_nonneg (s := s) hσ hr
  have hτ1 := tau_le_one (s := s) (d := d) hr hσ hd
  have hF : 0 ≤ angg d (angTheta d σ r s) q := by
    unfold angg
    have : 0 ≤ d ^ 2 / angTheta d σ r s := div_nonneg (sq_nonneg d) hΘ.le
    exact mul_nonneg this (Real.exp_pos _).le
  have hx : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hSS := angS_sq_Thetass (σ := σ) (s := s) hr
  have hKd0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd 0)
  have hh : (deriv angH0 (s / r ^ angGamma)) ^ 2 ≤ Kd ^ 2 := by
    have h' := hKd (s / r ^ angGamma)
    nlinarith [abs_nonneg (deriv angH0 (s / r ^ angGamma)), sq_abs (deriv angH0 (s / r ^ angGamma))]
  have hP2 : |(q / angTheta d σ r s) ^ 2 - 4 * (q / angTheta d σ r s) + 2|
      ≤ 4 * (1 + q / angTheta d σ r s) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hx1 : |q / angTheta d σ r s - 1| ≤ 1 + q / angTheta d σ r s := by
    rw [abs_le]; constructor <;> linarith
  have hbig : |2 * (deriv angH0 (s / r ^ angGamma)) ^ 2
      - angH0 (s / r ^ angGamma) * deriv (deriv angH0) (s / r ^ angGamma)| ≤ 2 * Kd ^ 2 + Kh := by
    have h1 : |2 * (deriv angH0 (s / r ^ angGamma)) ^ 2| ≤ 2 * Kd ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have h2 := hKh (s / r ^ angGamma)
    calc _ ≤ |2 * (deriv angH0 (s / r ^ angGamma)) ^ 2|
          + |angH0 (s / r ^ angGamma) * deriv (deriv angH0) (s / r ^ angGamma)| := abs_sub _ _
      _ ≤ 2 * Kd ^ 2 + Kh := by linarith
  set Θ := angTheta d σ r s with hΘdef
  set A := angA σ r s
  set S := angS r s
  set F := angg d Θ q
  set x := q / Θ
  set h := deriv angH0 (s / r ^ angGamma)
  set h2 := deriv (deriv angH0) (s / r ^ angGamma)
  set h0 := angH0 (s / r ^ angGamma)
  set τ := A / Θ with hτdef
  have hS2 : 0 < S ^ 2 := by positivity
  have hT1 : (F * ((x ^ 2 - 4 * x + 2) / Θ ^ 2) * (-A * h / S) * (-A * h / S)) * S ^ 2
      = F * (x ^ 2 - 4 * x + 2) * (A * h) ^ 2 / Θ ^ 2 := by
    field_simp
  have hT2 : (F * (x - 1) / Θ * (A * (2 * h ^ 2 / S ^ 2 - h2 / r ^ angGamma / S))) * S ^ 2
      = F * (x - 1) / Θ * (A * (2 * h ^ 2 - h0 * h2)) := by
    rw [← hSS]
    ring
  have hsplit : angg d Θ q * ((x ^ 2 - 4 * x + 2) / Θ ^ 2) * (-A * h / S) * (-A * h / S)
      + angGt d Θ q * (A * (2 * h ^ 2 / S ^ 2 - h2 / r ^ angGamma / S))
      = (F * ((x ^ 2 - 4 * x + 2) / Θ ^ 2) * (-A * h / S) * (-A * h / S))
        + (F * (x - 1) / Θ * (A * (2 * h ^ 2 / S ^ 2 - h2 / r ^ angGamma / S))) := by
    unfold angGt
    rfl
  have key : ∀ y : ℝ, |y| * S ^ 2 = |y * S ^ 2| := fun y => by rw [abs_mul, abs_of_pos hS2]
  have hKh0 : 0 ≤ Kh := le_trans (abs_nonneg _) (hKh 0)
  have hτ1' : A / Θ ≤ 1 := hτ1
  have e1 := term1_bound (x := x) (P := x ^ 2 - 4 * x + 2) (h := h) (A := A) (Θ := Θ) (Kd := Kd)
    hF hA hΘ hτ1' hP2 hh
  have e2 := term2_bound (F := F) (Q := 2 * h ^ 2 - h0 * h2) (A := A) (Θ := Θ) (x := x) (K := 2 * Kd ^ 2 + Kh)
    hF hA hΘ hx hx1 hbig
  rw [hsplit, key, add_mul, hT1, hT2]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add e1 e2).trans ?_
  have hy : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
  have hz : 0 ≤ (2 * Kd ^ 2 + Kh) * (A / Θ) * F := by
    apply mul_nonneg (mul_nonneg (by positivity) (div_nonneg hA hΘ.le)) hF
  nlinarith [mul_le_mul_of_nonneg_left hy hz]

end FBounds3

section EtaChi

lemma angEta_eq_zero_of_lt {t : ℝ} (h : t < -2) : angEta t = 0 := by
  unfold angEta
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma deriv_angEta_of_lt {t : ℝ} (h : t < -2) : deriv angEta t = 0 := by
  have hev : angEta =ᶠ[nhds t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds h) (fun x hx => angEta_eq_zero_of_lt hx)
  rw [hev.deriv_eq, deriv_const]

lemma deriv2_angEta_of_lt {t : ℝ} (h : t < -2) : deriv (deriv angEta) t = 0 := by
  have hev : deriv angEta =ᶠ[nhds t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds h) (fun x hx => deriv_angEta_of_lt hx)
  rw [hev.deriv_eq, deriv_const]

lemma deriv_angEta_of_gt {t : ℝ} (h : -1 < t) : deriv angEta t = 0 := by
  have hev : angEta =ᶠ[nhds t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds h) (fun x hx => angEta_eq_one (le_of_lt hx))
  rw [hev.deriv_eq, deriv_const]

lemma deriv2_angEta_of_gt {t : ℝ} (h : -1 < t) : deriv (deriv angEta) t = 0 := by
  have hev : deriv angEta =ᶠ[nhds t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds h) (fun x hx => deriv_angEta_of_gt hx)
  rw [hev.deriv_eq, deriv_const]

lemma deriv_angEta_nonneg (t : ℝ) : 0 ≤ deriv angEta t := by
  have hm : Monotone angEta := by
    intro x y hxy
    unfold angEta
    exact Real.smoothTransition.monotone (by linarith)
  exact hm.deriv_nonneg

lemma angChi_deriv_bdd (r0 : ℝ) (hr0 : 0 < r0) :
    ∃ K : ℝ, ∀ r : ℝ, |deriv (fun x => angChi r0 x) r| ≤ K := by
  refine (deriv_bdd_of_locally_const (f := fun x => angChi r0 x) (contDiff_top_angChi r0)
    (a := r0 / 2) (b := r0) ?_).1
  intro t ht
  rcases ht with h | h
  · refine Filter.eventually_of_mem (Iio_mem_nhds h) (fun x hx => ?_)
    show angChi r0 x = angChi r0 t
    rw [angChi_eq_one hr0 (le_of_lt hx), angChi_eq_one hr0 (le_of_lt h)]
  · refine Filter.eventually_of_mem (Ioi_mem_nhds h) (fun x hx => ?_)
    show angChi r0 x = angChi r0 t
    rw [angChi_eq_zero hr0 (le_of_lt hx), angChi_eq_zero hr0 (le_of_lt h)]

/-- The `η`-derivative in `r` appearing in `∂_r Ψ`. -/
noncomputable def angEtaR (a r s : ℝ) : ℝ :=
  deriv angEta (s / angB a r)
    * (-(s * ((-(4 * a / r ^ 2) + 2 * angGamma * r ^ (2 * angGamma - 1)) / (2 * angB a r)))
        / angB a r ^ 2)

/-- `∂_s η(s/B)`. -/
noncomputable def angEtaS (a r s : ℝ) : ℝ :=
  deriv angEta (s / angB a r) * (1 / angB a r)

/-- `∂_s² η(s/B)`. -/
noncomputable def angEtaSS (a r s : ℝ) : ℝ :=
  deriv (deriv angEta) (s / angB a r) * (1 / angB a r) * (1 / angB a r)

/-- `∂_r F`. -/
noncomputable def angFr (d σ r s q : ℝ) : ℝ :=
  angGt d (angTheta d σ r s) q
    * (angA σ r s * (3 / r - angGamma / r * (1 - s * deriv angH0 (s / r ^ angGamma) / angS r s)))

/-- `∂_s F`. -/
noncomputable def angFs (d σ r s q : ℝ) : ℝ :=
  angGt d (angTheta d σ r s) q * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)

/-- `∂_s² F`. -/
noncomputable def angFss (d σ r s q : ℝ) : ℝ :=
  angg d (angTheta d σ r s) q
      * (((q / angTheta d σ r s) ^ 2 - 4 * (q / angTheta d σ r s) + 2) / (angTheta d σ r s) ^ 2)
      * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
      * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)
    + angGt d (angTheta d σ r s) q
      * (angA σ r s * (2 * (deriv angH0 (s / r ^ angGamma)) ^ 2 / angS r s ^ 2
          - deriv (deriv angH0) (s / r ^ angGamma) / r ^ angGamma / angS r s))

end EtaChi

section PsiDerivs

variable {a d σ r0 : ℝ}

lemma hasDerivAt_Psi_r' (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    HasDerivAt (fun x => angPsi a d σ r0 x s q)
      (deriv (fun x => angChi r0 x) r * (angEta (s / angB a r) * angF d σ r s q)
        + angChi r0 r * (angEtaR a r s * angF d σ r s q
          + angEta (s / angB a r) * angFr d σ r s q)) r := by
  have hχ : HasDerivAt (fun x => angChi r0 x) (deriv (fun x => angChi r0 x) r) r :=
    ((contDiff_top_angChi r0).differentiable (by simp) r).hasDerivAt
  have hη := hasDerivAt_eta_r ha hr s
  have hF := hasDerivAt_F_r (d := d) (σ := σ) hr hσ hd q s
  have H := (hχ.mul hη).mul hF
  exact H.congr_deriv (by
    unfold angEtaR angFr angF angg
    simp only [Pi.mul_apply]
    ring)

lemma hasDerivAt_Psi_s' {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    HasDerivAt (fun y => angPsi a d σ r0 r y q)
      (angChi r0 r * (angEtaS a r s * angF d σ r s q + angEta (s / angB a r) * angFs d σ r s q)) s := by
  have hfun : (fun y => angPsi a d σ r0 r y q)
      = fun y => angChi r0 r * (angEta (y / angB a r) * angg d (angTheta d σ r y) q) := by
    funext y
    unfold angPsi angF angg
    ring
  rw [hfun]
  exact (hasDerivAt_Psi_s (a := a) (r0 := r0) hr hσ hd s q).congr_deriv
    (by unfold angEtaS angFs angF angg; ring)

lemma deriv_Psi_s_eq {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    deriv (fun y => angPsi a d σ r0 r y q) s
      = angChi r0 r * (angEtaS a r s * angF d σ r s q + angEta (s / angB a r) * angFs d σ r s q) :=
  (hasDerivAt_Psi_s' (a := a) (r0 := r0) hr hσ hd s q).deriv

lemma deriv_Psi_ss_eq {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    deriv (fun y => deriv (fun y' => angPsi a d σ r0 r y' q) y) s
      = angChi r0 r * (angEtaSS a r s * angF d σ r s q
          + 2 * angEtaS a r s * angFs d σ r s q
          + angEta (s / angB a r) * angFss d σ r s q) := by
  have hfun : (fun y => deriv (fun y' => angPsi a d σ r0 r y' q) y)
      = fun y => angChi r0 r * (deriv angEta (y / angB a r) * (1 / angB a r)
          * angg d (angTheta d σ r y) q
        + angEta (y / angB a r) * (angGt d (angTheta d σ r y) q
          * (-(angA σ r y) * deriv angH0 (y / r ^ angGamma) / angS r y))) := by
    funext y
    rw [deriv_Psi_s_eq (a := a) (r0 := r0) hr hσ hd y q]
    unfold angEtaS angFs angF angg
    ring
  rw [hfun, (hasDerivAt_Psi_ss (a := a) (r0 := r0) hr hσ hd s q).deriv]
  unfold angEtaSS angEtaS angFss angFs angF angg
  ring

end PsiDerivs


section PPFormula

variable {a d σ r0 : ℝ}

lemma deriv_Psi_r_eq (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    deriv (fun x => angPsi a d σ r0 x s q) r
      = deriv (fun x => angChi r0 x) r * (angEta (s / angB a r) * angF d σ r s q)
        + angChi r0 r * (angEtaR a r s * angF d σ r s q + angEta (s / angB a r) * angFr d σ r s q) :=
  (hasDerivAt_Psi_r' (a := a) (r0 := r0) ha hr hσ hd s q).deriv

lemma deriv_Psi_q_eq {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    deriv (fun w => angPsi a d σ r0 r s w) q
      = angChi r0 r * angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s) :=
  (hasDerivAt_Psi_q (a := a) (r0 := r0) hr hσ hd s q).deriv

lemma deriv_Psi_qq_eq {r : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (s q : ℝ) :
    deriv (fun w => deriv (fun w' => angPsi a d σ r0 r s w') w) q
      = angChi r0 r * angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2) := by
  have hfun : (fun w => deriv (fun w' => angPsi a d σ r0 r s w') w)
      = fun w => angChi r0 r * angEta (s / angB a r) * (-(angF d σ r s w) / angTheta d σ r s) := by
    funext w
    exact (hasDerivAt_Psi_q (a := a) (r0 := r0) hr hσ hd s w).deriv
  rw [hfun]
  exact (hasDerivAt_Psi_qq (a := a) (r0 := r0) hr hσ hd s q).deriv

/-- The profile operator `𝒟(Φ)` written with the slice derivatives. -/
noncomputable def angPP (a d σ r0 ε r s q : ℝ) : ℝ :=
  -s * (deriv (fun x => angChi r0 x) r * (angEta (s / angB a r) * angF d σ r s q)
      + angChi r0 r * (angEtaR a r s * angF d σ r s q + angEta (s / angB a r) * angFr d σ r s q))
  - (q / r ^ 3 + ε * a / r ^ 2)
      * (angChi r0 r * (angEtaS a r s * angF d σ r s q + angEta (s / angB a r) * angFs d σ r s q))
  + 2 * σ * (angChi r0 r * (angEtaSS a r s * angF d σ r s q
      + 2 * angEtaS a r s * angFs d σ r s q + angEta (s / angB a r) * angFss d σ r s q))
  + 8 * σ * r ^ 2 * (angChi r0 r * (angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s))
      + q * (angChi r0 r * (angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2))))

lemma pairOp_angPP {a d σ r0 : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hd : d ≠ 0) (hr0 : r0 ≠ 0)
    (ε : ℝ) {z u : Pos} (hz : z ≠ 0) :
    pairOp ε a σ (angPhi a d σ r0) z u
      = angPP a d σ r0 ε ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [pairOp_angPhi_eq ha hσ hd hr0 ε hz ‖z‖ (-inner ℝ z u / ‖z‖)
    (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) rfl rfl rfl]
  rw [deriv_Psi_r_eq ha.le hr hσ.le hd, deriv_Psi_s_eq hr hσ.le hd, deriv_Psi_ss_eq hr hσ.le hd,
    deriv_Psi_q_eq hr hσ.le hd, deriv_Psi_qq_eq hr hσ.le hd]
  unfold angPP
  ring

end PPFormula

section Rho

lemma rho_pow8 {r : ℝ} (hr : 0 < r) : (r ^ angGamma) ^ 8 = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  unfold angGamma
  norm_num

lemma rho_pos {r : ℝ} (hr : 0 < r) : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _

lemma rho_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : r ^ angGamma ≤ 1 :=
  Real.rpow_le_one hr.le hr1 (by unfold angGamma; norm_num)

lemma rpow_five_quarter {r : ℝ} (hr : 0 < r) : r ^ (5 / 4 : ℝ) = (r ^ angGamma) ^ 10 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  unfold angGamma
  norm_num

lemma rpow_two_gamma_minus_one {r : ℝ} (hr : 0 < r) :
    r ^ (2 * angGamma - 1) = (r ^ angGamma) ^ 2 / r := by
  rw [Real.rpow_sub hr, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 2
  unfold angGamma
  norm_num

lemma angB_ge_rho (a : ℝ) (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) : r ^ angGamma ≤ angB a r := by
  unfold angB
  have h1 : r ^ angGamma = Real.sqrt ((r ^ angGamma) ^ 2) := by
    rw [Real.sqrt_sq (rho_pos hr).le]
  have h2 : (r ^ angGamma) ^ 2 = r ^ (2 * angGamma) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    norm_num
    ring
  rw [h1]
  apply Real.sqrt_le_sqrt
  have : 0 ≤ 4 * a / r := by positivity
  linarith

lemma angH0_le_two {t : ℝ} (ht : t ≤ 2) : angH0 t ≤ 2 := by
  rcases le_total t 1 with h | h
  · rw [angH0_eq_one h]; norm_num
  · unfold angH0
    have h1 := Real.smoothTransition.le_one (t - 1)
    have h2 := Real.smoothTransition.nonneg (t - 1)
    nlinarith

lemma angS_le_two_rho {r s : ℝ} (hr : 0 < r) (hs : s ≤ 2 * r ^ angGamma) :
    angS r s ≤ 2 * r ^ angGamma := by
  unfold angS
  have hp := rho_pos hr
  have ht : s / r ^ angGamma ≤ 2 := by
    rw [div_le_iff₀ hp]; linarith
  have := angH0_le_two ht
  nlinarith

lemma angS_ge_rho {r s : ℝ} (hr : 0 < r) : r ^ angGamma ≤ angS r s := one_le_angS hr s

/-- On the region `2 r^γ < s` the `r`-derivative of `F` is the explicit one of the cancellation identity. -/
lemma Fr_region1 {d σ r : ℝ} (hσ : 0 < σ) (hd : d ≠ 0) (hr : 0 < r) (q s : ℝ)
    (hs : 2 * r ^ angGamma < s) :
    angFr d σ r s q = angF d σ r s q * (q - angTheta d σ r s) / (angTheta d σ r s) ^ 2
      * (8 * σ * r ^ 2 / s) := by
  have hp := rho_pos hr
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; linarith
  have hS : angS r s = s := angS_eq_self hr hs.le
  have h' : deriv angH0 (s / r ^ angGamma) = 1 :=
    deriv_angH0_of_gt ((lt_div_iff₀ hp).mpr (by linarith))
  unfold angFr angGt angA angg angF
  rw [hS, h']
  simp only [mul_one, div_self hs0, sub_self, mul_zero, sub_zero]
  have hΘ := (angTheta_pos hr hσ.le hd (s := s)).ne'
  field_simp <;> ring

end Rho

section EtaCut

/-- The cut-off part of `𝒟(Ψ)`: the terms containing a derivative of `η`. -/
noncomputable def angCut (a d σ r0 ε r s q : ℝ) : ℝ :=
  -s * (angChi r0 r * (angEtaR a r s * angF d σ r s q))
  - (q / r ^ 3 + ε * a / r ^ 2) * (angChi r0 r * (angEtaS a r s * angF d σ r s q))

/-- Algebraic helper: `ρ² / (ρ⁸) / B ≤ ρ^{-7}` for `B ≥ ρ`. -/
lemma aux_RB {ρ r B : ℝ} (hρ : 0 < ρ) (h8 : ρ ^ 8 = r) (hB : ρ ≤ B) :
    ρ ^ 2 / r / B ≤ (ρ ^ 7)⁻¹ := by
  subst h8
  calc ρ ^ 2 / ρ ^ 8 / B ≤ ρ ^ 2 / ρ ^ 8 / ρ :=
        div_le_div_of_nonneg_left (by positivity) hρ hB
    _ = (ρ ^ 7)⁻¹ := by field_simp

/-- Upper bound for the cut-off part, with `η' ≥ 0` and `η' = 0` outside `[-2,-1]`. -/
lemma angCut_le {a d σ r0 ε r s q K1 : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hd : d ≠ 0) (hr : 0 < r)
    (hq : 0 ≤ q) (hε : |ε| ≤ 1) (hK1 : ∀ t, |deriv angEta t| ≤ K1)
    (hc0 : 0 ≤ angChi r0 r) (hc1 : angChi r0 r ≤ 1) :
    angCut a d σ r0 ε r s q ≤ 4 * angGamma * K1 * ((r ^ angGamma) ^ 7)⁻¹ * angF d σ r s q := by
  have hρ := rho_pos hr
  have hB : 0 < angB a r := lt_of_lt_of_le hρ (angB_ge_rho a ha hr)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) (angTheta_pos hr hσ.le hd (s := s)).le)
      (Real.exp_pos _).le
  have hγ0 : 0 ≤ 4 * angGamma := by unfold angGamma; norm_num
  have hR0 : 0 < r ^ (2 * angGamma - 1) := Real.rpow_pos_of_pos hr _
  have hKnn : 0 ≤ K1 := le_trans (abs_nonneg _) (hK1 0)
  have hinv : 0 ≤ ((r ^ angGamma) ^ 7)⁻¹ := inv_nonneg.mpr (pow_nonneg hρ.le 7)
  have hkey : angCut a d σ r0 ε r s q
      = (angChi r0 r * angF d σ r s q * deriv angEta (s / angB a r) / angB a r)
        * ((s / angB a r) ^ 2 * (angGamma * r ^ (2 * angGamma - 1) - 2 * a / r ^ 2)
            - (q / r ^ 3 + ε * a / r ^ 2)) := by
    unfold angCut angEtaR angEtaS
    field_simp
    ring
  have hD0 : 0 ≤ deriv angEta (s / angB a r) := deriv_angEta_nonneg _
  have hDK : deriv angEta (s / angB a r) ≤ K1 := le_trans (le_abs_self _) (hK1 _)
  rcases eq_or_lt_of_le hD0 with h0 | hpos
  · rw [hkey, ← h0]
    simp only [mul_zero, zero_div, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg hγ0 hKnn) hinv) hF0
  · have hlo : -2 ≤ s / angB a r := by
      by_contra h
      push_neg at h
      exact absurd (deriv_angEta_of_lt h) hpos.ne'
    have hhi : s / angB a r ≤ -1 := by
      by_contra h
      push_neg at h
      exact absurd (deriv_angEta_of_gt h) hpos.ne'
    have hT1 : 1 ≤ (s / angB a r) ^ 2 := by nlinarith
    have hT4 : (s / angB a r) ^ 2 ≤ 4 := by nlinarith
    have hγpos : 0 < angGamma := by unfold angGamma; norm_num
    have hA : 0 ≤ a / r ^ 2 := by positivity
    have hQ : 0 ≤ q / r ^ 3 := by positivity
    have hεA : -(a / r ^ 2) ≤ ε * a / r ^ 2 := by
      have := abs_le.mp hε
      have : ε * a / r ^ 2 = ε * (a / r ^ 2) := by ring
      rw [this]
      nlinarith [this]
    have hbr : (s / angB a r) ^ 2 * (angGamma * r ^ (2 * angGamma - 1) - 2 * a / r ^ 2)
        - (q / r ^ 3 + ε * a / r ^ 2) ≤ 4 * angGamma * r ^ (2 * angGamma - 1) := by
      have e1 : 2 * a / r ^ 2 = 2 * (a / r ^ 2) := by ring
      have e2 : (s / angB a r) ^ 2 * (2 * a / r ^ 2) ≥ 2 * a / r ^ 2 := by
        rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 hT1) hA]
      have e3 : (s / angB a r) ^ 2 * (angGamma * r ^ (2 * angGamma - 1))
          ≤ 4 * (angGamma * r ^ (2 * angGamma - 1)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hT4) (mul_nonneg hγpos.le hR0.le)]
      nlinarith
    have hpref : 0 ≤ angChi r0 r * angF d σ r s q * deriv angEta (s / angB a r) / angB a r :=
      div_nonneg (mul_nonneg (mul_nonneg hc0 hF0) hD0) hB.le
    have hstep := mul_le_mul_of_nonneg_left hbr hpref
    have hR : r ^ (2 * angGamma - 1) / angB a r ≤ ((r ^ angGamma) ^ 7)⁻¹ := by
      rw [rpow_two_gamma_minus_one hr]
      exact aux_RB hρ (rho_pow8 hr) (angB_ge_rho a ha hr)
    have hcD : angChi r0 r * deriv angEta (s / angB a r) ≤ 1 * K1 :=
      mul_le_mul hc1 hDK hD0 zero_le_one
    have hcDR : (angChi r0 r * deriv angEta (s / angB a r)) * (r ^ (2 * angGamma - 1) / angB a r)
        ≤ (1 * K1) * ((r ^ angGamma) ^ 7)⁻¹ :=
      mul_le_mul hcD hR (div_nonneg hR0.le hB.le) (mul_nonneg zero_le_one hKnn)
    calc angCut a d σ r0 ε r s q
        = _ := hkey
      _ ≤ _ := hstep
      _ = (4 * angGamma * angF d σ r s q)
            * ((angChi r0 r * deriv angEta (s / angB a r)) * (r ^ (2 * angGamma - 1) / angB a r)) := by
          ring
      _ ≤ (4 * angGamma * angF d σ r s q) * ((1 * K1) * ((r ^ angGamma) ^ 7)⁻¹) :=
          mul_le_mul_of_nonneg_left hcDR (mul_nonneg hγ0 hF0)
      _ = 4 * angGamma * K1 * ((r ^ angGamma) ^ 7)⁻¹ * angF d σ r s q := by ring

end EtaCut


section TermBounds

lemma inv_pow_le' {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {j k : ℕ} (h : j ≤ k) :
    (ρ ^ j)⁻¹ ≤ (ρ ^ k)⁻¹ :=
  inv_anti₀ (pow_pos hρ k) (pow_le_pow_of_le_one hρ.le hρ1 h)

lemma tau_q_identity {d σ r s q : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    q / r ^ 3 * (angA σ r s / angTheta d σ r s)
      = 8 * σ * (q / angTheta d σ r s) / (3 * angS r s) := by
  have hΘ := (angTheta_pos hr hσ hd (s := s)).ne'
  have hS := (angS_pos hr s).ne'
  unfold angA
  field_simp <;> ring

/-- `(q/r³) |∂_s F| ≤ C (1+x)² F ρ^{-2}`. -/
lemma bnd_qFs {d σ r s q Kd : ℝ} (hKd : ∀ t, |deriv angH0 t| ≤ Kd) (hK0 : 0 ≤ Kd)
    (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q) :
    q / r ^ 3 * |angFs d σ r s q|
      ≤ 8 * σ * Kd / 3 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q)
        * ((r ^ angGamma) ^ 2)⁻¹ := by
  have hρ := rho_pos hr
  have hS : r ^ angGamma ≤ angS r s := angS_ge_rho hr
  have hSpos : 0 < angS r s := angS_pos hr s
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hFs : |angFs d σ r s q| * angS r s
      ≤ Kd * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s) * angF d σ r s q :=
    Fs_bound Kd hKd hr hσ hd q s hq
  have hid := tau_q_identity (q := q) (s := s) hr hσ hd
  have hq3 : 0 ≤ q / r ^ 3 := div_nonneg hq (pow_nonneg hr.le 3)
  have hX0 : 0 ≤ q / r ^ 3 * |angFs d σ r s q| := mul_nonneg hq3 (abs_nonneg _)
  have h1 : q / r ^ 3 * |angFs d σ r s q| * angS r s ^ 2
      ≤ 8 * σ * Kd / 3 * ((q / angTheta d σ r s) * (1 + q / angTheta d σ r s)
          * angF d σ r s q) := by
    calc q / r ^ 3 * |angFs d σ r s q| * angS r s ^ 2
        = (q / r ^ 3) * (|angFs d σ r s q| * angS r s) * angS r s := by ring
      _ ≤ (q / r ^ 3) * (Kd * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s)
            * angF d σ r s q) * angS r s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFs hq3) hSpos.le
      _ = Kd * ((q / r ^ 3) * (angA σ r s / angTheta d σ r s)) * angS r s
            * (1 + q / angTheta d σ r s) * angF d σ r s q := by ring
      _ = Kd * (8 * σ * (q / angTheta d σ r s) / (3 * angS r s)) * angS r s
            * (1 + q / angTheta d σ r s) * angF d σ r s q := by rw [hid]
      _ = 8 * σ * Kd / 3 * ((q / angTheta d σ r s) * (1 + q / angTheta d σ r s)
          * angF d σ r s q) := by field_simp <;> ring
  have hpow : (r ^ angGamma) ^ 2 ≤ angS r s ^ 2 := pow_le_pow_left₀ hρ.le hS 2
  have h2 : q / r ^ 3 * |angFs d σ r s q| * (r ^ angGamma) ^ 2
      ≤ 8 * σ * Kd / 3 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) := by
    have hm : 8 * σ * Kd / 3 * ((q / angTheta d σ r s) * (1 + q / angTheta d σ r s)
          * angF d σ r s q)
        ≤ 8 * σ * Kd / 3 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        hσ) hK0) (by norm_num))
      exact mul_le_mul_of_nonneg_right (by nlinarith) hF0
    have hm2 := mul_le_mul_of_nonneg_left hpow hX0
    nlinarith
  rw [le_mul_inv_iff₀ (pow_pos hρ 2)]
  exact h2

end TermBounds

section TermBounds2

/-- `(a/r²) |∂_s F| ≤ K0 Kd (1+x) F ρ^{-7}`. -/
lemma bnd_aFs {d σ r s q a Kd K0 : ℝ} (hKd : ∀ t, |deriv angH0 t| ≤ Kd) (hKd0 : 0 ≤ Kd)
    (ha : 0 ≤ a) (hK0 : 0 ≤ K0) (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q)
    (hat : a * (angA σ r s / angTheta d σ r s) ≤ K0 * r ^ (5 / 4 : ℝ)) :
    a / r ^ 2 * |angFs d σ r s q|
      ≤ Kd * K0 * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
  have hρ := rho_pos hr
  have hρ8 := rho_pow8 hr
  have hS : r ^ angGamma ≤ angS r s := angS_ge_rho hr
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hW0 : 0 ≤ (1 + q / angTheta d σ r s) * angF d σ r s q :=
    mul_nonneg (by linarith) hF0
  have hFs : |angFs d σ r s q| * angS r s
      ≤ Kd * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s) * angF d σ r s q :=
    Fs_bound Kd hKd hr hσ hd q s hq
  have hat' : a * (angA σ r s / angTheta d σ r s) ≤ K0 * (r ^ angGamma) ^ 10 := by
    rw [rpow_five_quarter hr] at hat
    exact hat
  have hr2 : r ^ 2 = (r ^ angGamma) ^ 16 := by
    rw [show (r ^ angGamma) ^ 16 = ((r ^ angGamma) ^ 8) ^ 2 by ring, hρ8]
  set X := a / r ^ 2 * |angFs d σ r s q| with hXdef
  have hX0 : 0 ≤ X := mul_nonneg (div_nonneg ha (sq_nonneg r)) (abs_nonneg _)
  have h1 : X * angS r s * r ^ 2
      ≤ Kd * (K0 * (r ^ angGamma) ^ 10) * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by
    calc X * angS r s * r ^ 2
        = a * (|angFs d σ r s q| * angS r s) := by
          rw [hXdef]; field_simp <;> ring
      _ ≤ a * (Kd * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s)
            * angF d σ r s q) := mul_le_mul_of_nonneg_left hFs ha
      _ = Kd * (a * (angA σ r s / angTheta d σ r s))
            * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by ring
      _ ≤ Kd * (K0 * (r ^ angGamma) ^ 10) * ((1 + q / angTheta d σ r s) * angF d σ r s q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hat' hKd0) hW0
  have h2 : X * (r ^ angGamma) ^ 17 ≤ X * angS r s * r ^ 2 := by
    rw [hr2]
    calc X * (r ^ angGamma) ^ 17 = (X * r ^ angGamma) * (r ^ angGamma) ^ 16 := by ring
      _ ≤ (X * angS r s) * (r ^ angGamma) ^ 16 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hS hX0
      _ = X * angS r s * (r ^ angGamma) ^ 16 := rfl
  have h3 : X * (r ^ angGamma) ^ 7 * (r ^ angGamma) ^ 10
      ≤ Kd * K0 * ((1 + q / angTheta d σ r s) * angF d σ r s q) * (r ^ angGamma) ^ 10 := by
    calc X * (r ^ angGamma) ^ 7 * (r ^ angGamma) ^ 10
        = X * (r ^ angGamma) ^ 17 := by ring
      _ ≤ X * angS r s * r ^ 2 := h2
      _ ≤ Kd * (K0 * (r ^ angGamma) ^ 10) * ((1 + q / angTheta d σ r s) * angF d σ r s q) := h1
      _ = Kd * K0 * ((1 + q / angTheta d σ r s) * angF d σ r s q) * (r ^ angGamma) ^ 10 := by ring
  rw [le_mul_inv_iff₀ (pow_pos hρ 7)]
  exact le_of_mul_le_mul_right h3 (pow_pos hρ 10)

/-- `|∂_s² F| ≤ (6Kd²+Kh) (1+x)² F ρ^{-2}`. -/
lemma bnd_Fss {d σ r s q Kd Kh : ℝ} (hKd : ∀ t, |deriv angH0 t| ≤ Kd) (hKh : ∀ t, |angH0 t * deriv (deriv angH0) t| ≤ Kh)
    (hKh0 : 0 ≤ Kh) (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q) :
    |angFss d σ r s q| ≤ (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q)
        * ((r ^ angGamma) ^ 2)⁻¹ := by
  have hρ := rho_pos hr
  have hS : r ^ angGamma ≤ angS r s := angS_ge_rho hr
  have hSpos : 0 < angS r s := angS_pos hr s
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hKd0 : 0 ≤ 6 * Kd ^ 2 + Kh := by nlinarith [sq_nonneg Kd]
  have hτ0 : 0 ≤ angA σ r s / angTheta d σ r s := div_nonneg (angA_nonneg hσ hr) hΘ.le
  have hτ1 := tau_le_one (s := s) hr hσ hd
  have hSS : angFss d σ r s q * 1 = angFss d σ r s q := mul_one _
  have hfs := Fss_bound (d := d) (σ := σ) (r := r) Kd Kh hKd hKh hr hσ hd q s hq
  have hfs' : |angFss d σ r s q| * angS r s ^ 2
      ≤ (6 * Kd ^ 2 + Kh) * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s) ^ 2
          * angF d σ r s q := hfs
  have hW0 : 0 ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q := mul_nonneg (sq_nonneg _) hF0
  have h1 : |angFss d σ r s q| * angS r s ^ 2
      ≤ (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) := by
    have hm : (6 * Kd ^ 2 + Kh) * (angA σ r s / angTheta d σ r s) ≤ 6 * Kd ^ 2 + Kh := by
      have := mul_le_mul_of_nonneg_left hτ1 hKd0
      linarith
    calc |angFss d σ r s q| * angS r s ^ 2
        ≤ (6 * Kd ^ 2 + Kh) * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s) ^ 2
            * angF d σ r s q := hfs'
      _ = ((6 * Kd ^ 2 + Kh) * (angA σ r s / angTheta d σ r s))
            * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) := by ring
      _ ≤ (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) :=
          mul_le_mul_of_nonneg_right hm hW0
  have hpow : (r ^ angGamma) ^ 2 ≤ angS r s ^ 2 := pow_le_pow_left₀ hρ.le hS 2
  have h2 : |angFss d σ r s q| * (r ^ angGamma) ^ 2
      ≤ (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) :=
    le_trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) h1
  rw [le_mul_inv_iff₀ (pow_pos hρ 2)]
  exact h2

end TermBounds2

section TermBounds3

lemma aux_rho_r {ρ r : ℝ} (hρ : 0 < ρ) (h8 : ρ ^ 8 = r) : ρ / r = (ρ ^ 7)⁻¹ := by
  subst h8
  field_simp <;> ring

lemma aux_inv_mul {ρ : ℝ} {X Y : ℝ} (hρ : 0 < ρ) {k : ℕ} (h : X * ρ ^ k ≤ Y) :
    X ≤ Y * (ρ ^ k)⁻¹ := by
  rw [le_mul_inv_iff₀ (pow_pos hρ k)]
  exact h

lemma abs_etaS_mul_B {a r s : ℝ} (hB : 0 < angB a r) :
    |angEtaS a r s| * angB a r = |deriv angEta (s / angB a r)| := by
  unfold angEtaS
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hB)]
  field_simp

lemma abs_etaSS_mul_B2 {a r s : ℝ} (hB : 0 < angB a r) :
    |angEtaSS a r s| * angB a r ^ 2 = |deriv (deriv angEta) (s / angB a r)| := by
  unfold angEtaSS
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hB)]
  field_simp

/-- `|∂_s η(s/B)| |∂_s F| ≤ K1 Kd (1+x) F ρ^{-2}`. -/
lemma bnd_esFs {d σ r s q a K1 Kd : ℝ} (hK1 : ∀ t, |deriv angEta t| ≤ K1) (hKd : ∀ t, |deriv angH0 t| ≤ Kd)
    (hK1' : 0 ≤ K1) (hKd0 : 0 ≤ Kd) (ha : 0 ≤ a) (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q) :
    |angEtaS a r s| * |angFs d σ r s q| ≤ K1 * Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)
        * ((r ^ angGamma) ^ 2)⁻¹ := by
  have hρ := rho_pos hr
  have hB : 0 < angB a r := lt_of_lt_of_le hρ (angB_ge_rho a ha hr)
  have hBρ : r ^ angGamma ≤ angB a r := angB_ge_rho a ha hr
  have hS : r ^ angGamma ≤ angS r s := angS_ge_rho hr
  have hSpos : 0 < angS r s := angS_pos hr s
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hW0 : 0 ≤ (1 + q / angTheta d σ r s) * angF d σ r s q := mul_nonneg (by linarith) hF0
  have hτ0 : 0 ≤ angA σ r s / angTheta d σ r s := div_nonneg (angA_nonneg hσ hr) hΘ.le
  have hτ1 := tau_le_one (s := s) hr hσ hd
  have hes : |angEtaS a r s| * (r ^ angGamma) ≤ K1 := by
    have h := abs_etaS_mul_B (a := a) (r := r) (s := s) hB
    have hnn : 0 ≤ |angEtaS a r s| := abs_nonneg _
    nlinarith [hK1 (s / angB a r), mul_le_mul_of_nonneg_left hBρ hnn]
  have hfs : |angFs d σ r s q| * (r ^ angGamma)
      ≤ Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by
    have h := Fs_bound Kd hKd hr hσ hd q s hq
    have h' : |angFs d σ r s q| * angS r s
        ≤ Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by
      calc |angFs d σ r s q| * angS r s
          ≤ Kd * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s) * angF d σ r s q := h
        _ = Kd * (angA σ r s / angTheta d σ r s) * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by ring
        _ ≤ Kd * 1 * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by
            apply mul_le_mul_of_nonneg_right _ hW0
            exact mul_le_mul_of_nonneg_left hτ1 hKd0
        _ = Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by ring
    nlinarith [abs_nonneg (angFs d σ r s q), mul_le_mul_of_nonneg_left hS (abs_nonneg (angFs d σ r s q))]
  have hY := mul_le_mul hes hfs (mul_nonneg (abs_nonneg _) hρ.le) hK1'
  have hY' : |angEtaS a r s| * |angFs d σ r s q| * (r ^ angGamma) ^ 2
      ≤ K1 * (Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)) := by
    calc |angEtaS a r s| * |angFs d σ r s q| * (r ^ angGamma) ^ 2
        = (|angEtaS a r s| * (r ^ angGamma)) * (|angFs d σ r s q| * (r ^ angGamma)) := by ring
      _ ≤ K1 * (Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)) := hY
  rw [le_mul_inv_iff₀ (pow_pos hρ 2)]
  calc |angEtaS a r s| * |angFs d σ r s q| * (r ^ angGamma) ^ 2
      ≤ K1 * (Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)) := hY'
    _ = K1 * Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by ring

/-- `|∂_s² η(s/B)| ≤ K2 ρ^{-2}`. -/
lemma bnd_ess {a r s K2 : ℝ} (hK2 : ∀ t, |deriv (deriv angEta) t| ≤ K2) (ha : 0 ≤ a) (hr : 0 < r) :
    |angEtaSS a r s| ≤ K2 * ((r ^ angGamma) ^ 2)⁻¹ := by
  have hρ := rho_pos hr
  have hB : 0 < angB a r := lt_of_lt_of_le hρ (angB_ge_rho a ha hr)
  have h := abs_etaSS_mul_B2 (a := a) (r := r) (s := s) hB
  have hBρ : r ^ angGamma ≤ angB a r := angB_ge_rho a ha hr
  have hnn : 0 ≤ |angEtaSS a r s| := abs_nonneg _
  have hsq : (r ^ angGamma) ^ 2 ≤ angB a r ^ 2 := pow_le_pow_left₀ hρ.le hBρ 2
  have h1 : |angEtaSS a r s| * (r ^ angGamma) ^ 2 ≤ K2 :=
    calc |angEtaSS a r s| * (r ^ angGamma) ^ 2 ≤ |angEtaSS a r s| * angB a r ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hnn
      _ = |deriv (deriv angEta) (s / angB a r)| := h
      _ ≤ K2 := hK2 _
  rw [le_mul_inv_iff₀ (pow_pos hρ 2)]
  exact h1

end TermBounds3

section TermBounds4

/-- `|s| |∂_r F| ≤ (4+K)(4K0+4) (1+x) F ρ^{-7}` on the region `|s| ≤ 2B + 2ρ`. -/
lemma bnd_sFr {d σ r s q a K K0 : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hKs : ∀ t, |t * deriv angH0 (t / r ^ angGamma)| ≤ K * angS r t) (hK0 : 0 ≤ K0)
    (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q)
    (hat : a * (angA σ r s / angTheta d σ r s) ≤ K0 * r ^ (5 / 4 : ℝ))
    (hs1 : -(2 * angB a r) ≤ s) (hs2 : s ≤ 2 * r ^ angGamma) :
    |s| * |angFr d σ r s q|
      ≤ (4 + K) * (4 * K0 + 4) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
        * ((r ^ angGamma) ^ 7)⁻¹ := by
  have hρ := rho_pos hr
  have hρ8 := rho_pow8 hr
  have hB : 0 < angB a r := lt_of_lt_of_le hρ (angB_ge_rho a ha hr)
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hW0 : 0 ≤ (1 + q / angTheta d σ r s) * angF d σ r s q := mul_nonneg (by linarith) hF0
  have hτ0 : 0 ≤ angA σ r s / angTheta d σ r s := div_nonneg (angA_nonneg hσ hr) hΘ.le
  have hτ1 := tau_le_one (s := s) hr hσ hd
  have hBt := B_tau_le ha hr hτ0 hτ1 hK0 hat
  have hFr : |angFr d σ r s q| * r
      ≤ (4 + K) * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s)
          * angF d σ r s q :=
    Fr_bound K hK hKs hr hσ hd q s hq
  have habs : |s| ≤ 2 * angB a r + 2 * r ^ angGamma := by
    rw [abs_le]; constructor <;> linarith
  have hρτ : r ^ angGamma * (angA σ r s / angTheta d σ r s) ≤ r ^ angGamma :=
    mul_le_of_le_one_right hρ.le hτ1
  have hY : |s| * |angFr d σ r s q| * r
      ≤ (4 + K) * (4 * K0 + 4) * ((1 + q / angTheta d σ r s) * angF d σ r s q) * r ^ angGamma := by
    calc |s| * |angFr d σ r s q| * r = |s| * (|angFr d σ r s q| * r) := by ring
      _ ≤ (2 * angB a r + 2 * r ^ angGamma)
            * ((4 + K) * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s)
                * angF d σ r s q) :=
          mul_le_mul habs hFr (mul_nonneg (abs_nonneg _) hr.le) (by linarith)
      _ = (4 + K) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
            * (2 * (angB a r * (angA σ r s / angTheta d σ r s))
              + 2 * (r ^ angGamma * (angA σ r s / angTheta d σ r s))) := by ring
      _ ≤ (4 + K) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
            * ((4 * K0 + 4) * r ^ angGamma) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (by linarith) hW0)
      _ = (4 + K) * (4 * K0 + 4) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
            * r ^ angGamma := by ring
  have hfin : |s| * |angFr d σ r s q| * ((r ^ angGamma) ^ 7) * r ^ angGamma
      ≤ (4 + K) * (4 * K0 + 4) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
          * r ^ angGamma := by
    calc |s| * |angFr d σ r s q| * ((r ^ angGamma) ^ 7) * r ^ angGamma
        = |s| * |angFr d σ r s q| * ((r ^ angGamma) ^ 8) := by ring
      _ = |s| * |angFr d σ r s q| * r := by rw [hρ8]
      _ ≤ _ := hY
  rw [le_mul_inv_iff₀ (pow_pos hρ 7)]
  exact le_of_mul_le_mul_right hfin hρ

/-- `|8σr² (c e (-F/Θ) + q c e F/Θ²)| ≤ 6 (1+x) F ρ^{-7}` on the region `S ≤ 2ρ`. -/
lemma bnd_G9 {d σ r s q c e : ℝ} (hσ : 0 ≤ σ) (hd : d ≠ 0) (hr : 0 < r) (hq : 0 ≤ q)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hS2 : angS r s ≤ 2 * r ^ angGamma) :
    |8 * σ * r ^ 2 * (c * (e * (-(angF d σ r s q) / angTheta d σ r s))
        + q * (c * (e * (angF d σ r s q / angTheta d σ r s ^ 2))))|
      ≤ 6 * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
  have hρ := rho_pos hr
  have hρ8 := rho_pow8 hr
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hSpos := angS_pos hr s
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hW0 : 0 ≤ (1 + q / angTheta d σ r s) * angF d σ r s q :=
    mul_nonneg (by linarith [div_nonneg hq hΘ.le]) hF0
  have hEq : 8 * σ * r ^ 2 * (c * (e * (-(angF d σ r s q) / angTheta d σ r s))
        + q * (c * (e * (angF d σ r s q / angTheta d σ r s ^ 2))))
      = (8 * σ * r ^ 2 * (angF d σ r s q / angTheta d σ r s)) * (c * e)
          * (q / angTheta d σ r s - 1) := by
    field_simp
    ring
  have hA0 : 0 ≤ 8 * σ * r ^ 2 * (angF d σ r s q / angTheta d σ r s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ) (sq_nonneg r))
      (div_nonneg hF0 hΘ.le)
  have hB0 : 0 ≤ c * e := mul_nonneg hc0 he0
  have hce : c * e ≤ 1 := by nlinarith
  have habsC : |q / angTheta d σ r s - 1| ≤ 1 + q / angTheta d σ r s := by
    have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
    rw [abs_le]; constructor <;> linarith
  -- 8σr²/Θ ≤ 3S/r
  have hΘA : angA σ r s ≤ angTheta d σ r s := by
    rw [angTheta_eq_add]; nlinarith [sq_nonneg d]
  have hA3 : 3 * angS r s * angA σ r s = 8 * σ * r ^ 3 := by
    unfold angA
    field_simp
  have hk : 8 * σ * r ^ 2 / angTheta d σ r s ≤ 3 * angS r s / r := by
    rw [div_le_div_iff₀ hΘ hr]
    calc 8 * σ * r ^ 2 * r = 3 * angS r s * angA σ r s := by rw [hA3]; ring
      _ ≤ 3 * angS r s * angTheta d σ r s :=
          mul_le_mul_of_nonneg_left hΘA (by linarith)
  have hk2 : 3 * angS r s / r ≤ 6 * r ^ angGamma / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  rw [hEq]
  calc |8 * σ * r ^ 2 * (angF d σ r s q / angTheta d σ r s) * (c * e) * (q / angTheta d σ r s - 1)|
      = 8 * σ * r ^ 2 * (angF d σ r s q / angTheta d σ r s) * (c * e)
          * |q / angTheta d σ r s - 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0]
    _ ≤ 8 * σ * r ^ 2 * (angF d σ r s q / angTheta d σ r s) * 1
          * (1 + q / angTheta d σ r s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hce hA0) habsC (abs_nonneg _)
          (mul_nonneg hA0 zero_le_one)
    _ = (8 * σ * r ^ 2 / angTheta d σ r s) * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by
        ring
    _ ≤ (3 * angS r s / r) * ((1 + q / angTheta d σ r s) * angF d σ r s q) :=
        mul_le_mul_of_nonneg_right hk hW0
    _ ≤ (6 * r ^ angGamma / r) * ((1 + q / angTheta d σ r s) * angF d σ r s q) :=
        mul_le_mul_of_nonneg_right hk2 hW0
    _ = 6 * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
        rw [← aux_rho_r hρ hρ8]
        ring

end TermBounds4

section Helpers2

lemma abs_T1_le {s c' e F Kc : ℝ} (hc' : |c'| ≤ Kc) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hF : 0 ≤ F)
    (hKc : 0 ≤ Kc) : |-s * (c' * (e * F))| ≤ Kc * |s| * F := by
  rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg he0, abs_of_nonneg hF]
  have h1 : |c'| * (e * F) ≤ Kc * F := by
    calc |c'| * (e * F) ≤ |c'| * (1 * F) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 hF) (abs_nonneg _)
      _ = |c'| * F := by ring
      _ ≤ Kc * F := mul_le_mul_of_nonneg_right hc' hF
  calc |s| * (|c'| * (e * F)) ≤ |s| * (Kc * F) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = Kc * |s| * F := by ring

lemma abs_T2_le {ε a q r c e Fs : ℝ} (hε : |ε| ≤ 1) (ha : 0 ≤ a) (hq : 0 ≤ q) (hr : 0 < r)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    |-(q / r ^ 3 + ε * a / r ^ 2) * (c * (e * Fs))| ≤ q / r ^ 3 * |Fs| + a / r ^ 2 * |Fs| := by
  have hk : 0 ≤ a / r ^ 2 := div_nonneg ha (sq_nonneg r)
  have hQ : 0 ≤ q / r ^ 3 := div_nonneg hq (pow_nonneg hr.le 3)
  have hA : |q / r ^ 3 + ε * a / r ^ 2| ≤ q / r ^ 3 + a / r ^ 2 := by
    have e1 : ε * a / r ^ 2 = ε * (a / r ^ 2) := by ring
    have hb := abs_le.mp hε
    rw [abs_le, e1]
    constructor <;> nlinarith [mul_nonneg (by linarith [hb.1] : (0:ℝ) ≤ 1 + ε) hk,
      mul_nonneg (by linarith [hb.2] : (0:ℝ) ≤ 1 - ε) hk]
  rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg he0]
  calc |q / r ^ 3 + ε * a / r ^ 2| * (c * (e * |Fs|))
      ≤ (q / r ^ 3 + a / r ^ 2) * (1 * (1 * |Fs|)) := by
        apply mul_le_mul hA _ (by positivity) (by linarith [abs_nonneg (q / r ^ 3 + ε * a / r ^ 2)])
        apply mul_le_mul hc1 (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)) (mul_nonneg he0 (abs_nonneg _)) zero_le_one
    _ = q / r ^ 3 * |Fs| + a / r ^ 2 * |Fs| := by ring

lemma abs_U1_le {s c e Fr : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    |-s * (c * (e * Fr))| ≤ |s| * |Fr| := by
  rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg he0]
  calc |s| * (c * (e * |Fr|)) ≤ |s| * (1 * (1 * |Fr|)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul hc1 (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)) (mul_nonneg he0 (abs_nonneg _)) zero_le_one
    _ = |s| * |Fr| := by ring

lemma abs_T3_le {σ c e ess F es Fs Fss : ℝ} (hσ : 0 ≤ σ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hF : 0 ≤ F) :
    |2 * σ * (c * (ess * F + 2 * es * Fs + e * Fss))|
      ≤ 2 * σ * (|ess| * F + 2 * (|es| * |Fs|) + |Fss|) := by
  have t1 : |ess * F + 2 * es * Fs + e * Fss| ≤ |ess * F| + |2 * es * Fs| + |e * Fss| :=
    le_trans (abs_add_le _ _) (by linarith [abs_add_le (ess * F) (2 * es * Fs)])
  have t3 : |ess * F| = |ess| * F := by rw [abs_mul, abs_of_nonneg hF]
  have t4 : |2 * es * Fs| = 2 * (|es| * |Fs|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
  have t5 : |e * Fss| ≤ |Fss| := by
    rw [abs_mul, abs_of_nonneg he0]
    exact mul_le_of_le_one_left (abs_nonneg _) he1
  have h1 : |c * (ess * F + 2 * es * Fs + e * Fss)| ≤ |ess| * F + 2 * (|es| * |Fs|) + |Fss| := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |ess * F + 2 * es * Fs + e * Fss| ≤ 1 * |ess * F + 2 * es * Fs + e * Fss| :=
          mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      _ = |ess * F + 2 * es * Fs + e * Fss| := one_mul _
      _ ≤ _ := by linarith
  rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * σ)]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

end Helpers2

section Assembly

/-- Constant of the pointwise bound on `𝒟Φ`; depends only on the profile constants. -/
noncomputable def angKT (σ Kc K1 K2 Kd Kh K K0 : ℝ) : ℝ :=
  (Kc + 8 * σ * Kd / 3 + Kd * K0 + 2 * σ * K2 + 4 * σ * K1 * Kd + 2 * σ * (6 * Kd ^ 2 + Kh))
    + ((4 + K) * (4 * K0 + 4) + 6) + 4 * angGamma * K1

lemma angF_le_V {d σ r s q : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q) :
    angF d σ r s q ≤ (1 + q / angTheta d σ r s) * angF d σ r s q := by
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  nlinarith

lemma angV_le_W {d σ r s q : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q) :
    (1 + q / angTheta d σ r s) * angF d σ r s q
      ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q := by
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have h1 : (1 + q / angTheta d σ r s) ≤ (1 + q / angTheta d σ r s) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 hF0

lemma one_le_Pr {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : 1 ≤ ((r ^ angGamma) ^ 7)⁻¹ := by
  have hρ := rho_pos hr
  have h1 : (r ^ angGamma) ^ 7 ≤ 1 := pow_le_one₀ hρ.le (rho_le_one hr hr1)
  have := inv_anti₀ (pow_pos hρ 7) h1
  simpa using this

lemma inv_rho_le_Pr {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : ((r ^ angGamma) ^ 2)⁻¹ ≤ ((r ^ angGamma) ^ 7)⁻¹ :=
  inv_pow_le' (rho_pos hr) (rho_le_one hr hr1) (by norm_num)

set_option maxHeartbeats 1600000 in
/-- Upper bound for the profile operator `𝒟Φ` with constant depending only on the profile constants. -/
lemma angPP_upper {a d σ r0 ε r s q Kc K1 K2 Kd Kh K K0 : ℝ}
    (hσ : 0 < σ) (ha : 0 ≤ a) (hd : d ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hq : 0 ≤ q)
    (hε : |ε| ≤ 1)
    (hKc : ∀ t, |deriv (fun x => angChi r0 x) t| ≤ Kc)
    (hK1 : ∀ t, |deriv angEta t| ≤ K1) (hK2 : ∀ t, |deriv (deriv angEta) t| ≤ K2)
    (hKd : ∀ t, |deriv angH0 t| ≤ Kd)
    (hKh : ∀ t, |angH0 t * deriv (deriv angH0) t| ≤ Kh)
    (hKs : ∀ t, |t * deriv angH0 (t / r ^ angGamma)| ≤ K * angS r t)
    (hK : 0 ≤ K) (hK0 : 0 ≤ K0)
    (hat : a * (angA σ r s / angTheta d σ r s) ≤ K0 * r ^ (5 / 4 : ℝ)) :
    angPP a d σ r0 ε r s q
      ≤ angKT σ Kc K1 K2 Kd Kh K K0 * (1 + |s|) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q)
        * ((r ^ angGamma) ^ 7)⁻¹ := by
  have hσ0 : 0 ≤ σ := hσ.le
  have hρ := rho_pos hr
  have hρ8 := rho_pow8 hr
  have hΘ := angTheta_pos hr hσ0 hd (s := s)
  have hF0 : 0 ≤ angF d σ r s q := by
    unfold angF
    exact mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hV0 : 0 ≤ (1 + q / angTheta d σ r s) * angF d σ r s q := mul_nonneg (by linarith) hF0
  have hW0 : 0 ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q :=
    mul_nonneg (sq_nonneg _) hF0
  have hP1 := one_le_Pr hr hr1
  have hP0 : 0 ≤ ((r ^ angGamma) ^ 7)⁻¹ := by linarith
  have hFV := angF_le_V (s := s) hr hσ0 hd hq
  have hVW := angV_le_W (s := s) hr hσ0 hd hq
  have hFW : angF d σ r s q ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q := le_trans hFV hVW
  have hFWP : angF d σ r s q ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
      * ((r ^ angGamma) ^ 7)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hP1 hW0
    nlinarith
  have hVP : (1 + q / angTheta d σ r s) * angF d σ r s q
      ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hP1 hW0
    nlinarith
  have hWP : (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
      ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hP1 hW0
    nlinarith
  have hρ2 := inv_rho_le_Pr hr hr1
  -- the cut-off part
  have hc0 := (angChi_mem (r0 := r0) (r := r)).1
  have hc1 := (angChi_mem (r0 := r0) (r := r)).2
  have hcut := angCut_le (a := a) (d := d) (σ := σ) (r0 := r0) (ε := ε) (s := s) (q := q)
    (K1 := K1) ha hσ hd hr hq hε hK1 hc0 hc1
  have hKcn : 0 ≤ Kc := le_trans (abs_nonneg _) (hKc 0)
  have hK1n : 0 ≤ K1 := le_trans (abs_nonneg _) (hK1 0)
  have hK2n : 0 ≤ K2 := le_trans (abs_nonneg _) (hK2 0)
  have hKdn : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd 0)
  have hKhn : 0 ≤ Kh := le_trans (abs_nonneg _) (hKh 0)
  have he0 := (angEta_mem (s / angB a r)).1
  have he1 := (angEta_mem (s / angB a r)).2
  have hsplit : angPP a d σ r0 ε r s q = angCut a d σ r0 ε r s q
      + ((-s * (deriv (fun x => angChi r0 x) r * (angEta (s / angB a r) * angF d σ r s q)))
        + (-(q / r ^ 3 + ε * a / r ^ 2) * (angChi r0 r * (angEta (s / angB a r) * angFs d σ r s q)))
        + 2 * σ * (angChi r0 r * (angEtaSS a r s * angF d σ r s q
            + 2 * angEtaS a r s * angFs d σ r s q + angEta (s / angB a r) * angFss d σ r s q)))
      + ((-s * (angChi r0 r * (angEta (s / angB a r) * angFr d σ r s q)))
        + 8 * σ * r ^ 2 * (angChi r0 r * (angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s))
            + q * (angChi r0 r * (angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2)))))
    := by unfold angPP angCut; ring
  -- bounds of the individual terms
  have hT1 := abs_T1_le (s := s) (c' := deriv (fun x => angChi r0 x) r)
    (e := angEta (s / angB a r)) (F := angF d σ r s q) (Kc := Kc) (hKc r) he0 he1 hF0 hKcn
  have hT2 := abs_T2_le (ε := ε) (a := a) (q := q) (r := r) (c := angChi r0 r)
    (e := angEta (s / angB a r)) (Fs := angFs d σ r s q) hε ha hq hr hc0 hc1 he0 he1
  have hT2a := bnd_qFs (d := d) (σ := σ) (r := r) (s := s) (q := q) (Kd := Kd) hKd hKdn hr hσ0 hd hq
  have hT2b := bnd_aFs (d := d) (σ := σ) (r := r) (s := s) (q := q) (a := a) (Kd := Kd) (K0 := K0)
    hKd hKdn ha hK0 hr hσ0 hd hq hat
  have hT3 := abs_T3_le (σ := σ) (c := angChi r0 r) (e := angEta (s / angB a r))
    (ess := angEtaSS a r s) (F := angF d σ r s q) (es := angEtaS a r s) (Fs := angFs d σ r s q)
    (Fss := angFss d σ r s q) hσ0 hc0 hc1 he0 he1 hF0
  have hT3a := bnd_ess (a := a) (r := r) (s := s) (K2 := K2) hK2 ha hr
  have hT3b := bnd_esFs (d := d) (σ := σ) (r := r) (s := s) (q := q) (a := a) (K1 := K1) (Kd := Kd)
    hK1 hKd hK1n hKdn ha hr hσ0 hd hq
  have hT3c := bnd_Fss (d := d) (σ := σ) (r := r) (s := s) (q := q) (Kd := Kd) (Kh := Kh) hKd hKh
    hKhn hr hσ0 hd hq
  -- the remaining region-dependent part
  have hU : |(-s * (angChi r0 r * (angEta (s / angB a r) * angFr d σ r s q)))
      + 8 * σ * r ^ 2 * (angChi r0 r * (angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s))
          + q * (angChi r0 r * (angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2))))|
      ≤ ((4 + K) * (4 * K0 + 4) + 6) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
          * ((r ^ angGamma) ^ 7)⁻¹ := by
    have hB : 0 < angB a r := lt_of_lt_of_le (rho_pos hr) (angB_ge_rho a ha hr)
    have hconst : 0 ≤ (4 + K) * (4 * K0 + 4) + 6 := by
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 4 + K) (by linarith : (0:ℝ) ≤ 4 * K0 + 4)
      linarith
    have hnonneg : 0 ≤ ((4 + K) * (4 * K0 + 4) + 6) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
        * ((r ^ angGamma) ^ 7)⁻¹ := mul_nonneg (mul_nonneg hconst hV0) hP0
    rcases lt_or_ge s (-(2 * angB a r)) with h1 | h1
    · have hz : s / angB a r < -2 := by
        rw [div_lt_iff₀ hB]; linarith
      rw [angEta_eq_zero_of_lt hz]
      simpa using hnonneg
    · rcases lt_or_ge (2 * r ^ angGamma) s with h2 | h2
      · have hpos : 0 < s := by have := rho_pos hr; linarith
        have hz : -1 ≤ s / angB a r := by
          have : 0 < s / angB a r := div_pos hpos hB
          linarith
        rw [angEta_eq_one hz]
        have hFr := Fr_region1 hσ hd hr q s h2
        have hcanc := cancel_angF d σ r s q hσ hd hr h2
        have hzero : (-s * (angChi r0 r * (1 * angFr d σ r s q)))
            + 8 * σ * r ^ 2 * (angChi r0 r * (1 * (-(angF d σ r s q) / angTheta d σ r s))
              + q * (angChi r0 r * (1 * (angF d σ r s q / angTheta d σ r s ^ 2)))) = 0 := by
          rw [hFr]
          linear_combination (angChi r0 r) * hcanc
        rw [hzero]
        simpa using hnonneg
      · have hS2 : angS r s ≤ 2 * r ^ angGamma := angS_le_two_rho hr h2
        have hU1 := abs_U1_le (s := s) (c := angChi r0 r) (e := angEta (s / angB a r))
          (Fr := angFr d σ r s q) hc0 hc1 he0 he1
        have hU1b := bnd_sFr (d := d) (σ := σ) (r := r) (s := s) (q := q) (a := a) (K := K) (K0 := K0)
          ha hK hKs hK0 hr hσ0 hd hq hat h1 h2
        have hU2 := bnd_G9 (d := d) (σ := σ) (r := r) (s := s) (q := q) (c := angChi r0 r)
          (e := angEta (s / angB a r)) hσ0 hd hr hq hc0 hc1 he0 he1 hS2
        have htri := abs_add_le (-s * (angChi r0 r * (angEta (s / angB a r) * angFr d σ r s q)))
          (8 * σ * r ^ 2 * (angChi r0 r * (angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s))
            + q * (angChi r0 r * (angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2)))))
        have hU1b' : |s| * |angFr d σ r s q| ≤ (4 + K) * (4 * K0 + 4)
            * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := hU1b
        have hU2' : |8 * σ * r ^ 2 * (angChi r0 r * (angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s))
            + q * (angChi r0 r * (angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2))))|
            ≤ 6 * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := hU2
        linarith [htri, hU1, hU2', hU1b']
  -- products with the common factor W P
  have hWP0 : 0 ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹ :=
    mul_nonneg hW0 hP0
  have hA : |angEtaSS a r s| * angF d σ r s q ≤ K2 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
      * ((r ^ angGamma) ^ 7)⁻¹) := by
    calc |angEtaSS a r s| * angF d σ r s q
        ≤ (K2 * ((r ^ angGamma) ^ 2)⁻¹) * angF d σ r s q := mul_le_mul_of_nonneg_right hT3a hF0
      _ ≤ (K2 * ((r ^ angGamma) ^ 7)⁻¹) * angF d σ r s q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2 hK2n) hF0
      _ ≤ (K2 * ((r ^ angGamma) ^ 7)⁻¹) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) :=
          mul_le_mul_of_nonneg_left hFW (mul_nonneg hK2n hP0)
      _ = K2 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹) := by ring
  have hB' : |angEtaS a r s| * |angFs d σ r s q| ≤ K1 * Kd * ((1 + q / angTheta d σ r s) ^ 2
      * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹) := by
    have hK1Kd : 0 ≤ K1 * Kd := mul_nonneg hK1n hKdn
    calc |angEtaS a r s| * |angFs d σ r s q|
        ≤ K1 * Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 2)⁻¹ := hT3b
      _ ≤ K1 * Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_rho_le_Pr hr hr1)
            (mul_nonneg hK1Kd (mul_nonneg (by linarith) hF0))
      _ ≤ K1 * Kd * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ hP0
          exact mul_le_mul_of_nonneg_left hVW hK1Kd
      _ = K1 * Kd * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹) := by ring
  have hC : |angFss d σ r s q| ≤ (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
      * ((r ^ angGamma) ^ 7)⁻¹) := by
    have hk : 0 ≤ 6 * Kd ^ 2 + Kh := by nlinarith [sq_nonneg Kd]
    calc |angFss d σ r s q| ≤ (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q)
          * ((r ^ angGamma) ^ 2)⁻¹ := hT3c
      _ ≤ (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q)
          * ((r ^ angGamma) ^ 7)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_rho_le_Pr hr hr1) (mul_nonneg hk hW0)
      _ = (6 * Kd ^ 2 + Kh) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
          * ((r ^ angGamma) ^ 7)⁻¹) := by ring
  have hD : (q / r ^ 3) * |angFs d σ r s q| ≤ 8 * σ * Kd / 3 * ((1 + q / angTheta d σ r s) ^ 2
      * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹) := by
    have h8 : 0 ≤ 8 * σ * Kd / 3 := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hσ0) hKdn
      linarith
    calc (q / r ^ 3) * |angFs d σ r s q|
        ≤ 8 * σ * Kd / 3 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 2)⁻¹ :=
          hT2a
      _ ≤ 8 * σ * Kd / 3 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_rho_le_Pr hr hr1) (mul_nonneg h8 hW0)
      _ = 8 * σ * Kd / 3 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
          * ((r ^ angGamma) ^ 7)⁻¹) := by ring
  have hE : (a / r ^ 2) * |angFs d σ r s q| ≤ Kd * K0 * ((1 + q / angTheta d σ r s) ^ 2
      * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹) := by
    calc (a / r ^ 2) * |angFs d σ r s q|
        ≤ Kd * K0 * ((1 + q / angTheta d σ r s) * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := hT2b
      _ ≤ Kd * K0 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ hP0
          exact mul_le_mul_of_nonneg_left hVW (mul_nonneg hKdn hK0)
      _ = Kd * K0 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
          * ((r ^ angGamma) ^ 7)⁻¹) := by ring
  -- the three pieces of 𝒟Φ
  have hT1B : |-s * (deriv (fun x => angChi r0 x) r * (angEta (s / angB a r) * angF d σ r s q))|
      ≤ Kc * |s| * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹) :=
    le_trans hT1 (mul_le_mul_of_nonneg_left hFWP (mul_nonneg hKcn (abs_nonneg _)))
  have hcutB : angCut a d σ r0 ε r s q
      ≤ 4 * angGamma * K1 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
          * ((r ^ angGamma) ^ 7)⁻¹) := by
    refine le_trans hcut ?_
    have h4 : 0 ≤ 4 * angGamma * K1 * ((r ^ angGamma) ^ 7)⁻¹ := by
      have : 0 ≤ 4 * angGamma := by unfold angGamma; norm_num
      exact mul_nonneg (mul_nonneg this hK1n) hP0
    calc 4 * angGamma * K1 * ((r ^ angGamma) ^ 7)⁻¹ * angF d σ r s q
        ≤ 4 * angGamma * K1 * ((r ^ angGamma) ^ 7)⁻¹ * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) :=
          mul_le_mul_of_nonneg_left hFW h4
      _ = 4 * angGamma * K1 * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
          * ((r ^ angGamma) ^ 7)⁻¹) := by ring
  -- constants
  have hKT : Kc + (8 * σ * Kd / 3 + Kd * K0 + 2 * σ * K2 + 4 * σ * K1 * Kd
      + 2 * σ * (6 * Kd ^ 2 + Kh)) + ((4 + K) * (4 * K0 + 4) + 6) + 4 * angGamma * K1 = angKT σ Kc K1 K2 Kd Kh K K0 := by
    unfold angKT; ring
  have hCnn : 0 ≤ (8 * σ * Kd / 3 + Kd * K0 + 2 * σ * K2 + 4 * σ * K1 * Kd
      + 2 * σ * (6 * Kd ^ 2 + Kh)) + ((4 + K) * (4 * K0 + 4) + 6) + 4 * angGamma * K1 := by
    have h1 : 0 ≤ σ * Kd := mul_nonneg hσ0 hKdn
    have h2 : 0 ≤ Kd * K0 := mul_nonneg hKdn hK0
    have h3 : 0 ≤ σ * K2 := mul_nonneg hσ0 hK2n
    have h4 : 0 ≤ σ * K1 * Kd := mul_nonneg (mul_nonneg hσ0 hK1n) hKdn
    have h5 : 0 ≤ σ * (6 * Kd ^ 2 + Kh) := mul_nonneg hσ0 (by have := sq_nonneg Kd; linarith)
    have h6 : 0 ≤ (4 + K) * (4 * K0 + 4) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ angGamma * K1 := mul_nonneg (by unfold angGamma; norm_num) hK1n
    linarith
  have h2σ : (0:ℝ) ≤ 2 * σ := by linarith
  have hσA := mul_le_mul_of_nonneg_left hA h2σ
  have hσB := mul_le_mul_of_nonneg_left hB' h2σ
  have hσC := mul_le_mul_of_nonneg_left hC h2σ
  have hcn : 0 ≤ (4 + K) * (4 * K0 + 4) + 6 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 4 + K) (by linarith : (0:ℝ) ≤ 4 * K0 + 4)
    linarith
  have hUX : ((4 + K) * (4 * K0 + 4) + 6) * ((1 + q / angTheta d σ r s) * angF d σ r s q)
      * ((r ^ angGamma) ^ 7)⁻¹ ≤ ((4 + K) * (4 * K0 + 4) + 6) * ((1 + q / angTheta d σ r s) ^ 2
      * angF d σ r s q * ((r ^ angGamma) ^ 7)⁻¹) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVW hcn) hP0
    linarith [this]
  have key1 := mul_nonneg hCnn (mul_nonneg (abs_nonneg s) hWP0)
  have key2 := mul_nonneg hKcn hWP0
  rw [hsplit, ← hKT]
  linarith [le_abs_self (-s * (deriv (fun x => angChi r0 x) r * (angEta (s / angB a r) * angF d σ r s q))),
    le_abs_self (-(q / r ^ 3 + ε * a / r ^ 2) * (angChi r0 r * (angEta (s / angB a r) * angFs d σ r s q))),
    le_abs_self (2 * σ * (angChi r0 r * (angEtaSS a r s * angF d σ r s q
        + 2 * angEtaS a r s * angFs d σ r s q + angEta (s / angB a r) * angFss d σ r s q))),
    le_abs_self ((-s * (angChi r0 r * (angEta (s / angB a r) * angFr d σ r s q)))
        + 8 * σ * r ^ 2 * (angChi r0 r * (angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s))
            + q * (angChi r0 r * (angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s ^ 2))))),
    hT1B, hT2, hD, hE, hT3, hσA, hσB, hσC, hUX, hU, hcutB, key1, key2]

end Assembly



section FinalBounds

lemma dStar_ne_zero {N : ℕ} (hN : 3 ≤ N) : dStar N ≠ 0 := by
  intro h
  have hsq := dStar_sq hN
  rw [h, zero_pow two_ne_zero] at hsq
  have hLpos : 0 < logN N := Real.log_pos (by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) ^ 2 * logN N) :=
    one_div_pos.mpr (mul_pos (by positivity) hLpos)
  linarith

lemma W_aux (d Θ q : ℝ) (hΘ : 0 < Θ) (hq : 0 ≤ q) :
    (1 + q / Θ) ^ 2 * (d ^ 2 / Θ * Real.exp (-q / Θ))
      ≤ 13 * (d ^ 2 / Θ * Real.exp (-q / (2 * Θ))) := by
  have hx0 : 0 ≤ q / Θ := div_nonneg hq hΘ.le
  have hE1 : Real.exp (-q / Θ) = Real.exp (-(q / Θ)) := by congr 1; ring
  have hE2 : Real.exp (-q / (2 * Θ)) = Real.exp (-(q / Θ) / 2) := by congr 1; ring
  rw [hE1, hE2]
  have g0 : Real.exp (-(q / Θ)) ≤ Real.exp (-(q / Θ) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have g1 := gauss_decay (q / Θ) hx0 1
  have g2 := gauss_decay (q / Θ) hx0 2
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at g1
  norm_num [Nat.factorial] at g2
  have hkey : (1 + q / Θ) ^ 2 * Real.exp (-(q / Θ)) ≤ 13 * Real.exp (-(q / Θ) / 2) := by
    have e : (1 + q / Θ) ^ 2 * Real.exp (-(q / Θ))
        = Real.exp (-(q / Θ)) + 2 * ((q / Θ) * Real.exp (-(q / Θ)))
          + (q / Θ) ^ 2 * Real.exp (-(q / Θ)) := by ring
    rw [e]
    linarith
  have hd2 : 0 ≤ d ^ 2 / Θ := div_nonneg (sq_nonneg d) hΘ.le
  calc (1 + q / Θ) ^ 2 * (d ^ 2 / Θ * Real.exp (-(q / Θ)))
      = d ^ 2 / Θ * ((1 + q / Θ) ^ 2 * Real.exp (-(q / Θ))) := by ring
    _ ≤ d ^ 2 / Θ * (13 * Real.exp (-(q / Θ) / 2)) := mul_le_mul_of_nonneg_left hkey hd2
    _ = 13 * (d ^ 2 / Θ * Real.exp (-(q / Θ) / 2)) := by ring

lemma W_le_G {d σ r s q : ℝ} (hσ : 0 ≤ σ) (hd : d ≠ 0) (hr : 0 < r) (hq : 0 ≤ q) :
    (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q
      ≤ 13 * (d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s))) := by
  unfold angF
  exact W_aux d _ q (angTheta_pos hr hσ hd) hq

lemma rpow_seven_eighth {r : ℝ} (hr : 0 < r) : (r ^ angGamma) ^ 7 = r ^ (7 / 8 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  unfold angGamma
  norm_num

lemma angKT_nonneg {σ Kc K1 K2 Kd Kh K K0 : ℝ} (hσ : 0 ≤ σ) (hKc : 0 ≤ Kc) (hK1 : 0 ≤ K1)
    (hK2 : 0 ≤ K2) (hKd : 0 ≤ Kd) (hKh : 0 ≤ Kh) (hK : 0 ≤ K) (hK0 : 0 ≤ K0) :
    0 ≤ angKT σ Kc K1 K2 Kd Kh K K0 := by
  unfold angKT
  have hg : 0 ≤ angGamma := by unfold angGamma; norm_num
  have h1 : 0 ≤ σ * Kd := mul_nonneg hσ hKd
  have h2 : 0 ≤ Kd * K0 := mul_nonneg hKd hK0
  have h3 : 0 ≤ σ * K2 := mul_nonneg hσ hK2
  have h4 : 0 ≤ σ * K1 * Kd := mul_nonneg (mul_nonneg hσ hK1) hKd
  have h5 : 0 ≤ σ * (6 * Kd ^ 2 + Kh) := mul_nonneg hσ (by have := sq_nonneg Kd; linarith)
  have h6 : 0 ≤ (4 + K) * (4 * K0 + 4) := mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ 4 * angGamma * K1 := mul_nonneg (mul_nonneg (by norm_num) hg) hK1
  linarith

lemma angH0_le_add (t : ℝ) : angH0 t ≤ 2 + |t| := by
  rcases le_total t 2 with h | h
  · have := angH0_le_two h
    linarith [abs_nonneg t]
  · rw [angH0_eq_self h]
    linarith [le_abs_self t]

lemma angS_le_add {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : angS r s ≤ 2 * (1 + |s|) := by
  unfold angS
  have hρ := rho_pos hr
  have hρ1 := rho_le_one hr hr1
  have h := angH0_le_add (s / r ^ angGamma)
  have h2 : r ^ angGamma * angH0 (s / r ^ angGamma)
      ≤ r ^ angGamma * (2 + |s / r ^ angGamma|) := mul_le_mul_of_nonneg_left h hρ.le
  have h3 : r ^ angGamma * |s / r ^ angGamma| = |s| := by
    rw [abs_div, abs_of_pos hρ, mul_div_cancel₀ _ hρ.ne']
  have h4 : r ^ angGamma * (2 + |s / r ^ angGamma|)
      = 2 * r ^ angGamma + r ^ angGamma * |s / r ^ angGamma| := by ring
  linarith [abs_nonneg s]

lemma angPP_le_G {a d σ r0 ε r s q Kc K1 K2 Kd Kh K K0 : ℝ}
    (hσ : 0 < σ) (ha : 0 ≤ a) (hd : d ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hq : 0 ≤ q)
    (hε : |ε| ≤ 1)
    (hKc : ∀ t, |deriv (fun x => angChi r0 x) t| ≤ Kc)
    (hK1 : ∀ t, |deriv angEta t| ≤ K1) (hK2 : ∀ t, |deriv (deriv angEta) t| ≤ K2)
    (hKd : ∀ t, |deriv angH0 t| ≤ Kd)
    (hKh : ∀ t, |angH0 t * deriv (deriv angH0) t| ≤ Kh)
    (hKs : ∀ t, |t * deriv angH0 (t / r ^ angGamma)| ≤ K * angS r t)
    (hK : 0 ≤ K) (hK0 : 0 ≤ K0)
    (hat : a * (angA σ r s / angTheta d σ r s) ≤ K0 * r ^ (5 / 4 : ℝ)) :
    max (angPP a d σ r0 ε r s q) 0
      ≤ 13 * angKT σ Kc K1 K2 Kd Kh K K0 * (1 + |s|)
          * (d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s)))
          * (r ^ (7 / 8 : ℝ))⁻¹ := by
  have h1 := angPP_upper hσ ha hd hr hr1 hq hε hKc hK1 hK2 hKd hKh hKs hK hK0 hat
  have hW := W_le_G (d := d) (σ := σ) (r := r) (s := s) (q := q) hσ.le hd hr hq
  have hKcn : 0 ≤ Kc := le_trans (abs_nonneg _) (hKc 0)
  have hK1n : 0 ≤ K1 := le_trans (abs_nonneg _) (hK1 0)
  have hK2n : 0 ≤ K2 := le_trans (abs_nonneg _) (hK2 0)
  have hKdn : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd 0)
  have hKhn : 0 ≤ Kh := le_trans (abs_nonneg _) (hKh 0)
  have hKT := angKT_nonneg hσ.le hKcn hK1n hK2n hKdn hKhn hK hK0
  have hΘ := angTheta_pos hr hσ.le hd (s := s)
  have hG0 : 0 ≤ d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s)) :=
    mul_nonneg (div_nonneg (sq_nonneg d) hΘ.le) (Real.exp_pos _).le
  have hρ := rho_pos hr
  have hP0 : 0 ≤ ((r ^ angGamma) ^ 7)⁻¹ := inv_nonneg.mpr (pow_nonneg hρ.le 7)
  rw [← rpow_seven_eighth hr]
  have hs1 : 0 ≤ 1 + |s| := by linarith [abs_nonneg s]
  have hKTpos : 0 ≤ angKT σ Kc K1 K2 Kd Kh K K0 * (1 + |s|) :=
    mul_nonneg hKT hs1
  apply max_le
  · calc angPP a d σ r0 ε r s q
        ≤ angKT σ Kc K1 K2 Kd Kh K K0 * (1 + |s|)
            * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := h1
      _ ≤ angKT σ Kc K1 K2 Kd Kh K K0 * (1 + |s|)
            * (13 * (d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s))))
            * ((r ^ angGamma) ^ 7)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hKTpos) hP0
      _ = 13 * angKT σ Kc K1 K2 Kd Kh K K0 * (1 + |s|)
            * (d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s)))
            * ((r ^ angGamma) ^ 7)⁻¹ := by ring
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKT) hs1) hG0)
      (inv_nonneg.mpr (by positivity))

end FinalBounds

section GradBounds

lemma abs_mix_le {c e eS F Fs : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hF : 0 ≤ F) : |c * (eS * F + e * Fs)| ≤ |eS| * F + |Fs| := by
  rw [abs_mul, abs_of_nonneg hc0]
  have h1 : |eS * F + e * Fs| ≤ |eS| * F + |Fs| := by
    calc |eS * F + e * Fs| ≤ |eS * F| + |e * Fs| := abs_add_le _ _
      _ = |eS| * F + e * |Fs| := by rw [abs_mul, abs_mul, abs_of_nonneg hF, abs_of_nonneg he0]
      _ ≤ |eS| * F + 1 * |Fs| := by
          exact add_le_add_right (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)) _
      _ = |eS| * F + |Fs| := by ring
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hc1) h1

lemma abs_eS_le {a r s K1 : ℝ} (ha : 0 < a) (hr : 0 < r) (hK1 : ∀ t, |deriv angEta t| ≤ K1) :
    |angEtaS a r s| ≤ K1 * (r ^ angGamma)⁻¹ := by
  have hρ := rho_pos hr
  have hB := angB_ge_rho a ha.le hr
  have hBpos : 0 < angB a r := lt_of_lt_of_le hρ hB
  have h := abs_etaS_mul_B (a := a) (r := r) (s := s) hBpos
  have h2 : |angEtaS a r s| * r ^ angGamma ≤ K1 := by
    calc |angEtaS a r s| * r ^ angGamma ≤ |angEtaS a r s| * angB a r :=
          mul_le_mul_of_nonneg_left hB (abs_nonneg _)
      _ = |deriv angEta (s / angB a r)| := h
      _ ≤ K1 := hK1 _
  calc |angEtaS a r s| = (|angEtaS a r s| * r ^ angGamma) * (r ^ angGamma)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one]
    _ ≤ K1 * (r ^ angGamma)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hρ.le)

lemma abs_Fs_le {d σ r s q Kd : ℝ} (hσ : 0 ≤ σ) (hd : d ≠ 0) (hr : 0 < r) (hq : 0 ≤ q)
    (hKd0 : 0 ≤ Kd) (hKd : ∀ t, |deriv angH0 t| ≤ Kd) :
    |angFs d σ r s q| ≤ Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) * (r ^ angGamma)⁻¹ := by
  have hFs := Fs_bound Kd hKd hr hσ hd q s hq
  have hρ := rho_pos hr
  have hS : r ^ angGamma ≤ angS r s := angS_ge_rho hr
  have hSpos := angS_pos hr s
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hAΘ := tau_le_one (s := s) hr hσ hd
  have hF0 := angF_nonneg (s := s) hr hσ hd (q := q)
  have hx0 : 0 ≤ 1 + q / angTheta d σ r s := by linarith [div_nonneg hq hΘ.le]
  have hkey : |angFs d σ r s q| * angS r s ≤ Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) := by
    have e1 : |angFs d σ r s q| * angS r s
        = |angGt d (angTheta d σ r s) q * (-(angA σ r s) * deriv angH0 (s / r ^ angGamma) / angS r s)|
          * angS r s := by unfold angFs; rfl
    rw [e1]
    refine le_trans hFs ?_
    have hKx : 0 ≤ Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) :=
      mul_nonneg hKd0 (mul_nonneg hx0 hF0)
    calc Kd * (angA σ r s / angTheta d σ r s) * (1 + q / angTheta d σ r s)
          * angg d (angTheta d σ r s) q
        = (Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)) * (angA σ r s / angTheta d σ r s) := by
          rw [angF_eq_angg]; ring
      _ ≤ (Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)) * 1 :=
          mul_le_mul_of_nonneg_left hAΘ hKx
      _ = Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) := mul_one _
  calc |angFs d σ r s q| = (|angFs d σ r s q| * r ^ angGamma) * (r ^ angGamma)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one]
    _ ≤ (Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)) * (r ^ angGamma)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hρ.le)
        exact le_trans (mul_le_mul_of_nonneg_left hS (abs_nonneg _)) hkey

lemma abs_Psi_s_le {a d σ r0 r s q K1 Kd : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hd : d ≠ 0) (hr : 0 < r)
    (hr1 : r ≤ 1) (hq : 0 ≤ q) (hK1 : ∀ t, |deriv angEta t| ≤ K1)
    (hKd : ∀ t, |deriv angH0 t| ≤ Kd) :
    |deriv (fun y => angPsi a d σ r0 r y q) s|
      ≤ (K1 + Kd) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
  have hK1n : 0 ≤ K1 := le_trans (abs_nonneg _) (hK1 0)
  have hKdn : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd 0)
  have hρ := rho_pos hr
  have hρ1 := rho_le_one hr hr1
  have hF0 := angF_nonneg (s := s) hr hσ.le hd (q := q)
  have hc := angChi_mem (r0 := r0) (r := r)
  have he := angEta_mem (s / angB a r)
  rw [deriv_Psi_s_eq (a := a) (r0 := r0) hr hσ.le hd s q]
  have hmix := abs_mix_le hc.1 hc.2 he.1 he.2 hF0
    (eS := angEtaS a r s) (Fs := angFs d σ r s q)
  have hES := abs_eS_le (a := a) (r := r) (s := s) (K1 := K1) ha hr hK1
  have hFS := abs_Fs_le (s := s) hσ.le hd hr hq hKdn hKd
  have hFW := le_trans (angF_le_V (s := s) hr hσ.le hd hq) (angV_le_W (s := s) hr hσ.le hd hq)
  have hVW := angV_le_W (s := s) hr hσ.le hd hq
  have hinv : (r ^ angGamma)⁻¹ ≤ ((r ^ angGamma) ^ 7)⁻¹ := by
    have := inv_pow_le' hρ hρ1 (j := 1) (k := 7) (by norm_num)
    simpa using this
  have hPnn : 0 ≤ ((r ^ angGamma) ^ 7)⁻¹ := inv_nonneg.mpr (pow_nonneg hρ.le 7)
  have hWnn : 0 ≤ (1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q :=
    mul_nonneg (sq_nonneg _) hF0
  calc |angChi r0 r * (angEtaS a r s * angF d σ r s q + angEta (s / angB a r) * angFs d σ r s q)|
      ≤ |angEtaS a r s| * angF d σ r s q + |angFs d σ r s q| := hmix
    _ ≤ K1 * (r ^ angGamma)⁻¹ * angF d σ r s q
          + Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q) * (r ^ angGamma)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hES hF0) hFS
    _ ≤ K1 * ((r ^ angGamma) ^ 7)⁻¹ * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q)
          + Kd * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
        apply add_le_add
        · apply mul_le_mul (mul_le_mul_of_nonneg_left hinv hK1n) hFW hF0
          exact mul_nonneg hK1n hPnn
        · have hz : Kd * ((1 + q / angTheta d σ r s) * angF d σ r s q)
              ≤ Kd * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) :=
            mul_le_mul_of_nonneg_left hVW hKdn
          apply mul_le_mul hz hinv (inv_nonneg.mpr hρ.le) (mul_nonneg hKdn hWnn)
    _ = (K1 + Kd) * ((1 + q / angTheta d σ r s) ^ 2 * angF d σ r s q) * ((r ^ angGamma) ^ 7)⁻¹ := by
        ring

lemma abs_Psi_q_le {a d σ r0 r s q : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    |deriv (fun w => angPsi a d σ r0 r s w) q| ≤ angF d σ r s q / angTheta d σ r s := by
  rw [deriv_Psi_q_eq (a := a) (r0 := r0) hr hσ hd s q]
  have hF0 := angF_nonneg (s := s) hr hσ hd (q := q)
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hc := angChi_mem (r0 := r0) (r := r)
  have he := angEta_mem (s / angB a r)
  have hce : angChi r0 r * angEta (s / angB a r) ≤ 1 := by
    nlinarith [hc.1, hc.2, he.1, he.2]
  have hce0 : 0 ≤ angChi r0 r * angEta (s / angB a r) := mul_nonneg hc.1 he.1
  have hFΘ : 0 ≤ angF d σ r s q / angTheta d σ r s := div_nonneg hF0 hΘ.le
  have e : angChi r0 r * angEta (s / angB a r) * (-(angF d σ r s q) / angTheta d σ r s)
      = -(angChi r0 r * angEta (s / angB a r) * (angF d σ r s q / angTheta d σ r s)) := by ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg hce0 hFΘ)]
  exact mul_le_of_le_one_left hFΘ hce

lemma q0_nonneg {σ : ℝ} (z u : Pos) : 0 ≤ ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2 := by
  have h := abs_real_inner_le_norm z u
  have h' := abs_le.mp h
  have h2 : (inner ℝ z u) ^ 2 ≤ (‖z‖ * ‖u‖) ^ 2 := sq_le_sq' h'.1 h'.2
  have e : (‖z‖ * ‖u‖) ^ 2 = ‖z‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
  linarith

lemma sq_grad_bound {d σ r s q : ℝ} (hσ : 0 < σ) (hd : d ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1)
    (hq : 0 ≤ q) :
    r ^ 2 * q / angTheta d σ r s ^ 2
      ≤ ((1 + 1 / σ) * (1 + |s|) * (1 + q / angTheta d σ r s) * ((r ^ angGamma) ^ 7)⁻¹) ^ 2 := by
  have hΘ := angTheta_pos hr hσ.le hd (s := s)
  have hSpos := angS_pos hr s
  have hA : 0 < angA σ r s := by unfold angA; positivity
  have hAΘ : angA σ r s ≤ angTheta d σ r s := by
    rw [angTheta_eq_add]; have := sq_nonneg d; linarith
  have hS2 := angS_le_add (s := s) hr hr1
  have hI : 0 ≤ 1 / σ := (one_div_pos.mpr hσ).le
  have hρ := rho_pos hr
  have h1 : r ^ 2 / angTheta d σ r s ≤ 3 / (4 * σ) * (1 + |s|) * (1 / r) := by
    calc r ^ 2 / angTheta d σ r s ≤ r ^ 2 / angA σ r s :=
          div_le_div_of_nonneg_left (sq_nonneg r) hA hAΘ
      _ = 3 * angS r s / (8 * σ * r) := by unfold angA; field_simp
      _ ≤ 3 * (2 * (1 + |s|)) / (8 * σ * r) :=
          div_le_div_of_nonneg_right (by linarith)
            (mul_nonneg (mul_nonneg (by norm_num) hσ.le) hr.le)
      _ = 3 / (4 * σ) * (1 + |s|) * (1 / r) := by field_simp; ring
  have e1 : 1 / r = ((r ^ angGamma) ^ 8)⁻¹ := by rw [rho_pow8 hr]; simp [one_div]
  have ht : 1 / r ≤ ((r ^ angGamma) ^ 7)⁻¹ ^ 2 := by
    rw [e1]
    calc ((r ^ angGamma) ^ 8)⁻¹ ≤ ((r ^ angGamma) ^ 14)⁻¹ :=
          inv_pow_le' hρ (rho_le_one hr hr1) (by norm_num)
      _ = ((r ^ angGamma) ^ 7)⁻¹ ^ 2 := by ring
  have c1 : 3 / (4 * σ) ≤ (1 + 1 / σ) ^ 2 := by
    have e3 : 3 / (4 * σ) = 3 / 4 * (1 / σ) := by field_simp
    rw [e3]
    nlinarith [sq_nonneg (1 / σ)]
  have c2 : 1 + |s| ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s]
  have hx0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
  have hxx : q / angTheta d σ r s ≤ (1 + q / angTheta d σ r s) ^ 2 := by nlinarith
  have hpos1 : 0 ≤ 3 / (4 * σ) * (1 + |s|) * (1 / r) :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by linarith [abs_nonneg s]))
      (one_div_nonneg.mpr hr.le)
  calc r ^ 2 * q / angTheta d σ r s ^ 2
      = (r ^ 2 / angTheta d σ r s) * (q / angTheta d σ r s) := by ring
    _ ≤ (3 / (4 * σ) * (1 + |s|) * (1 / r)) * (1 + q / angTheta d σ r s) ^ 2 :=
        mul_le_mul h1 hxx hx0 hpos1
    _ ≤ ((1 + 1 / σ) * (1 + |s|) * (1 + q / angTheta d σ r s) * ((r ^ angGamma) ^ 7)⁻¹) ^ 2 := by
        have hA1 : 3 / (4 * σ) * (1 + |s|) ≤ (1 + 1 / σ) ^ 2 * (1 + |s|) ^ 2 :=
          mul_le_mul c1 c2 (by linarith [abs_nonneg s]) (sq_nonneg _)
        have hA2 : 3 / (4 * σ) * (1 + |s|) * (1 / r)
            ≤ (1 + 1 / σ) ^ 2 * (1 + |s|) ^ 2 * ((r ^ angGamma) ^ 7)⁻¹ ^ 2 :=
          mul_le_mul hA1 ht (one_div_nonneg.mpr hr.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        calc 3 / (4 * σ) * (1 + |s|) * (1 / r) * (1 + q / angTheta d σ r s) ^ 2
            ≤ (1 + 1 / σ) ^ 2 * (1 + |s|) ^ 2 * ((r ^ angGamma) ^ 7)⁻¹ ^ 2
                * (1 + q / angTheta d σ r s) ^ 2 :=
              mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
          _ = ((1 + 1 / σ) * (1 + |s|) * (1 + q / angTheta d σ r s) * ((r ^ angGamma) ^ 7)⁻¹) ^ 2 := by
              ring

end GradBounds

section Final

lemma grad_core {Gs Gq r q F Θ M N : ℝ} (hq : 0 ≤ q) (hΘ : 0 < Θ) (hF : 0 ≤ F) (hM0 : 0 ≤ M)
    (hQ : |Gq| ≤ F / Θ) (hM : r ^ 2 * q / Θ ^ 2 ≤ M ^ 2) (hN0 : 0 ≤ N)
    (hN : N ^ 2 = Gs ^ 2 + 4 * r ^ 2 * q * Gq ^ 2) : N ≤ |Gs| + 2 * M * F := by
  have hGq2 : Gq ^ 2 ≤ (F / Θ) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg Gq) hQ 2
    rwa [sq_abs] at this
  have hr2q : 0 ≤ 4 * r ^ 2 * q := mul_nonneg (by positivity) hq
  have hMF : 0 ≤ M * F := mul_nonneg hM0 hF
  have hterm : 4 * r ^ 2 * q * Gq ^ 2 ≤ (2 * M * F) ^ 2 := by
    calc 4 * r ^ 2 * q * Gq ^ 2 ≤ 4 * r ^ 2 * q * (F / Θ) ^ 2 :=
          mul_le_mul_of_nonneg_left hGq2 hr2q
      _ = 4 * (r ^ 2 * q / Θ ^ 2) * F ^ 2 := by ring
      _ ≤ 4 * M ^ 2 * F ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (sq_nonneg F)
      _ = (2 * M * F) ^ 2 := by ring
  have hT0 : 0 ≤ |Gs| + 2 * M * F := by
    have := abs_nonneg Gs
    linarith
  have hcross : 0 ≤ |Gs| * (2 * M * F) := mul_nonneg (abs_nonneg _) (by linarith)
  have hsq : N ^ 2 ≤ (|Gs| + 2 * M * F) ^ 2 := by
    have e : (|Gs| + 2 * M * F) ^ 2 = |Gs| ^ 2 + 2 * (|Gs| * (2 * M * F)) + (2 * M * F) ^ 2 := by
      ring
    rw [hN, e, sq_abs]
    linarith [hterm, hcross]
  exact (pow_le_pow_iff_left₀ hN0 hT0 two_ne_zero).mp hsq

/-- The bound `G` of item (i), in the coordinates `(r, s, q)`. -/
noncomputable def angGbd (d σ r s q : ℝ) : ℝ :=
  d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s))

lemma grad_angPhi_le {a d σ r0 K1 Kd : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hd : d ≠ 0) (hr0 : r0 ≠ 0)
    (hK1 : ∀ t, |deriv angEta t| ≤ K1) (hKd : ∀ t, |deriv angH0 t| ≤ Kd)
    {z : Pos} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) (u : Pos) :
    ‖gradient (fun y => angPhi a d σ r0 z y) u‖
      ≤ (K1 + Kd + 2 * (1 + 1 / σ)) * (1 + |-inner ℝ z u / ‖z‖|)
          * ((1 + (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
              / angTheta d σ ‖z‖ (-inner ℝ z u / ‖z‖)) ^ 2
              * angF d σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
          * ((‖z‖ ^ angGamma) ^ 7)⁻¹ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hK1n : 0 ≤ K1 := le_trans (abs_nonneg _) (hK1 0)
  have hKdn : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd 0)
  have hG : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 (angG a d σ r0) p :=
    fun p hp => angG_contDiffAt ha hσ hd hr0 p hp
  have hp : 0 < (angCoord z u).1 := hr
  have hGs : fderiv ℝ (angG a d σ r0) (angCoord z u) (0, 1, 0)
      = deriv (fun y => angPsi a d σ r0 ‖z‖ y (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
          (-inner ℝ z u / ‖z‖) := by
    rw [slice_fderiv_e2 hG hp]; rfl
  have hGq : fderiv ℝ (angG a d σ r0) (angCoord z u) (0, 0, 1)
      = deriv (fun w => angPsi a d σ r0 ‖z‖ (-inner ℝ z u / ‖z‖) w)
          (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) := by
    rw [slice_fderiv_e3 hG hp]; rfl
  have hnorm : ‖gradient (fun y => angPhi a d σ r0 z y) u‖ ^ 2
      = (deriv (fun y => angPsi a d σ r0 ‖z‖ y (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
          (-inner ℝ z u / ‖z‖)) ^ 2
        + 4 * ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
          * (deriv (fun w => angPsi a d σ r0 ‖z‖ (-inner ℝ z u / ‖z‖) w)
              (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) ^ 2 := by
    have h := normSq_grad_u_G hG hz u
    rw [hGs, hGq] at h
    exact h
  have hq0 := q0_nonneg (σ := σ) z u
  have hΘ := angTheta_pos hr hσ.le hd (s := -inner ℝ z u / ‖z‖)
  have hF0 := angF_nonneg (s := -inner ℝ z u / ‖z‖) hr hσ.le hd
    (q := ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
  have hS := abs_Psi_s_le (a := a) (d := d) (σ := σ) (r0 := r0) (r := ‖z‖)
    (s := -inner ℝ z u / ‖z‖) (q := ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) (K1 := K1) (Kd := Kd)
    ha hσ hd hr hz1 hq0 hK1 hKd
  have hQ := abs_Psi_q_le (a := a) (d := d) (σ := σ) (r0 := r0) (r := ‖z‖)
    (s := -inner ℝ z u / ‖z‖) (q := ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) hr hσ.le hd
  have hM := sq_grad_bound (d := d) (σ := σ) (r := ‖z‖) (s := -inner ℝ z u / ‖z‖)
    (q := ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) hσ hd hr hz1 hq0
  have hM0 : 0 ≤ (1 + 1 / σ) * (1 + |-inner ℝ z u / ‖z‖|)
      * (1 + (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) / angTheta d σ ‖z‖ (-inner ℝ z u / ‖z‖))
      * ((‖z‖ ^ angGamma) ^ 7)⁻¹ := by
    have hI : 0 ≤ 1 / σ := (one_div_pos.mpr hσ).le
    have hx0 : 0 ≤ (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) / angTheta d σ ‖z‖ (-inner ℝ z u / ‖z‖) :=
      div_nonneg hq0 hΘ.le
    have hP : 0 ≤ ((‖z‖ ^ angGamma) ^ 7)⁻¹ := inv_nonneg.mpr (pow_nonneg (rho_pos hr).le 7)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith [abs_nonneg (-inner ℝ z u / ‖z‖)]))
      (by linarith)) hP
  have hcore := grad_core (Gs := deriv (fun y => angPsi a d σ r0 ‖z‖ y
      (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) (-inner ℝ z u / ‖z‖))
    (Gq := deriv (fun w => angPsi a d σ r0 ‖z‖ (-inner ℝ z u / ‖z‖) w)
      (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
    (hq := hq0) (hΘ := hΘ) (hF := hF0) (hM0 := hM0) (hQ := hQ) (hM := hM) (hN0 := norm_nonneg _)
    (hN := by rw [hnorm])
  refine le_trans hcore ?_
  set s0 := -inner ℝ z u / ‖z‖ with hs0
  set q0 := ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2 with hq0d
  set Θ0 := angTheta d σ ‖z‖ s0 with hΘ0d
  set F0 := angF d σ ‖z‖ s0 q0 with hF0d
  set P := ((‖z‖ ^ angGamma) ^ 7)⁻¹ with hPd
  set W := (1 + q0 / Θ0) ^ 2 * F0 with hWd
  have hWF : (1 + q0 / Θ0) * F0 ≤ W := angV_le_W (s := s0) hr hσ.le hd hq0
  have hP0 : 0 ≤ P := inv_nonneg.mpr (pow_nonneg (rho_pos hr).le 7)
  have hI : 0 ≤ 1 / σ := (one_div_pos.mpr hσ).le
  have hs1 : 0 ≤ 1 + |s0| := by linarith [abs_nonneg s0]
  have hW0 : 0 ≤ W := mul_nonneg (sq_nonneg _) hF0
  have hB : 2 * ((1 + 1 / σ) * (1 + |s0|) * (1 + q0 / Θ0) * P) * F0
      ≤ 2 * (1 + 1 / σ) * (1 + |s0|) * (W * P) := by
    have hc : 0 ≤ 2 * (1 + 1 / σ) * (1 + |s0|) * P :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hs1) hP0
    calc 2 * ((1 + 1 / σ) * (1 + |s0|) * (1 + q0 / Θ0) * P) * F0
        = (2 * (1 + 1 / σ) * (1 + |s0|) * P) * ((1 + q0 / Θ0) * F0) := by ring
      _ ≤ (2 * (1 + 1 / σ) * (1 + |s0|) * P) * W := mul_le_mul_of_nonneg_left hWF hc
      _ = 2 * (1 + 1 / σ) * (1 + |s0|) * (W * P) := by ring
  have hA : (K1 + Kd) * W * P ≤ (K1 + Kd) * (1 + |s0|) * W * P := by
    have h0 : 0 ≤ (K1 + Kd) * W * P := mul_nonneg (mul_nonneg (by linarith) hW0) hP0
    calc (K1 + Kd) * W * P = (K1 + Kd) * W * P * 1 := (mul_one _).symm
      _ ≤ (K1 + Kd) * W * P * (1 + |s0|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s0]) h0
      _ = (K1 + Kd) * (1 + |s0|) * W * P := by ring
  linarith [hS, hB, hA]

end Final

section PointwiseFinal

/-- Pointwise bounds (i), (ii), (iii) of the angular profile, with constants depending only on
`c`, `σ`, `r0`, uniformly in `N ≥ 3`. The weight `G` is `angGbd`, and `r^{-7/8}` is `(r ^ (7/8))⁻¹`. -/
theorem angBounds_pointwise {c σ r0 : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hr0 : 0 < r0)
    (hr0' : r0 < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ z u : Pos, z ≠ 0 → ‖z‖ ≤ r0 →
      angPhi (2 * c / (N : ℝ)) (dStar N) σ r0 z u
          ≤ angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)
              (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) ∧
      (∀ ε : ℝ, |ε| ≤ 1 →
        max (pairOp ε (2 * c / (N : ℝ)) σ (angPhi (2 * c / (N : ℝ)) (dStar N) σ r0)  z u) 0
          ≤ C * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹)
              * angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)
                  (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) ∧
      ‖gradient (fun y => angPhi (2 * c / (N : ℝ)) (dStar N) σ r0 z y) u‖
          ≤ C * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹)
              * angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)
                  (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) := by
  obtain ⟨⟨K1, hK1⟩, ⟨K2, hK2⟩⟩ := angEta_deriv_bdd
  obtain ⟨Kd, hKd⟩ := angH0_deriv_bdd
  obtain ⟨Kh, hKh0, hKh⟩ := exists_abs_h0_h0''_le
  obtain ⟨K, hK1le, hKs⟩ := exists_abs_s_h0'_le
  obtain ⟨Kc, hKc⟩ := angChi_deriv_bdd r0 hr0
  have hK1n : 0 ≤ K1 := le_trans (abs_nonneg _) (hK1 0)
  have hK2n : 0 ≤ K2 := le_trans (abs_nonneg _) (hK2 0)
  have hKdn : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd 0)
  have hKn : 0 ≤ K := by linarith
  have hKcn : 0 ≤ Kc := le_trans (abs_nonneg _) (hKc 0)
  obtain ⟨K0, hK0d⟩ : ∃ K0 : ℝ, K0 = (10 / 3 * (2 * c) ^ (23 / 10 : ℝ) * (8 / 3 * σ)) ^ (10 / 23 : ℝ) :=
    ⟨_, rfl⟩
  have hK0n : 0 ≤ K0 := by
    rw [hK0d]
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (by linarith) _)) (by linarith)) _
  obtain ⟨KT, hKTd⟩ : ∃ KT : ℝ, KT = angKT σ Kc K1 K2 Kd Kh K K0 := ⟨_, rfl⟩
  have hKT0 : 0 ≤ KT := by
    rw [hKTd]; exact angKT_nonneg hσ.le hKcn hK1n hK2n hKdn hKh0 hKn hK0n
  obtain ⟨Kp, hKpd⟩ : ∃ Kp : ℝ, Kp = K1 + Kd + 2 * (1 + 1 / σ) := ⟨_, rfl⟩
  have hKp0 : 0 ≤ Kp := by
    have : 0 ≤ 1 / σ := (one_div_pos.mpr hσ).le
    rw [hKpd]; linarith
  refine ⟨13 * (KT + Kp) + 1, by linarith, ?_⟩
  intro N hN z u hz hzr
  unfold angGbd
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < 2 * c / (N : ℝ) := div_pos (by linarith) hNpos
  have hd : dStar N ≠ 0 := dStar_ne_zero hN
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr1 : ‖z‖ ≤ 1 := by linarith
  have hr0ne : r0 ≠ 0 := hr0.ne'
  have hq0 := q0_nonneg (σ := σ) z u
  have hΘ := angTheta_pos hr hσ.le hd (s := -inner ℝ z u / ‖z‖)
  have hG0 : 0 ≤ (dStar N) ^ 2 / angTheta (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)
      * Real.exp (-(‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
          / (2 * angTheta (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖))) :=
    mul_nonneg (div_nonneg (sq_nonneg _) hΘ.le) (Real.exp_pos _).le
  have hP0 : 0 ≤ ((‖z‖ ^ angGamma) ^ 7)⁻¹ := inv_nonneg.mpr (pow_nonneg (rho_pos hr).le 7)
  have hs1 : 0 ≤ 1 + |-inner ℝ z u / ‖z‖| := by linarith [abs_nonneg (-inner ℝ z u / ‖z‖)]
  have hCpos : 0 ≤ 13 * (KT + Kp) + 1 - 13 * KT := by linarith
  have hCp : 0 ≤ 13 * (KT + Kp) + 1 - 13 * Kp := by linarith
  rw [← rpow_seven_eighth hr]
  refine ⟨?_, ?_, ?_⟩
  · exact angPsi_le_G hσ.le hd hr hq0
  · intro ε hε
    rw [pairOp_angPP ha hσ hd hr0ne ε hz]
    have hat := a_tau_le (s := -inner ℝ z u / ‖z‖) hc hσ.le hN hr
    rw [← hK0d] at hat
    have h := angPP_le_G (a := 2 * c / (N : ℝ)) (d := dStar N) (σ := σ) (r0 := r0) (ε := ε)
      (r := ‖z‖) (s := -inner ℝ z u / ‖z‖) (q := ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
      (Kc := Kc) (K1 := K1) (K2 := K2) (Kd := Kd) (Kh := Kh) (K := K) (K0 := K0)
      hσ ha.le hd hr hr1 hq0 hε (fun t => hKc t) (fun t => hK1 t) (fun t => hK2 t) (fun t => hKd t)
      (fun t => hKh t) (fun t => hKs ‖z‖ t hr) hKn hK0n hat
    rw [← hKTd, ← rpow_seven_eighth hr] at h
    refine le_trans h ?_
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hCpos hs1) hG0) hP0]
  · have hg := grad_angPhi_le (a := 2 * c / (N : ℝ)) (d := dStar N) (σ := σ) (r0 := r0)
      (K1 := K1) (Kd := Kd) ha hσ hd hr0ne hK1 hKd hz hr1 u
    rw [← hKpd] at hg
    have hW := W_le_G (d := dStar N) (σ := σ) (r := ‖z‖) (s := -inner ℝ z u / ‖z‖)
      (q := ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) hσ.le hd hr hq0
    have hKs1 : 0 ≤ Kp * (1 + |-inner ℝ z u / ‖z‖|) := mul_nonneg hKp0 hs1
    have hmid : Kp * (1 + |-inner ℝ z u / ‖z‖|)
          * ((1 + (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
              / angTheta (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)) ^ 2
              * angF (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
          * ((‖z‖ ^ angGamma) ^ 7)⁻¹
        ≤ Kp * (1 + |-inner ℝ z u / ‖z‖|)
          * (13 * ((dStar N) ^ 2 / angTheta (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)
              * Real.exp (-(‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)
                / (2 * angTheta (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)))))
          * ((‖z‖ ^ angGamma) ^ 7)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ hP0
      exact mul_le_mul_of_nonneg_left hW hKs1
    refine le_trans hg (le_trans hmid ?_)
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hCp hs1) hG0) hP0]

end PointwiseFinal

end VPFPChaos
