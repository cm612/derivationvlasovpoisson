module

public import ChaosF.Section3.Proofs.CpTransA

/-! # Part F, Section 3: transport of the test function, sum over boxes (FILE CpTransB, prefix `cp_`)

`t4`: at a time `u` which is not a jump time of the slabs, the transport derivative of `cp_g` along
`(u+τ, x+τ v, v)` is bounded below by `(1/520) Q' − E`, where `Q' = s² Σ be/(ε+|x − X|)`.
Boxes with `|v − v_e| ≤ L² w` (`v_e = w · velocity of the centre of e`) are good: their velocity
`v − V` is between `U/8` and `∞`, and the lower bound of `cp_term_transport_good` applies. The other
boxes have `be ≤ exp(−L²/4)` in total (`mx_be_tail`) and are absorbed in `E`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The quantity `Q'` of the test function at phase point `(x, v)` and time `u`. -/
noncomputable def cp_Qp (ε s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v : Pos) : ℝ :=
  s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
    cp_be (a m) w (σ m) u e x v / (ε + ‖x - X m e u‖)

/-- The transport derivative of `cp_g` at `(u,x,v)` along the characteristic. -/
noncomputable def cp_Dg (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos) (u : ℝ) (x v : Pos) : ℝ :=
  s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
    cp_be (a m) w (σ m) u e x v * (inner ℝ (mx_G ε (x - X m e u))
        (fderiv ℝ (mx_J U) (v - V m e u) (-Vd m e))
      + inner ℝ (fderiv ℝ (mx_G ε) (x - X m e u) (v - Xd m e)) (mx_J U (v - V m e u)))

/-- The bracket in absolute value: `|⟪G(y), DJ(z)(−V')⟫ + ⟪DG(y)(z−e₁), J(z)⟫| ≤ 6Lg/(ε+|y|) + 3 Vb Lg/U²`
when `|e₁| ≤ U`. -/
lemma cp_bracket_abs {ε U Vb : ℝ} (hε : 0 < ε) (hU : 0 < U) (y z e1 Vd : Pos)
    (hVd : ‖Vd‖ ≤ Vb) (he1 : ‖e1‖ ≤ U) :
    |inner ℝ (mx_G ε y) (fderiv ℝ (mx_J U) z (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) y (z - e1)) (mx_J U z)|
      ≤ 6 * (1 + Real.log (1 + ‖y‖ / ε)) / (ε + ‖y‖)
        + 3 * Vb * (1 + Real.log (1 + ‖y‖ / ε)) / U ^ 2 := by
  set Lg := 1 + Real.log (1 + ‖y‖ / ε) with hLg
  set D := ε + ‖y‖ with hD
  have hD0 : 0 < D := by positivity
  have hLg0 : 0 ≤ Lg := by
    have h1 : 0 ≤ ‖y‖ / ε := by positivity
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖y‖ / ε by linarith)
    linarith
  set c := mx_c U z with hc
  have hc0 : 0 ≤ c := by rw [hc]; unfold mx_c; positivity
  have hcU : c ≤ 1 / U ^ 2 := by
    rw [hc]; unfold mx_c
    rw [div_eq_mul_inv, one_mul]
    apply inv_anti₀ (by positivity)
    nlinarith [norm_nonneg z]
  have hcz1 : c * ‖z‖ ^ 2 ≤ 1 := by
    rw [hc]; unfold mx_c
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg U]
  have hcz2 : c * ‖z‖ ≤ 1 / (2 * U) := by
    rw [hc]; unfold mx_c
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (U - ‖z‖)]
  have hGy : ‖mx_G ε y‖ ≤ Lg := by
    have hρ := mx_rho_pos hε y
    refine (mx_G_norm hε y).trans ?_
    exact mx_log_le hε (norm_nonneg y) hρ.le (mx_rho_le hε y)
  have hDG : ‖fderiv ℝ (mx_G ε) y‖ ≤ 4 * Lg / D := mx_DG_upper_aux hε y
  have hVb0 : 0 ≤ Vb := (norm_nonneg Vd).trans hVd
  have hA : |inner ℝ (mx_G ε y) (fderiv ℝ (mx_J U) z (-Vd))| ≤ 3 * Vb * Lg / U ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hDJ : ‖fderiv ℝ (mx_J U) z (-Vd)‖ ≤ 3 * c * Vb := by
      refine (cp_DJ_bound hU.ne' z (-Vd)).trans ?_
      rw [norm_neg]
      have := mul_le_mul_of_nonneg_left hVd (by positivity : (0:ℝ) ≤ 3 * c)
      linarith
    have h' : ‖mx_G ε y‖ * ‖fderiv ℝ (mx_J U) z (-Vd)‖ ≤ Lg * (3 * c * Vb) :=
      mul_le_mul hGy hDJ (norm_nonneg _) hLg0
    have h5 : Lg * (3 * c * Vb) ≤ 3 * Vb * Lg / U ^ 2 := by
      have e1 : Lg * (3 * c * Vb) = 3 * Vb * Lg * c := by ring
      rw [e1]
      have h5 : 3 * Vb * Lg * c ≤ 3 * Vb * Lg * (1 / U ^ 2) :=
        mul_le_mul_of_nonneg_left hcU (by positivity)
      have h6 : 3 * Vb * Lg * (1 / U ^ 2) = 3 * Vb * Lg / U ^ 2 := by ring
      linarith
    linarith
  have hB : |inner ℝ (fderiv ℝ (mx_G ε) y (z - e1)) (mx_J U z)| ≤ 6 * Lg / D := by
    have hJ : mx_J U z = c • z := rfl
    rw [hJ, real_inner_smul_right, abs_mul, abs_of_nonneg hc0]
    have h1 := abs_real_inner_le_norm (fderiv ℝ (mx_G ε) y (z - e1)) z
    have h2 : ‖fderiv ℝ (mx_G ε) y (z - e1)‖ ≤ 4 * Lg / D * (‖z‖ + ‖e1‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hDG (norm_sub_le _ _) (norm_nonneg _) (div_nonneg (by linarith) hD0.le))
    have hA1 : c * ‖z‖ * ‖e1‖ ≤ 1 / (2 * U) * U := by
      have := mul_le_mul hcz2 he1 (norm_nonneg _) (by positivity)
      linarith [this]
    have hA2 : 1 / (2 * U) * U = 1 / 2 := by field_simp
    have h3 : (‖z‖ + ‖e1‖) * c * ‖z‖ ≤ 3 / 2 := by nlinarith [hcz1, hA1, hA2]
    calc c * |inner ℝ (fderiv ℝ (mx_G ε) y (z - e1)) z|
        ≤ c * ((4 * Lg / D * (‖z‖ + ‖e1‖)) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) hc0
      _ = 4 * Lg / D * ((‖z‖ + ‖e1‖) * c * ‖z‖) := by ring
      _ ≤ 4 * Lg / D * (3 / 2) :=
          mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith) hD0.le)
      _ = 6 * Lg / D := by ring
  calc _ ≤ |inner ℝ (mx_G ε y) (fderiv ℝ (mx_J U) z (-Vd))|
        + |inner ℝ (fderiv ℝ (mx_G ε) y (z - e1)) (mx_J U z)| := abs_add_le _ _
    _ ≤ 6 * Lg / D + 3 * Vb * Lg / U ^ 2 := by linarith
    _ = _ := by rfl

/-- Away from the endpoints, the membership `u + τ ∈ [σ, σ')` is locally constant in `τ`. -/
lemma cp_active_ev {σ σ' u : ℝ} (h1 : u ≠ σ) (h2 : u ≠ σ') :
    ∀ᶠ τ in 𝓝 (0 : ℝ), (u + τ ∈ Ico σ σ' ↔ u ∈ Ico σ σ') := by
  have ht : Tendsto (fun τ : ℝ => u + τ) (𝓝 0) (𝓝 u) := by
    have h := (show Continuous (fun τ : ℝ => u + τ) by fun_prop).tendsto (0 : ℝ)
    simpa using h
  by_cases hin : u ∈ Ico σ σ'
  · have hio : σ < u ∧ u < σ' := ⟨lt_of_le_of_ne hin.1 (Ne.symm h1), hin.2⟩
    filter_upwards [ht.eventually (Ioo_mem_nhds hio.1 hio.2)] with τ hτ
    exact ⟨fun _ => hin, fun _ => Ioo_subset_Ico_self hτ⟩
  · by_cases hlt : u < σ
    · filter_upwards [ht.eventually (Iio_mem_nhds hlt)] with τ hτ
      exact ⟨fun h => absurd h.1 (not_le.2 (Set.mem_Iio.1 hτ)), fun h => absurd h hin⟩
    · have hge : σ ≤ u := not_lt.1 hlt
      have hgt : σ' < u := lt_of_le_of_ne (not_lt.1 fun h => hin ⟨hge, h⟩) (Ne.symm h2)
      filter_upwards [ht.eventually (Ioi_mem_nhds hgt)] with τ hτ
      exact ⟨fun h => absurd h.2 (not_lt.2 (le_of_lt (Set.mem_Ioi.1 hτ))), fun h => absurd h hin⟩

/-- Along the characteristic, `cp_g` is differentiable at `τ = 0` when `u` is not a jump time. -/
lemma cp_g_char_hasDerivAt {ε U s w : ℝ} (hε : 0 < ε) (hU : 0 < U) (M : Finset ℕ)
    (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos)
    (Xd Vd : ℕ → cp_Lat → Pos) (u : ℝ) (x v : Pos)
    (hu : ∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m)
    (hX : ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u)
    (hV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) :
    HasDerivAt (fun τ : ℝ => cp_g ε U s w M σ σ' a 𝒞 X V (u + τ) (x + τ • v) v)
      (cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u x v) 0 := by
  have hev : (fun τ : ℝ => s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, cp_term ε U (a m) w (σ m) e (X m e) (V m e)
        (u + τ) (x + τ • v) v) =ᶠ[𝓝 0]
      (fun τ : ℝ => cp_g ε U s w M σ σ' a 𝒞 X V (u + τ) (x + τ • v) v) := by
    have hall : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ m ∈ M, (u + τ ∈ Ico (σ m) (σ' m) ↔ u ∈ Ico (σ m) (σ' m)) :=
      (Filter.eventually_all_finset M).2 fun m _ => cp_active_ev (hu m ‹_›).1 (hu m ‹_›).2
    filter_upwards [hall] with τ hτ
    unfold cp_g cp_term
    rw [Finset.filter_congr (s := M) (fun m hm => hτ m hm)]
  have hd : HasDerivAt (fun τ : ℝ => s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, cp_term ε U (a m) w (σ m) e
        (X m e) (V m e) (u + τ) (x + τ • v) v) (cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u x v) 0 := by
    unfold cp_Dg
    have hsum : HasDerivAt (fun τ : ℝ => ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
        ∑ e ∈ 𝒞 m, cp_term ε U (a m) w (σ m) e (X m e) (V m e) (u + τ) (x + τ • v) v)
        (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
          cp_be (a m) w (σ m) u e x v * (inner ℝ (mx_G ε (x - X m e u))
            (fderiv ℝ (mx_J U) (v - V m e u) (-Vd m e))
          + inner ℝ (fderiv ℝ (mx_G ε) (x - X m e u) (v - Xd m e)) (mx_J U (v - V m e u)))) 0 :=
      HasDerivAt.fun_sum fun m hm => HasDerivAt.fun_sum fun e he =>
        cp_term_char_hasDerivAt hε hU.ne' e (hX m (Finset.mem_filter.1 hm).1 e he)
          (hV m (Finset.mem_filter.1 hm).1 e he) x v
    exact hsum.const_mul (s ^ 2)
  exact hd.congr_of_eventuallyEq hev.symm

/-- Per-box bound: the transport term of box `e` is at least `be/(520 D)` minus an error that is
only present for the boxes with `|v − v_e| > L² w`, where `v_e = w · (centre e).2`. -/
lemma cp_box_bound {ε U a w σ Vb Λ R2 L : ℝ} (hε : 0 < ε) (hU : 0 < U) (hw : 0 < w)
    (hL : L ^ 2 * w ≤ U / 16) (hΛ1 : 1 ≤ Λ) (hΛ : 1 + Real.log (1 + R2 / ε) ≤ Λ)
    (hVb0 : 0 ≤ Vb) (e : cp_Lat) {Xf Vf : ℝ → Pos} {u : ℝ} {Xd Vd : Pos}
    (hX : HasDerivAt Xf Xd u) (hV : HasDerivAt Vf Vd u) (x v : Pos)
    (hy : ‖x - Xf u‖ ≤ R2) (hVd : ‖Vd‖ ≤ Vb)
    (hdev : 16 * Λ * ‖Xd - Vf u‖ ≤ U / 8) (hvel : U / 4 ≤ ‖w • (mx_pt e).2 - Vf u‖)
    (hT : 1560 * Vb * Λ * (ε + R2) ≤ U ^ 2) :
    cp_be a w σ u e x v / (520 * (ε + ‖x - Xf u‖))
        - (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be a w σ u e x v else 0)
      ≤ cp_be a w σ u e x v * (inner ℝ (mx_G ε (x - Xf u)) (fderiv ℝ (mx_J U) (v - Vf u) (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) (x - Xf u) (v - Xd)) (mx_J U (v - Vf u))) := by
  have hbe : 0 ≤ cp_be a w σ u e x v := by unfold cp_be; exact (mx_be_pos _).le
  have hΛ0 : 0 ≤ Λ := by linarith
  have hLg : 1 + Real.log (1 + ‖x - Xf u‖ / ε) ≤ Λ := by
    have h1 : Real.log (1 + ‖x - Xf u‖ / ε) ≤ Real.log (1 + R2 / ε) :=
      Real.log_le_log (by positivity) (by have := div_le_div_of_nonneg_right hy hε.le; linarith)
    linarith
  have hn0 : 0 ≤ ‖Xd - Vf u‖ := norm_nonneg _
  have hdev' : ‖Xd - Vf u‖ ≤ U := by
    nlinarith [mul_nonneg (sub_nonneg.2 hΛ1) hn0]
  have hsmall_lg : 16 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * ‖Xd - Vf u‖ ≤ U / 8 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLg (by norm_num : (0:ℝ) ≤ 16))
      hn0
    linarith
  have hz : (v - Vf u) - (Xd - Vf u) = v - Xd := sub_sub_sub_cancel_right _ _ _
  have hD : ε ≤ ε + ‖x - Xf u‖ := by linarith [norm_nonneg (x - Xf u)]
  by_cases hbad : L ^ 2 * w < ‖v - w • (mx_pt e).2‖
  · rw [if_pos hbad]
    have hB := cp_bracket_abs hε hU (x - Xf u) (v - Vf u) (Xd - Vf u) Vd hVd hdev'
    rw [hz] at hB
    have h6 : 6 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) / (ε + ‖x - Xf u‖) ≤ 6 * Λ / ε := by
      rw [div_le_div_iff₀ (by positivity) hε]
      nlinarith [norm_nonneg (x - Xf u)]
    have h3 : 3 * Vb * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) / U ^ 2 ≤ 3 * Vb * Λ / U ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    set K0 := 6 * Λ / ε + 3 * Vb * Λ / U ^ 2 with hK0
    have hBle : |inner ℝ (mx_G ε (x - Xf u)) (fderiv ℝ (mx_J U) (v - Vf u) (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) (x - Xf u) (v - Xd)) (mx_J U (v - Vf u))| ≤ K0 := by
      linarith
    have hneg := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hBle) hbe
    have hdiv : cp_be a w σ u e x v / (520 * (ε + ‖x - Xf u‖)) ≤ cp_be a w σ u e x v / (520 * ε) :=
      div_le_div_of_nonneg_left hbe (by positivity) (by linarith)
    have hsplit : (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be a w σ u e x v
        = cp_be a w σ u e x v / (520 * ε) + cp_be a w σ u e x v * K0 := by
      rw [hK0]; ring
    have hneg' : cp_be a w σ u e x v * -K0 = -(cp_be a w σ u e x v * K0) := by ring
    rw [hsplit]
    linarith
  · rw [if_neg hbad, sub_zero]
    push_neg at hbad
    have hz8 : U / 8 ≤ ‖v - Vf u‖ := by
      have h1 := norm_add_le (w • (mx_pt e).2 - v) (v - Vf u)
      have h2 : (w • (mx_pt e).2 - v) + (v - Vf u) = w • (mx_pt e).2 - Vf u := by abel
      rw [h2, norm_sub_rev (w • (mx_pt e).2) v] at h1
      linarith
    have hsmall : 16 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * ‖Xd - Vf u‖ ≤ ‖v - Vf u‖ := by
      linarith
    have hT' : 1560 * Vb * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * (ε + ‖x - Xf u‖) ≤ U ^ 2 := by
      have h1 : Vb * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * (ε + ‖x - Xf u‖) ≤ Vb * Λ * (ε + R2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLg hVb0) (by linarith) (by positivity)
          (mul_nonneg hVb0 hΛ0)
      nlinarith
    exact cp_term_transport_good (a := a) (w := w) (σ := σ) hε hU e hX hV x v hVd hsmall hz8 hT'

/-- **t4**: transport of the test function. At a time `u` that is not a jump time, the derivative of
`cp_g` along the characteristic `(u+τ, x+τv, v)` is `cp_Dg` and satisfies
`(1/520) Q' − s² B₂ C e^{−L²/4} ≤ cp_Dg`, where `B₂ = 1/(520ε) + 6Λ/ε + 3 Vb Λ/U²`, `Λ ≥ 1 + log(1+R₂/ε)`
bounds the logarithms of the boxes (`|x − X| ≤ R₂`), `C` is the constant of `mx_be_tail`. -/
theorem cp_t4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s Vb Λ R2 L : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos)
    (u : ℝ) (x v : Pos), cp_Slabs ε U w M σ σ' a → 0 ≤ Vb → 1 ≤ Λ →
      1 + Real.log (1 + R2 / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 → 1560 * Vb * Λ * (ε + R2) ≤ U ^ 2 →
      (∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖x - X m e u‖ ≤ R2) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Vd m e‖ ≤ Vb) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, 16 * Λ * ‖Xd m e - V m e u‖ ≤ U / 8) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖) →
      HasDerivAt (fun τ : ℝ => cp_g ε U s w M σ σ' a 𝒞 X V (u + τ) (x + τ • v) v)
          (cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u x v) 0 ∧
        (1 / 520) * cp_Qp ε s w M σ σ' a 𝒞 X u x v
          - s ^ 2 * ((1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * C * Real.exp (-L ^ 2 / 4))
          ≤ cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u x v := by
  obtain ⟨Cp, hCp⟩ := mx_be_tail
  refine ⟨max Cp 0, le_max_right _ _, fun ε U w s Vb Λ R2 L M σ σ' a 𝒞 X V Xd Vd u x v hS hVb0 hΛ1
    hΛ hL hT hu hX hV hy hVd hdev hvel => ?_⟩
  have hε : 0 < ε := hS.pos.1
  have hw : 0 < w := hS.pos.2.1
  have hU : 0 < U := hS.pos.2.2.2
  refine ⟨cp_g_char_hasDerivAt hε hU M σ σ' a 𝒞 X V Xd Vd u x v hu hX hV, ?_⟩
  have hΛ0 : 0 ≤ Λ := by linarith
  have hB2 : 0 ≤ 1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2 := by
    have h1 : 0 ≤ 1 / (520 * ε) := by positivity
    have h2 : 0 ≤ 6 * Λ / ε := div_nonneg (by linarith) hε.le
    have h3 : 0 ≤ 3 * Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hVb0) hΛ0) (by positivity)
    linarith
  have hKc : 0 ≤ (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Cp 0 * Real.exp (-L ^ 2 / 4) :=
    mul_nonneg (mul_nonneg hB2 (le_max_right _ _)) (Real.exp_pos _).le
  -- the pointwise bound of each box
  have hpt : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∀ e ∈ 𝒞 m,
      cp_be (a m) w (σ m) u e x v / (520 * (ε + ‖x - X m e u‖))
        - (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
        ≤ cp_be (a m) w (σ m) u e x v * (inner ℝ (mx_G ε (x - X m e u))
            (fderiv ℝ (mx_J U) (v - V m e u) (-Vd m e))
          + inner ℝ (fderiv ℝ (mx_G ε) (x - X m e u) (v - Xd m e)) (mx_J U (v - V m e u))) := by
    intro m hm e he
    have hmM : m ∈ M := (Finset.mem_filter.1 hm).1
    exact cp_box_bound (a := a m) (w := w) (σ := σ m) hε hU hw hL hΛ1 hΛ hVb0 e
      (hX m hmM e he) (hV m hmM e he) x v (hy m hmM e he) (hVd m hmM e he)
      (hdev m hmM e he) (hvel m hmM e he) hT
  -- the tail of the bad boxes
  have htail : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
      ∑ e ∈ 𝒞 m, (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
        ≤ (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Cp 0 * Real.exp (-L ^ 2 / 4) := by
    intro m hm
    set p : Pos × Pos := ((a m * w)⁻¹ • (x - (u - σ m) • v), w⁻¹ • v) with hp
    have key : ∀ e : cp_Lat, L ^ 2 * w < ‖v - w • (mx_pt e).2‖ → L ^ 2 ≤ ‖p - mx_pt e‖ := by
      intro e he
      have h1 : ‖(p - mx_pt e).2‖ = w⁻¹ * ‖v - w • (mx_pt e).2‖ := by
        have e1 : (p - mx_pt e).2 = w⁻¹ • v - (mx_pt e).2 := rfl
        rw [e1, show w⁻¹ • v - (mx_pt e).2 = w⁻¹ • (v - w • (mx_pt e).2) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hw.ne', one_smul], norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hw.le)]
      have h2 : ‖(p - mx_pt e).2‖ ≤ ‖p - mx_pt e‖ := norm_snd_le _
      have h3 : w⁻¹ * (L ^ 2 * w) < w⁻¹ * ‖v - w • (mx_pt e).2‖ :=
        mul_lt_mul_of_pos_left he (inv_pos.2 hw)
      have h4 : w⁻¹ * (L ^ 2 * w) = L ^ 2 := by field_simp
      linarith
    have hcomp : ∀ e ∈ 𝒞 m, (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
          ≤ (if L ^ 2 ≤ ‖p - mx_pt e‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0) := by
      intro e _
      split_ifs with h1 h2
      · exact le_refl _
      · exact absurd (key e h1) h2
      · exact mul_nonneg hB2 (by unfold cp_be; exact (mx_be_pos _).le)
      · exact le_refl _
    refine (Finset.sum_le_sum hcomp).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hT0 := hCp p (𝒞 m) (L ^ 2) (sq_nonneg L)
    have hT1 : ∑ e ∈ (𝒞 m).filter (fun e => L ^ 2 ≤ ‖p - mx_pt e‖), cp_be (a m) w (σ m) u e x v
        ≤ max Cp 0 * Real.exp (-L ^ 2 / 4) :=
      hT0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_left hT1 hB2 |>.trans (le_of_eq (by ring))
  have hsum_low : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, (cp_be (a m) w (σ m) u e x v / (520 * (ε + ‖x - X m e u‖))
        - (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0))
      ≤ ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v * (inner ℝ (mx_G ε (x - X m e u))
            (fderiv ℝ (mx_J U) (v - V m e u) (-Vd m e))
          + inner ℝ (fderiv ℝ (mx_G ε) (x - X m e u) (v - Xd m e)) (mx_J U (v - V m e u))) :=
    Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun e he => hpt m hm e he
  have hgt : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
      ≤ (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Cp 0 * Real.exp (-L ^ 2 / 4) := by
    calc _ ≤ ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Cp 0 * Real.exp (-L ^ 2 / 4) :=
          Finset.sum_le_sum htail
      _ = ((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) * ((1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Cp 0 * Real.exp (-L ^ 2 / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Cp 0 * Real.exp (-L ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast cp_card_le_one hS u) hKc
      _ = _ := one_mul _
  have hQ : (1 / 520) * cp_Qp ε s w M σ σ' a 𝒞 X u x v
      = s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, (cp_be (a m) w (σ m) u e x v / (520 * (ε + ‖x - X m e u‖))) := by
    have e1 : (1 / 520 : ℝ) * cp_Qp ε s w M σ σ' a 𝒞 X u x v
        = s ^ 2 * ((1 / 520) * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v / (ε + ‖x - X m e u‖)) := by
      unfold cp_Qp; ring
    rw [e1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hQ]
  unfold cp_Dg
  have h1 := mul_le_mul_of_nonneg_left hsum_low (sq_nonneg s)
  have h2 := mul_le_mul_of_nonneg_left hgt (sq_nonneg s)
  simp only [Finset.sum_sub_distrib] at h1 ⊢
  rw [mul_sub] at h1
  linarith

end ChaosF.Proofs
