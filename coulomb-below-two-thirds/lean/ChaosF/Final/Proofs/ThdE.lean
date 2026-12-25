module

public import ChaosF.Final.Proofs.ThdD

/-! # Part F, thermal data: the clause `free` of `PotData` (D4), the bound of `D_free D_v S`

Here `S = thdS f` (the thermal velocity field `score f - gamma v`) and `Lam = log f` (`thdLam`).
For fixed `(t,x,v)` the map `tau |-> fderiv (w |-> S(t+tau, (x+tau v, w))) v` is the velocity derivative of `S` at the
point `(t,(x,v))` moved along the free direction `(1,(v,0))`.  Its pairing with `e', e` is, by `thd_H_formula`, minus the
third derivative of `Lam` along `(1,(v,0))`; this direction is `thdX` minus the field term `thdWv E`, and the Vlasov
identities `thd_X_part` and `thd_Dyx_formula` bound the rest by `C (|e| |e'|)`, the field term by `C^2 (|e| |e'|)`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- a neighbourhood of `0` of the time shifts staying in the window. -/
theorem thd_time_mem {T pad t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), t + τ ∈ paddedWindow T pad := by
  have hopen : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hcont : Continuous (fun τ : ℝ => t + τ) := by fun_prop
  have := hcont.continuousAt (x := 0) |>.preimage_mem_nhds (by simpa using hopen.mem_nhds ht)
  exact this

/-- the velocity derivative of the slice of `S` is the joint derivative in the velocity direction. -/
theorem thd_slice_fderiv {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (y v e : Pos) :
    fderiv ℝ (fun w : Pos => thdS (γ := γ) f s (y, w)) v e
      = fderiv ℝ (thdS (γ := γ) f s) (y, v) (0, e) := by
  have hc : ContDiff ℝ 3 (thdS (γ := γ) f s) := (thd_vel_thermal hf).slice s hs
  have hd : HasFDerivAt (thdS (γ := γ) f s) (fderiv ℝ (thdS (γ := γ) f s) (y, v)) (y, v) :=
    ((hc.differentiable (by norm_num)) (y, v)).hasFDerivAt
  have hinc : HasFDerivAt (fun w : Pos => (y, w)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    hasFDerivAt_prodMk_right y v
  have hcomp : HasFDerivAt (fun w : Pos => thdS (γ := γ) f s (y, w))
      ((fderiv ℝ (thdS (γ := γ) f s) (y, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    hd.comp v hinc
  rw [hcomp.fderiv]
  rfl

/-- the velocity-slice derivative of the first derivative of `Lam` along a line, as a derivative. -/
theorem thd_D2_line {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (Y a b : ℝ × Phase) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ (thdLam f)) (q + s • Y) a b)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q Y a b) 0 := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΛd : ContDiffAt ℝ ∞ (thdLam f) q := (thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (thdLam f))) q :=
    (hΛd.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ (fderiv ℝ (thdLam f))) (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q) q :=
    (h2.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => q + s • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add q
  have h0 : HasFDerivAt (fderiv ℝ (fderiv ℝ (thdLam f))) (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q)
      (q + (0 : ℝ) • Y) := by
    rw [zero_smul, add_zero]; exact hD2
  have hL : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ (thdLam f)) (q + s • Y))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q Y) 0 := by
    convert (h0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt using 1 <;> simp [Function.comp_def]
  have h1 := hL.clm_apply (hasDerivAt_const (0 : ℝ) a)
  have h2' := h1.clm_apply (hasDerivAt_const (0 : ℝ) b)
  convert h2' using 1
  simp

/-- the velocity-velocity-velocity derivative of `Lam` along the field direction `(0,(0,u))`:
`D^3 lam(q; w_u, w_a, w_b) = - <D^2 S(z)((0,u),(0,a)), b>`. -/
theorem thd_D3_wE {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x v u a b : Pos) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) (t, (x, v)) (thdWv u) (thdWv a) (thdWv b)
      = -inner ℝ (fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v) (0, u) (0, a)) b := by
  have hq : (t, (x, v)) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
  have hline := thd_D2_line hf hq (thdWv u) (thdWv a) (thdWv b)
  have hpt : ∀ s : ℝ, (t, (x, v)) + s • thdWv u = (t, (x, v + s • u)) := fun s => by
    simp [thdWv]
  have hfun : (fun s : ℝ => fderiv ℝ (fderiv ℝ (thdLam f)) ((t, (x, v)) + s • thdWv u) (thdWv a) (thdWv b))
      = fun s : ℝ => -inner ℝ (fderiv ℝ (thdS (γ := γ) f t) (x, v + s • u) (0, a)) b - γ * inner ℝ a b := by
    funext s
    rw [hpt s]
    have hm : (t, (x, v + s • u)) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
    exact thd_H_formula hf hm b a
  rw [hfun] at hline
  have hc : ContDiff ℝ 3 (thdS (γ := γ) f t) := (thd_vel_thermal hf).slice t ht
  have hDS : HasFDerivAt (fderiv ℝ (thdS (γ := γ) f t)) (fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v)) (x, v) :=
    (((hc.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) (x, v)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (x, v + s • u)) (0, u) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) x).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v))
  have h0 : HasFDerivAt (fderiv ℝ (thdS (γ := γ) f t)) (fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v))
      ((x, v + (0 : ℝ) • u)) := by
    rw [zero_smul, add_zero]; exact hDS
  have hA0 : HasDerivAt (fun s : ℝ => fderiv ℝ (thdS (γ := γ) f t) (x, v + s • u))
      (fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v) (0, u)) 0 := by
    convert (h0.comp (0 : ℝ) hl.hasFDerivAt).hasDerivAt using 1 <;> simp [Function.comp_def]
  have hA := hA0.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : Pos), a))
  have hB' : HasDerivAt (fun s : ℝ => -inner ℝ (fderiv ℝ (thdS (γ := γ) f t) (x, v + s • u) (0, a)) b - γ * inner ℝ a b)
      (-inner ℝ (fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v) (0, u) (0, a)) b) 0 := by
    have hB := ((hA.inner ℝ (hasDerivAt_const (0 : ℝ) b)).neg).sub_const (γ * inner ℝ a b)
    convert hB using 1
    simp
  exact hline.unique hB'

/-- the bound of `D_free D_v S` at `(t,x,v)` (the constant `2C + C^2`, independent of `gamma`). -/
theorem thd_free_at {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    ‖deriv (fun τ : ℝ => fderiv ℝ (fun w : Pos => thdS (γ := γ) f (t + τ) (x + τ • v, w)) v) 0‖
      ≤ 2 * C + C * C := by
  have hC : 0 ≤ C := hf.C_pos.le
  have hK0 : 0 ≤ 2 * C + C * C := add_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg hC hC)
  have hq0 : (t, (x, v)) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
  -- bounds on the data at `(x,v)`
  have hEb : ‖E f t x‖ ≤ C := by
    have h := hf.field_derivatives t ht (x, v) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hD1b : ‖fderiv ℝ (thdS (γ := γ) f t) (x, v)‖ ≤ C := by
    have h1 : ‖iteratedFDeriv ℝ 1 (thdS (γ := γ) f t) (x, v)‖ ≤ C :=
      hf.thermal_score_derivatives t ht (x, v) 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h1
    exact h1
  have hD2b : ‖fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v)‖ ≤ C := by
    have h2 : ‖iteratedFDeriv ℝ 2 (thdS (γ := γ) f t) (x, v)‖ ≤ C :=
      hf.thermal_score_derivatives t ht (x, v) 2 (by norm_num)
    have key : ‖fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v)‖
        = ‖iteratedFDeriv ℝ 2 (thdS (γ := γ) f t) (x, v)‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [key]
    exact h2
  -- the position-velocity pairings: `|D^2 lam(w_a, y_b)| <= C |a| |b|`
  have hyw : ∀ a b : Pos,
      |fderiv ℝ (fderiv ℝ (thdLam f)) (t, (x, v)) (thdWv a) (thdYx b)| ≤ C * ‖a‖ * ‖b‖ := by
    intro a b
    rw [thd_D2_symm hf hq0 (thdWv a) (thdYx b), thd_Dyx_formula hf hq0 b a, abs_neg]
    have hbb : ‖((b, 0) : Phase)‖ = ‖b‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hop1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (thdS (γ := γ) f t) (x, v)) ((b, 0) : Phase)
    rw [hbb] at hop1
    have h1 := abs_real_inner_le_norm (fderiv ℝ (thdS (γ := γ) f t) (x, v) (b, 0)) a
    have h2 := mul_le_mul_of_nonneg_right hop1 (norm_nonneg a)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD1b (norm_nonneg b)) (norm_nonneg a)
    linarith
  -- the field term: `|D^3 lam(w_u; w_a, w_b)| <= C^2 |a| |b|`
  have hwE : ∀ a b : Pos,
      |fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) (t, (x, v)) (thdWv (E f t x)) (thdWv a) (thdWv b)|
        ≤ C * C * ‖a‖ * ‖b‖ := by
    intro a b
    rw [thd_D3_wE hf ht x v (E f t x) a b, abs_neg]
    have hbE : ‖((0, E f t x) : Phase)‖ = ‖E f t x‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have hba : ‖((0, a) : Phase)‖ = ‖a‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have hop2 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v))
      ((0, E f t x) : Phase) ((0, a) : Phase)
    rw [hbE, hba] at hop2
    have h3 : ‖fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v)‖ * ‖E f t x‖ * ‖a‖ ≤ C * ‖E f t x‖ * ‖a‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2b (norm_nonneg _)) (norm_nonneg _)
    have h4 := abs_real_inner_le_norm (fderiv ℝ (fderiv ℝ (thdS (γ := γ) f t)) (x, v) (0, E f t x) (0, a)) b
    have h5 := mul_le_mul_of_nonneg_right (le_trans hop2 h3) (norm_nonneg b)
    have h6 : C * ‖E f t x‖ ≤ C * C := mul_le_mul_of_nonneg_left hEb hC
    have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (norm_nonneg a)) (norm_nonneg b)
    linarith
  -- the slice derivative: the bilinear identity
  set Φ : ℝ → (Pos →L[ℝ] Pos) :=
    fun τ => fderiv ℝ (fun w : Pos => thdS (γ := γ) f (t + τ) (x + τ • v, w)) v with hΦdef
  show ‖deriv Φ 0‖ ≤ 2 * C + C * C
  by_cases hΦ : DifferentiableAt ℝ Φ 0
  · have hval : ∀ e e' : Pos, inner ℝ (deriv Φ 0 e') e
        = -(fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) (t, (x, v)) (1, (v, 0)) (thdWv e') (thdWv e)) := by
      intro e e'
      have hder : HasDerivAt (fun τ : ℝ => inner ℝ (Φ τ e') e) (inner ℝ (deriv Φ 0 e') e) 0 := by
        have h := (hΦ.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) e')).inner ℝ (hasDerivAt_const (0 : ℝ) e)
        convert h using 1
        simp
      have hG := ((thd_D2_line hf hq0 (1, (v, 0)) (thdWv e') (thdWv e)).neg).sub_const (γ * inner ℝ e' e)
      have heq : (fun τ : ℝ => inner ℝ (Φ τ e') e) =ᶠ[𝓝 (0 : ℝ)]
          (fun τ : ℝ => -(fderiv ℝ (fderiv ℝ (thdLam f)) ((t, (x, v)) + τ • ((1 : ℝ), ((v, 0) : Phase)))
            (thdWv e') (thdWv e)) - γ * inner ℝ e' e) := by
        filter_upwards [thd_time_mem ht] with τ hτ
        have hΦτ : Φ τ e' = fderiv ℝ (thdS (γ := γ) f (t + τ)) (x + τ • v, v) (0, e') :=
          thd_slice_fderiv hf hτ (x + τ • v) v e'
        have hm : (t + τ, (x + τ • v, v)) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨hτ, mem_univ _⟩
        have hH := thd_H_formula hf hm e e'
        have hpt : (t, (x, v)) + τ • ((1 : ℝ), ((v, 0) : Phase)) = (t + τ, (x + τ • v, v)) := by
          simp
        rw [hΦτ, hpt]
        linarith [hH]
      exact hder.unique (hG.congr_of_eventuallyEq heq)
    have hsplit : ((1 : ℝ), ((v, 0) : Phase)) = thdX f (t, (x, v)) - thdWv (E f t x) := by
      simp [thdX, thdWv]
    have hident : ∀ e e' : Pos, inner ℝ (deriv Φ 0 e') e
        = fderiv ℝ (fderiv ℝ (thdLam f)) (t, (x, v)) (thdWv e) (thdYx e')
          + fderiv ℝ (fderiv ℝ (thdLam f)) (t, (x, v)) (thdWv e') (thdYx e)
          + fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) (t, (x, v)) (thdWv (E f t x)) (thdWv e') (thdWv e) := by
      intro e e'
      have hX := thd_X_part hf hq0 e' e
      rw [hval e e', hsplit]
      simp [map_sub]
      linarith [hX]
    have hbound : ∀ e e' : Pos, |inner ℝ (deriv Φ 0 e') e| ≤ (2 * C + C * C) * ‖e'‖ * ‖e‖ := by
      intro e e'
      rw [hident e e']
      have h1 := hyw e e'
      have h2 := hyw e' e
      have h3 := hwE e' e
      have h4 := abs_add_three (fderiv ℝ (fderiv ℝ (thdLam f)) (t, (x, v)) (thdWv e) (thdYx e'))
        (fderiv ℝ (fderiv ℝ (thdLam f)) (t, (x, v)) (thdWv e') (thdYx e))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) (t, (x, v)) (thdWv (E f t x)) (thdWv e') (thdWv e))
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 (fun e' => ?_)
    have hb := hbound (deriv Φ 0 e') e'
    rw [real_inner_self_eq_norm_sq] at hb
    have hh : ‖deriv Φ 0 e'‖ ^ 2 ≤ (2 * C + C * C) * ‖e'‖ * ‖deriv Φ 0 e'‖ := le_trans (le_abs_self _) hb
    rcases eq_or_lt_of_le (norm_nonneg (deriv Φ 0 e')) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hK0 (norm_nonneg _)
    · nlinarith
  · rw [deriv_zero_of_not_differentiableAt hΦ, norm_zero]
    exact hK0

/-- D4, clause `free` of `PotData`: `D_free D_v S` is bounded (`D_free = d_t + v.d_x`, no field term). -/
theorem thd_pot_free {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) :
    ∃ K : ℝ, ∀ t ∈ paddedWindow T pad, ∀ (x v : Pos),
      ‖deriv (fun τ : ℝ => fderiv ℝ (fun w : Pos => (fun t z => score f t z - γ • z.2) (t + τ) (x + τ • v, w)) v) 0‖ ≤ K :=
  ⟨2 * C + C * C, fun t ht x v => thd_free_at hf ht x v⟩

end ChaosF.Thd
