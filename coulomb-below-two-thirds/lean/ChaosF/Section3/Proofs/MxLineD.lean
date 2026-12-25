module

public import ChaosF.Section3.Proofs.MxLineF
public import ChaosF.Section3.Proofs.MxG1F

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Derivative of `v' ↦ Ψ v' w` in a fixed direction. -/
lemma mx_l4_P1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : Pos → (Pos →L[ℝ] E))
    (w u h : Pos) (hΨ : DifferentiableAt ℝ Ψ u) :
    fderiv ℝ (fun y => Ψ y w) u h = fderiv ℝ Ψ u h w := by
  have hc := ((ContinuousLinearMap.apply ℝ E w).hasFDerivAt).comp u hΨ.hasFDerivAt
  have e : fderiv ℝ (fun y => Ψ y w) u = (ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ Ψ u) :=
    hc.fderiv
  rw [e]; rfl

/-- Derivative of the diagonal `v' ↦ c v' v'`. -/
lemma mx_l4_sd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Pos → (Pos →L[ℝ] E))
    (u h : Pos) (hc : DifferentiableAt ℝ c u) :
    fderiv ℝ (fun y => c y y) u h = c u h + fderiv ℝ c u h u := by
  have hu : HasFDerivAt (fun y : Pos => y) (ContinuousLinearMap.id ℝ Pos) u := hasFDerivAt_id u
  have hcl := hc.hasFDerivAt.clm_apply hu
  have e : fderiv ℝ (fun y => c y y) u =
      (c u).comp (ContinuousLinearMap.id ℝ Pos) + (fderiv ℝ c u).flip u := hcl.fderiv
  rw [e]; simp

/-- Second derivative of the diagonal of a smooth family of functionals. -/
lemma mx_l4_diag (Gc : Pos → (Pos →L[ℝ] ℝ)) (hG : ContDiff ℝ (⊤ : ℕ∞) Gc) (v k l : Pos) :
    iteratedFDeriv ℝ 2 (fun v' => Gc v' v') v ![k, l] =
      iteratedFDeriv ℝ 2 (fun v' => Gc v' v) v ![k, l] +
        fderiv ℝ (fun v' => Gc v' l) v k + fderiv ℝ (fun v' => Gc v' k) v l := by
  have hGd : ∀ u : Pos, DifferentiableAt ℝ Gc u := fun u => (hG.differentiable (by simp)) u
  have hAc : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Gc) := hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hAd : ∀ u : Pos, DifferentiableAt ℝ (fderiv ℝ Gc) u :=
    fun u => (hAc.differentiable (by simp)) u
  have hF2C : ContDiff ℝ (⊤ : ℕ∞) (fun v' : Pos => Gc v' v') := hG.clm_apply contDiff_id
  have hF1C : ContDiff ℝ (⊤ : ℕ∞) (fun v' : Pos => Gc v' v) := hG.clm_apply contDiff_const
  have hF2d : DifferentiableAt ℝ (fderiv ℝ (fun v' : Pos => Gc v' v')) v :=
    ((hF2C.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) v
  have hF1d : DifferentiableAt ℝ (fderiv ℝ (fun v' : Pos => Gc v' v)) v :=
    ((hF1C.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) v
  have hGl : DifferentiableAt ℝ (fun y => Gc y l) v := (hGd v).clm_apply (differentiableAt_const l)
  have hLl : DifferentiableAt ℝ (fun y => fderiv ℝ Gc y l) v :=
    (hAd v).clm_apply (differentiableAt_const l)
  have hLy : DifferentiableAt ℝ (fun y => fderiv ℝ Gc y l y) v :=
    hLl.clm_apply differentiableAt_id
  have hF2 : ∀ u h : Pos, fderiv ℝ (fun v' => Gc v' v') u h = Gc u h + fderiv ℝ Gc u h u :=
    fun u h => mx_l4_sd Gc u h (hGd u)
  have hF1 : ∀ y l' : Pos, fderiv ℝ (fun v' => Gc v' v) y l' = fderiv ℝ Gc y l' v :=
    fun y l' => mx_l4_P1 Gc v y l' (hGd y)
  have e1 : fderiv ℝ (fderiv ℝ (fun v' : Pos => Gc v' v')) v k l =
      fderiv ℝ (fun y => fderiv ℝ (fun v' : Pos => Gc v' v') y l) v k :=
    (mx_l4_P1 (fderiv ℝ (fun v' : Pos => Gc v' v')) l v k hF2d).symm
  have e2 : (fun y => fderiv ℝ (fun v' : Pos => Gc v' v') y l) =
      fun y => Gc y l + fderiv ℝ Gc y l y := funext fun y => hF2 y l
  have e3 : fderiv ℝ (fun y => Gc y l + fderiv ℝ Gc y l y) v k =
      fderiv ℝ Gc v k l + (fderiv ℝ Gc v l k + fderiv ℝ (fderiv ℝ Gc) v k l v) := by
    have hadd : ∀ φ ψ : Pos →L[ℝ] ℝ, (φ + ψ) k = φ k + ψ k := fun φ ψ => rfl
    have hsum : fderiv ℝ (fun y => Gc y l + fderiv ℝ Gc y l y) v =
        fderiv ℝ (fun y => Gc y l) v + fderiv ℝ (fun y => fderiv ℝ Gc y l y) v :=
      fderiv_add hGl hLy
    rw [hsum, hadd,
      mx_l4_P1 Gc l v k (hGd v),
      mx_l4_sd (fun y => fderiv ℝ Gc y l) v k hLl, mx_l4_P1 (fderiv ℝ Gc) l v k (hAd v)]
  have r1 : fderiv ℝ (fderiv ℝ (fun v' : Pos => Gc v' v)) v k l =
      fderiv ℝ (fderiv ℝ Gc) v k l v := by
    have e4 : (fun y => fderiv ℝ (fun v' : Pos => Gc v' v) y l) = fun y => fderiv ℝ Gc y l v :=
      funext fun y => hF1 y l
    rw [← mx_l4_P1 (fderiv ℝ (fun v' : Pos => Gc v' v)) l v k hF1d, e4,
      mx_l4_P1 (fun y => fderiv ℝ Gc y l) v v k hLl, mx_l4_P1 (fderiv ℝ Gc) l v k (hAd v)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e1, e2, e3, r1, mx_l4_P1 Gc l v k (hGd v), mx_l4_P1 Gc k v l (hGd v)]
  ring

/-- Bracket 1: the second derivative of `F1` at `v`. -/
lemma mx_l4_br1 : ∃ C : ℝ, ∀ (U hh B' : ℝ) (x v : Pos), 0 < U → 0 < B' → 1000 * B' ≤ hh →
    U / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 * U →
    ‖iteratedFDeriv ℝ 2 (mx_l4_F1 U hh B' x) v‖ ≤ C * (hh / (B' * U)) ^ 2 := by
  obtain ⟨K, hK1, hK2, hK3, hK4, hK5, hK6⟩ := mx_l4_K
  obtain ⟨C3, hC3⟩ := mx_ln_base K mx_l4_rt (deriv mx_t1) mx_t2
    (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) mx_l4_rt_contDiff
    (contDiff_infty_iff_deriv.1 mx_t1_contDiff).2 mx_t2_contDiff mx_O_contDiff hK1 hK2 hK4 hK6
  refine ⟨9 * |C3|, fun U hh B' x v hU hB hhB hvL hvU => ?_⟩
  have hh0 : 0 < hh := by linarith
  have hvne : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hvL; linarith
  by_cases hx : ‖x‖ ≤ 3 * hh
  · have hl := hC3 U B' hh (3 * hh) hU hB (by linarith) (by linarith) x v hx hvL hvU 2 (by norm_num)
    have hl' : ‖iteratedFDeriv ℝ 2 (mx_l4_F1 U hh B' x) v‖ ≤ C3 * (3 * hh / (B' * U)) ^ 2 := hl
    have hX : (0 : ℝ) ≤ (hh / (B' * U)) ^ 2 := by positivity
    calc ‖iteratedFDeriv ℝ 2 (mx_l4_F1 U hh B' x) v‖ ≤ C3 * (3 * hh / (B' * U)) ^ 2 := hl'
      _ = (C3 * 9) * (hh / (B' * U)) ^ 2 := by ring
      _ ≤ (|C3| * 9) * (hh / (B' * U)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hX
          nlinarith [le_abs_self C3]
      _ = 9 * |C3| * (hh / (B' * U)) ^ 2 := by ring
  · have hz : ∀ᶠ w in 𝓝 v, mx_l4_F1 U hh B' x w = 0 := by
      filter_upwards [isOpen_ne.mem_nhds hvne] with w hw
      exact mx_l4_F1_zero hB hhB x w hw (not_le.1 hx).le
    rw [mx_iter_norm_zero hz 2]
    positivity

/-- Bracket 2: the second derivative of `F2` at `v`. -/
lemma mx_l4_br2 : ∃ C : ℝ, ∀ (U hh B' : ℝ) (x v : Pos), 0 < U → 0 < B' → 1000 * B' ≤ hh →
    U / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 * U →
    ‖iteratedFDeriv ℝ 2 (mx_l4_F2 U hh B' x) v‖ ≤ C * (1 / U) ^ 2 := by
  obtain ⟨K, hK1, hK2, hK3, hK4, hK5, hK6⟩ := mx_l4_K
  obtain ⟨C3, hC3⟩ := mx_ln_base K mx_l4_rt mx_t1 (deriv mx_t2)
    (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) mx_l4_rt_contDiff mx_t1_contDiff
    (contDiff_infty_iff_deriv.1 mx_t2_contDiff).2 mx_O_contDiff hK1 hK3 hK5 hK6
  refine ⟨28900 * |C3|, fun U hh B' x v hU hB hhB hvL hvU => ?_⟩
  by_cases hx : ‖x‖ ≤ 170 * B'
  · have hl := hC3 U B' hh (170 * B') hU hB (by linarith) (by linarith) x v hx hvL hvU 2
      (by norm_num)
    have hl' : ‖iteratedFDeriv ℝ 2 (mx_l4_F2 U hh B' x) v‖ ≤ C3 * (170 * B' / (B' * U)) ^ 2 := hl
    have hBne : B' ≠ 0 := hB.ne'
    have hUne : U ≠ 0 := hU.ne'
    have e : (170 * B' / (B' * U)) ^ 2 = 28900 * (1 / U) ^ 2 := by
      field_simp
      ring
    have hX : (0 : ℝ) ≤ (1 / U) ^ 2 := by positivity
    calc ‖iteratedFDeriv ℝ 2 (mx_l4_F2 U hh B' x) v‖ ≤ C3 * (170 * B' / (B' * U)) ^ 2 := hl'
      _ = C3 * 28900 * (1 / U) ^ 2 := by rw [e]; ring
      _ ≤ |C3| * 28900 * (1 / U) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hX
          nlinarith [le_abs_self C3]
      _ = 28900 * |C3| * (1 / U) ^ 2 := by ring
  · have hvne : v ≠ 0 := by
      intro h; rw [h, norm_zero] at hvL; linarith
    have hz : ∀ᶠ w in 𝓝 v, mx_l4_F2 U hh B' x w = 0 := by
      filter_upwards [isOpen_ne.mem_nhds hvne] with w hw
      exact mx_l4_F2_zero hB hhB x w hw (not_le.1 hx).le
    rw [mx_iter_norm_zero hz 2]
    positivity

/-- (b4) the mixed term `D_x D_v² ga` obtained from `mx_exch`. -/
theorem mx_ga_b4 : ∃ C : ℝ, ∀ (U hh B' s2 : ℝ) (x v k l : Pos), 0 < U → 0 < B' →
    1000 * B' ≤ hh → 0 ≤ s2 →
    |fderiv ℝ (fun x' : Pos => iteratedFDeriv ℝ 2 (fun v' : Pos => mx_ga U hh B' s2 x' v') v
        ![k, l]) x v| ≤
      C * (s2 / (B' * U ^ 2) + s2 * (hh / B') ^ 2 / (hh * U ^ 2)) * ‖k‖ * ‖l‖ *
        (if U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' then 1 else 0) := by
  obtain ⟨C1, hC1⟩ := mx_l4_br1
  obtain ⟨C2, hC2⟩ := mx_l4_br2
  obtain ⟨C3, hC3⟩ := mx_ga_b2x
  refine ⟨|C1| + |C2| + 2 * |C3|, fun U hh B' s2 x v k l hU hB hhB hs => ?_⟩
  have hh0 : 0 < hh := by linarith
  have hΦ := mx_ga_contDiff U hh B' s2 hU
  have hEx : fderiv ℝ (fun x' : Pos => iteratedFDeriv ℝ 2 (fun v' : Pos => mx_ga U hh B' s2 x' v') v
      ![k, l]) x v = iteratedFDeriv ℝ 2
        (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x v) v ![k, l] :=
    mx_exch (fun p : Pos × Pos => mx_ga U hh B' s2 p.1 p.2) hΦ x v v k l
  rw [hEx]
  by_cases hS : U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
      -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B'
  swap
  · rw [if_neg hS, mul_zero]
    have hz := mx_l4_nS (s2 := s2) hU hB hh0 hS v
    have h0 := mx_iter_norm_zero
      (f := fun w : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' w) x v) hz 2
    have h1 := mx_l4_app2
      (fun w : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' w) x v) v k l
    rw [h0, zero_mul, zero_mul] at h1
    rw [← Real.norm_eq_abs]
    exact h1
  rw [if_pos hS, mul_one]
  have hvne : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hS; linarith [hS.1]
  have hGcS : ContDiff ℝ (⊤ : ℕ∞)
      (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x) := by
    have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fun q : Pos × Pos => mx_ga U hh B' s2 q.1 q.2)) :=
      hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hT : ContDiff ℝ (⊤ : ℕ∞) (fun v' : Pos => ((x, v') : Pos × Pos)) :=
      contDiff_const.prodMk contDiff_id
    have hc := (hD.comp hT).clm_comp (contDiff_const (c := ContinuousLinearMap.inl ℝ Pos Pos))
    have e : (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x) =
        fun v' : Pos => (fderiv ℝ (fun q : Pos × Pos => mx_ga U hh B' s2 q.1 q.2) (x, v')).comp
          (ContinuousLinearMap.inl ℝ Pos Pos) := by
      funext v'
      have hg : HasFDerivAt (fun x' : Pos => ((x', v') : Pos × Pos))
          (ContinuousLinearMap.inl ℝ Pos Pos) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const v' x)
      have hf := ((hΦ.differentiable (by simp)) (x, v')).hasFDerivAt.comp x hg
      exact hf.fderiv
    rw [e]; exact hc
  have hD := mx_l4_diag (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x)
    hGcS v k l
  beta_reduce at hD
  have hev : (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x v') =ᶠ[𝓝 v]
      (fun v' : Pos => (-(s2 / hh)) * mx_l4_F1 U hh B' x v' + (-(s2 / B')) * mx_l4_F2 U hh B' x v') := by
    filter_upwards [isOpen_ne.mem_nhds hvne] with w hw
    show fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' w) x w =
      (-(s2 / hh)) * mx_l4_F1 U hh B' x w + (-(s2 / B')) * mx_l4_F2 U hh B' x w
    rw [mx_l4_H_eq U hh B' s2 x w hU hB hw]
    ring
  rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds] at hD
  have hFc := mx_l4_F_cd U hh B' x v hvne
  have hHs := mx_l4_comb hFc.1 hFc.2 (-(s2 / hh)) (-(s2 / B')) 2
  have hHapp := mx_l4_app2
    (fun v' : Pos => (-(s2 / hh)) * mx_l4_F1 U hh B' x v' + (-(s2 / B')) * mx_l4_F2 U hh B' x v') v k l
  have hab1 : |-(s2 / hh)| = s2 / hh := by rw [abs_neg, abs_of_nonneg (div_nonneg hs hh0.le)]
  have hab2 : |-(s2 / B')| = s2 / B' := by rw [abs_neg, abs_of_nonneg (div_nonneg hs hB.le)]
  rw [hab1, hab2] at hHs
  have hb1 : ‖iteratedFDeriv ℝ 2 (mx_l4_F1 U hh B' x) v‖ ≤ |C1| * (hh / (B' * U)) ^ 2 :=
    (hC1 U hh B' x v hU hB hhB hS.1 hS.2.1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C1) (sq_nonneg _))
  have hb2 : ‖iteratedFDeriv ℝ 2 (mx_l4_F2 U hh B' x) v‖ ≤ |C2| * (1 / U) ^ 2 :=
    (hC2 U hh B' x v hU hB hhB hS.1 hS.2.1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C2) (sq_nonneg _))
  have hHn : ‖iteratedFDeriv ℝ 2 (fun v' : Pos => (-(s2 / hh)) * mx_l4_F1 U hh B' x v' +
      (-(s2 / B')) * mx_l4_F2 U hh B' x v') v‖ ≤
      |C1| * (s2 * (hh / B') ^ 2 / (hh * U ^ 2)) + |C2| * (s2 / (B' * U ^ 2)) := by
    calc _ ≤ (s2 / hh) * ‖iteratedFDeriv ℝ 2 (mx_l4_F1 U hh B' x) v‖ +
          (s2 / B') * ‖iteratedFDeriv ℝ 2 (mx_l4_F2 U hh B' x) v‖ := hHs
      _ ≤ (s2 / hh) * (|C1| * (hh / (B' * U)) ^ 2) + (s2 / B') * (|C2| * (1 / U) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (div_nonneg hs hh0.le))
            (mul_le_mul_of_nonneg_left hb2 (div_nonneg hs hB.le))
      _ = |C1| * (s2 * (hh / B') ^ 2 / (hh * U ^ 2)) + |C2| * (s2 / (B' * U ^ 2)) := by
          have hBne : B' ≠ 0 := hB.ne'
          have hUne : U ≠ 0 := hU.ne'
          have hhne : hh ≠ 0 := hh0.ne'
          field_simp
  have hA1 := mx_l4_app1 (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x l) v k
  have hA2 := mx_l4_app1 (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x k) v l
  have hm1 := hC3 U hh B' s2 x l v hU hB hhB hs 1 le_rfl
  have hm2 := hC3 U hh B' s2 x k v hU hB hhB hs 1 le_rfl
  rw [if_pos hS, mul_one] at hm1 hm2
  simp only [pow_one] at hm1 hm2
  have hZ : ∀ t : ℝ, 0 ≤ t → 0 ≤ s2 / U * (hh / B' / U) * (t / B') := fun t ht =>
    mul_nonneg (mul_nonneg (div_nonneg hs hU.le) (div_nonneg (div_nonneg hh0.le hB.le) hU.le))
      (div_nonneg ht hB.le)
  have hZe : ∀ t : ℝ, s2 / U * (hh / B' / U) * (t / B') = s2 * (hh / B') ^ 2 / (hh * U ^ 2) * t := by
    intro t
    have hBne : B' ≠ 0 := hB.ne'
    have hUne : U ≠ 0 := hU.ne'
    have hhne : hh ≠ 0 := hh0.ne'
    field_simp
  have hA1b : ‖fderiv ℝ (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x l) v k‖ ≤
      |C3| * (s2 * (hh / B') ^ 2 / (hh * U ^ 2) * ‖l‖) * ‖k‖ := by
    refine hA1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg k))
    calc _ ≤ C3 * (s2 / U * (hh / B' / U) * (‖l‖ / B')) := by simpa only [mul_assoc] using hm1
      _ ≤ |C3| * (s2 / U * (hh / B' / U) * (‖l‖ / B')) :=
          mul_le_mul_of_nonneg_right (le_abs_self C3) (hZ _ (norm_nonneg l))
      _ = |C3| * (s2 * (hh / B') ^ 2 / (hh * U ^ 2) * ‖l‖) := by rw [hZe]
  have hA2b : ‖fderiv ℝ (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x k) v l‖ ≤
      |C3| * (s2 * (hh / B') ^ 2 / (hh * U ^ 2) * ‖k‖) * ‖l‖ := by
    refine hA2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg l))
    calc _ ≤ C3 * (s2 / U * (hh / B' / U) * (‖k‖ / B')) := by simpa only [mul_assoc] using hm2
      _ ≤ |C3| * (s2 / U * (hh / B' / U) * (‖k‖ / B')) :=
          mul_le_mul_of_nonneg_right (le_abs_self C3) (hZ _ (norm_nonneg k))
      _ = |C3| * (s2 * (hh / B') ^ 2 / (hh * U ^ 2) * ‖k‖) := by rw [hZe]
  have hK : 0 ≤ ‖k‖ := norm_nonneg k
  have hL : 0 ≤ ‖l‖ := norm_nonneg l
  have hX : 0 ≤ s2 / (B' * U ^ 2) := div_nonneg hs (mul_nonneg hB.le (sq_nonneg _))
  have hY : 0 ≤ s2 * (hh / B') ^ 2 / (hh * U ^ 2) :=
    div_nonneg (mul_nonneg hs (sq_nonneg _)) (mul_nonneg hh0.le (sq_nonneg _))
  set D2F := iteratedFDeriv ℝ 2 (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x v) v
    ![k, l] with hD2F
  set D2H := iteratedFDeriv ℝ 2 (fun v' : Pos => (-(s2 / hh)) * mx_l4_F1 U hh B' x v' +
    (-(s2 / B')) * mx_l4_F2 U hh B' x v') v ![k, l] with hD2H'
  set A1 := fderiv ℝ (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x l) v k
    with hA1'
  set A2 := fderiv ℝ (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x k) v l
    with hA2'
  have hD' : D2F = D2H - A1 - A2 := by linarith [hD]
  have hsplit : ‖D2F‖ ≤ ‖D2H‖ + ‖A1‖ + ‖A2‖ := by
    rw [hD']
    have h1 := norm_sub_le (D2H - A1) A2
    have h2 := norm_sub_le D2H A1
    linarith
  have hmid : ‖D2H‖ ≤ (|C1| * (s2 * (hh / B') ^ 2 / (hh * U ^ 2)) + |C2| * (s2 / (B' * U ^ 2))) * ‖k‖ * ‖l‖ :=
    hHapp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHn hK) hL)
  set X := s2 / (B' * U ^ 2) with hXdef
  set Y := s2 * (hh / B') ^ 2 / (hh * U ^ 2) with hYdef
  have hcalc : (|C1| + |C2| + 2 * |C3|) * (X + Y) * ‖k‖ * ‖l‖ -
      ((|C1| * (Y) + |C2| * (X)) * ‖k‖ * ‖l‖ +
        |C3| * (Y * ‖l‖) * ‖k‖ +
        |C3| * (Y * ‖k‖) * ‖l‖) =
      |C1| * (X) * ‖k‖ * ‖l‖ +
        |C2| * (Y) * ‖k‖ * ‖l‖ + 2 * |C3| * X * ‖k‖ * ‖l‖ := by
    ring
  have hpos : 0 ≤ |C1| * (X) * ‖k‖ * ‖l‖ + |C2| * (Y) * ‖k‖ * ‖l‖ + 2 * |C3| * X * ‖k‖ * ‖l‖ := by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg C1) hX) hK) hL
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg C2) hY) hK) hL
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg C3)) hX) hK) hL
    linarith
  rw [← Real.norm_eq_abs]
  linarith [hsplit, hmid, hA1b, hA2b, hcalc, hpos]

end ChaosF.Proofs
