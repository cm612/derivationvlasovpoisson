module

public import RieszChaos.ProofsB.VarSup.PicardFirst
public import RieszChaos.ProofsB.VarSup.PicardAffine

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open Set MeasureTheory CoulombCutoff
open scoped NNReal

private theorem abs_sub_le_log_mul_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ (a + b) * |Real.log a - Real.log b| := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
      |x - y| ≤ (x + y) * |Real.log x - Real.log y| := by
    have he := Real.add_one_le_exp (Real.log y - Real.log x)
    rw [Real.exp_sub, Real.exp_log hy, Real.exp_log hx] at he
    have hm := (le_div_iff₀ hx).mp he
    have hl : 0 ≤ Real.log x - Real.log y := sub_nonneg.mpr (Real.log_le_log hy hyx)
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg hl]
    calc
      _ ≤ x * (Real.log x - Real.log y) := by nlinarith only [hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hl
  rcases le_total b a with h | h
  · exact aux a b ha hb h
  · rw [abs_sub_comm a b, abs_sub_comm (Real.log a) (Real.log b), add_comm]
    exact aux b a hb ha h

set_option maxHeartbeats 150000 in
/-- On a sufficiently short interval, the initial log-distance controls the field,
characteristic and transported log-density differences. -/
theorem uncut_nonlinear_stability {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ T R A B P : ℝ, 0 ≤ T → 0 ≤ R → 0 ≤ A → 0 ≤ B → 0 ≤ P → ∀ (f g : ℝ → Phase → ℝ) (φ ψ : ℝ → ℝ → Phase → Phase) (f₀ g₀ : Phase → ℝ) (K : NNReal),
    IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ → IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α g)) ψ → (∀ t, LipschitzWith K (CoulombCutoff.vlasovField (rieszField α f) t)) → (∀ t ∈ Icc 0 T, Continuous (f t) ∧ Continuous (g t)) → (∀ t ∈ Icc 0 T, ∀ z, 0 < f t z ∧ 0 < g t z) → (∀ t ∈ Icc 0 T, ∀ z, ‖f t z‖ ≤ A * PhaseWeight z ∧ ‖g t z‖ ≤ A * PhaseWeight z) → (∀ t ∈ Icc 0 T, ∀ z, f t z = f₀ (φ 0 t z) ∧ g t z = g₀ (ψ 0 t z)) → (∀ t ∈ Icc 0 T, ∀ x, ‖rieszField α f t x‖ ≤ R ∧ ‖rieszField α g t x‖ ≤ R) → (∀ z w, |Real.log (f₀ z) - Real.log (f₀ w)| ≤ B * ‖z - w‖) → (∀ z, |Real.log (f₀ z) - Real.log (g₀ z)| ≤ P) → C * A * B * Real.exp (K * T) * T ≤ 1 / 2 → (∀ t ∈ Icc 0 T, ∀ x, ‖rieszField α f t x - rieszField α g t x‖ ≤ 2 * C * A * P) ∧
    (∀ t ∈ Icc 0 T, ∀ z, ‖φ 0 t z - ψ 0 t z‖ ≤ Real.exp (K * T) * T * (2 * C * A * P)) ∧
    ∀ t ∈ Icc 0 T, ∀ z, |Real.log (f t z) - Real.log (g t z)| ≤ 2 * P := by
  obtain ⟨C₀, hC₀, HC⟩ := uncut_weighted_field_difference hα
  let C := 2 * C₀
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro T R A B P hT hR hA hB hP f g φ ψ f₀ g₀ K hφ hψ hLip hc hp hb htr hE hlogf₀ hlog₀ hsmall
  let E := rieszField α
  let S : Set ℝ := {d | ∃ t ∈ Icc 0 T, ∃ x : Pos, d = ‖E f t x - E g t x‖}
  let D := sSup S
  have hS : S.Nonempty := ⟨_, 0, ⟨le_rfl, hT⟩, 0, rfl⟩
  have hSb : BddAbove S := by
    refine ⟨2 * R, ?_⟩
    intro d hd
    obtain ⟨t, ht, x, rfl⟩ := hd
    exact (norm_sub_le _ _).trans (by linarith [(hE t ht x).1, (hE t ht x).2])
  have hDb (t : ℝ) (ht : t ∈ Icc 0 T) (x : Pos) : ‖E f t x - E g t x‖ ≤ D :=
    le_csSup hSb ⟨t, ht, x, rfl⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans (hDb 0 ⟨le_rfl, hT⟩ 0)
  have hflow (t : ℝ) (ht : t ∈ Icc 0 T) (z : Phase) :
      ‖φ 0 t z - ψ 0 t z‖ ≤ Real.exp (K * T) * T * D := by
    have h := timedepFlow_sub_le hLip hφ hψ (e := fun _ => D) continuous_const (s := 0) (t := t)
      (fun r hr y => by
        rw [uIcc_of_le ht.1] at hr
        rw [norm_vlasovField_sub]
        exact hDb r ⟨hr.1, hr.2.trans ht.2⟩ y.1) z
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1, intervalIntegral.integral_const,
      zero_sub, smul_eq_mul, abs_mul, abs_of_nonneg hD] at h
    rw [abs_neg, abs_of_nonneg ht.1] at h
    calc
      _ ≤ Real.exp (K * t) * (t * D) := h
      _ ≤ _ := by
        have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)
        exact (mul_le_mul he (mul_le_mul_of_nonneg_right ht.2 hD) (mul_nonneg ht.1 hD) (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm
  let Q := P + B * (Real.exp (K * T) * T * D)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hlog (t : ℝ) (ht : t ∈ Icc 0 T) (z : Phase) : |Real.log (f t z) - Real.log (g t z)| ≤ Q := by
    rw [(htr t ht z).1, (htr t ht z).2]
    have H := abs_sub_le (Real.log (f₀ (φ 0 t z))) (Real.log (f₀ (ψ 0 t z))) (Real.log (g₀ (ψ 0 t z)))
    have H' := (hlogf₀ (φ 0 t z) (ψ 0 t z)).trans (mul_le_mul_of_nonneg_left (hflow t ht z) hB)
    exact H.trans (by unfold Q; linarith [hlog₀ (ψ 0 t z), H'])
  have hDineq : D ≤ C * A * Q := by
    apply csSup_le hS
    intro d hd
    obtain ⟨t, ht, x, rfl⟩ := hd
    have hdiff (z : Phase) : ‖f t z - g t z‖ ≤ (2 * A * Q) * PhaseWeight z := by
      rw [Real.norm_eq_abs]
      have h₁ := (abs_sub_le_log_mul_sum (hp t ht z).1 (hp t ht z).2).trans
        (mul_le_mul_of_nonneg_left (hlog t ht z) (by linarith [(hp t ht z).1, (hp t ht z).2]))
      have h₂ := (hb t ht z).1
      have h₃ := (hb t ht z).2
      rw [Real.norm_eq_abs, abs_of_pos (hp t ht z).1] at h₂
      rw [Real.norm_eq_abs, abs_of_pos (hp t ht z).2] at h₃
      exact h₁.trans ((mul_le_mul_of_nonneg_right (add_le_add h₂ h₃) hQ).trans_eq (by ring))
    have H := HC (f t) (g t) A A (2 * A * Q) hA hA (by positivity)
      (hc t ht).1 (hc t ht).2 (fun z => (hb t ht z).1) (fun z => (hb t ht z).2) hdiff x
    exact H.trans_eq (by unfold C; ring)
  have hD' : D ≤ 2 * C * A * P := by
    unfold Q at hDineq
    nlinarith only [hDineq, mul_le_mul_of_nonneg_right hsmall hD]
  refine ⟨fun t ht x => (hDb t ht x).trans hD',
    fun t ht z => (hflow t ht z).trans (mul_le_mul_of_nonneg_left hD' (by positivity)), ?_⟩
  intro t ht z
  refine (hlog t ht z).trans ?_
  unfold Q
  have H₁ := mul_le_mul_of_nonneg_left hD' (show 0 ≤ B * (Real.exp (K * T) * T) by positivity)
  have H₂ := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2 * P by positivity)
  nlinarith only [H₁, H₂]

set_option maxHeartbeats 150000 in
/-- The nonlinear comparison applies uniformly to the short-time solutions
coming from admissible perturbation inputs. -/
theorem uncut_common_stability {α : ℝ} (hα : 2 < α ∧ α < 3) (M : ℕ) (C : ℕ → ℝ) (R K A : ℝ)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : ∀ i, 0 ≤ C i) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : ℝ, 0 ≤ T → T ≤ τ / L → ∀ (f g : ℝ → Phase → ℝ) (φ ψ : ℝ → ℝ → Phase → Phase)
        (m ell : ℕ) (a : ℝ) (B : Phase → ℝ) (h : Fin ell → Phase → ℝ),
      PerturbInput M m ell a C B h → ∀ η ∈ doubledParameterBox a ell,
      ∀ (g₀ : Phase → ℝ) (P : ℝ), 0 ≤ P → IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ → IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α g)) ψ → (∀ t, LipschitzWith (K * L).toNNReal (rieszField α f t)) → (∀ t ∈ Icc 0 T, Continuous (f t) ∧ Continuous (g t)) → (∀ t ∈ Icc 0 T, ∀ z, 0 < f t z ∧ 0 < g t z) → (∀ t ∈ Icc 0 T, ∀ z, ‖f t z‖ ≤ A * PhaseWeight z ∧ ‖g t z‖ ≤ A * PhaseWeight z) → (∀ t ∈ Icc 0 T, ∀ z, f t z = PerturbDatum L B h η (φ 0 t z) ∧ g t z = g₀ (ψ 0 t z)) → (∀ t ∈ Icc 0 T, ∀ x, ‖rieszField α f t x‖ ≤ R ∧ ‖rieszField α g t x‖ ≤ R) → (∀ z, |Real.log (PerturbDatum L B h η z) - Real.log (g₀ z)| ≤ P) → ∀ t ∈ Icc 0 T, ∀ z, |Real.log (f t z) - Real.log (g t z)| ≤ 2 * P := by
  obtain ⟨Q, hQ, H⟩ := uncut_nonlinear_stability hα
  let B₀ := 3 + 3 * C 1
  have hB₀ : 0 ≤ B₀ := by unfold B₀; linarith [hC 1]
  let τ := min 1 (1 / (2 * (1 + Q * A * B₀ * Real.exp (1 + K))))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  refine ⟨τ, hτ, ?_⟩
  intro L hL T hT hTL f g φ ψ m ell a B h Hinput η hη g₀ P hP hφ hψ hLip hc hp hb htr hE hinit
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let K' : NNReal := max 1 (K * L).toNNReal
  have hK' : (K' : ℝ) ≤ (1 + K) * L := by
    unfold K'
    rw [NNReal.coe_max, NNReal.coe_one, Real.coe_toNNReal _ (mul_nonneg hK hL0.le)]
    apply max_le
    · nlinarith
    · nlinarith
  have hT' : K' * T ≤ 1 + K := by
    have h₁ := mul_le_mul_of_nonneg_right hK' hT
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hL0.le) (show 0 ≤ 1 + K by positivity)
    have he : L * (τ / L) = τ := by field_simp
    rw [he] at h₂
    have hτ1 : τ ≤ 1 := min_le_left _ _
    have hτ' := mul_le_mul_of_nonneg_left hτ1 (show 0 ≤ 1 + K by positivity)
    nlinarith
  have hsmall : Q * A * (B₀ * L) * Real.exp ((K' : ℝ) * T) * T ≤ 1 / 2 := by
    have he := Real.exp_le_exp.mpr hT'
    have hLT : L * T ≤ τ := (mul_le_mul_of_nonneg_left hTL hL0.le).trans_eq (by field_simp)
    have hτ' : τ ≤ 1 / (2 * (1 + Q * A * B₀ * Real.exp (1 + K))) := min_le_right _ _
    have hsum : (Q * A * B₀ * Real.exp (1 + K)) * τ ≤ 1 / 2 := by
      have H' := (le_div_iff₀ (by positivity : 0 < 2 * (1 + Q * A * B₀ * Real.exp (1 + K)))).mp hτ'
      nlinarith
    calc
      _ = (Q * A * B₀) * (Real.exp ((K' : ℝ) * T) * (L * T)) := by ring
      _ ≤ (Q * A * B₀) * (Real.exp (1 + K) * τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hLT (mul_nonneg hL0.le hT) (Real.exp_pos _).le) (by positivity)
      _ ≤ _ := by nlinarith
  have hlog : ∀ z w, |Real.log (PerturbDatum L B h η z) - Real.log (PerturbDatum L B h η w)| ≤ B₀ * L * ‖z - w‖ := by
    intro z w
    have hd : Differentiable ℝ (fun q => Real.log (PerturbDatum L B h η q)) :=
      ((perturb_contDiff Hinput η L).differentiable (by norm_num)).log
        (fun q => ((perturb_initial_mass Hinput η hη L).2.1 q).ne')
    rw [← Real.norm_eq_abs]
    apply convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hd q) _ (mem_univ w) (mem_univ z)
    intro q _
    have H' := perturb_log_deriv Hinput η hη L q
    rw [abs_of_nonneg hL0.le] at H'
    exact H'.trans (by unfold B₀; nlinarith [hC 1])
  exact (H T R A (B₀ * L) P hT hR hA (by positivity) hP
    f g φ ψ (PerturbDatum L B h η) g₀ K' hφ hψ
    (lipschitzWith_vlasovField hLip) hc hp hb htr hE hlog hinit hsmall).2.2

end RieszChaos.ProofsB.VarSupPicard
