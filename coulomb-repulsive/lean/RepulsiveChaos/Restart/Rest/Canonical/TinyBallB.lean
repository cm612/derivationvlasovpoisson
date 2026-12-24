module
public import RepulsiveChaos.Likelihood.Average

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Classical
open scoped ENNReal

/-- CP3: unweighted primitive for the residual ball, no spurious q/r term. -/
theorem tiny_ball_B_sup (T pad Cdata cdata : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ κ : ℝ, 0 ≤ κ → ∀ K : Pos → Pos, (∀ x, K (-x) = -K x) → (∀ x : Pos, 4*r < ‖x‖ → K x = 0) →
      (∀ x, ‖K x‖ ≤ κ) → ∀ N : ℕ, 1 ≤ N → ∀ z z' : Phase,
        τ*|primitiveB f φ K N τ t z z'| ≤ C*charge N*κ*r := by
  classical
  obtain ⟨Cvis, τ₀', hCvis, hτ₀', H⟩ := characteristic_visit T pad Cdata cdata 4 (by norm_num)
  set V := volume.real (Metric.ball (0:Pos) 1) with hV_def
  set I := ∫ y : Pos, Real.exp (-cdata * ‖y‖) with hI_def
  have hV : 0 ≤ V := measureReal_nonneg
  have hI : 0 ≤ I := integral_nonneg (fun y => (Real.exp_pos _).le)
  refine ⟨10 * (|Cdata|) * Cvis + 1920*Cdata^2*(V*I) + 1, min τ₀' 1, ?_, lt_min hτ₀' one_pos, ?_⟩
  · have h1 : 0 ≤ 10 * (|Cdata|) * Cvis := by positivity
    have h2 : 0 ≤ 1920*Cdata^2*(V*I) := by positivity
    linarith
  intro f hf φ hφ t τ r ht hτ0 hr hrτ κ hκ K hKodd hKs hKb N hN z z'
  have hτpos : 0 < τ := ht.2.2
  have hτ1 : τ ≤ 1 := hτ0.trans (min_le_right _ _)
  have hr1 : r ≤ 1 := hrτ.trans hτ1
  have hCpos : 0 < Cdata := hf.C_pos
  have habs : |Cdata| = Cdata := abs_of_pos hCpos
  have hcov : Icc t (t+τ) ⊆ paddedWindow T pad := ht.2.1
  have htw : t ∈ paddedWindow T pad := hcov ⟨le_refl t, by linarith⟩
  have hKb' : ∀ x, ‖K x‖ ≤ κ*r^2/r^2 := by
    intro x
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hr.ne'), mul_one]
    exact hKb x
  have hVis := H f hf φ hφ t τ r ht (hτ0.trans (min_le_left _ _)) hr hrτ z z'
  have hw : ∀ u ∈ Icc (0:ℝ) τ, |(fun _ : ℝ => (1:ℝ)) u| ≤ 1 := by simp
  have hsq := shell_Q_sup hf (by norm_num : (0:ℝ) ≤ 4) hr (mul_nonneg hκ (sq_nonneg r)) hKodd
    hKb' hKs hφ.1 hτpos htw hcov z z' hVis hw
  simp only [one_mul] at hsq
  have hκr : (κ*r^2)/r^2 = κ := by field_simp
  have hshell : shellD Cdata cdata 4 (κ*r^2) r = 640*Cdata^2*(V*I)*κ*r^3 := by
    unfold shellD
    rw [hκr, ← hV_def, ← hI_def]
    ring
  have hr2 : r^2*τ ≤ 1 := by nlinarith
  have hr3 : r^3*τ ≤ r := by nlinarith
  have key : 2*Cdata*(1+4)*κ*(Cvis*r) + 3*(640*Cdata^2*(V*I)*κ*r^3)*τ ≤
      (10*Cdata*Cvis + 1920*Cdata^2*(V*I))*κ*r := by
    have := mul_le_mul_of_nonneg_left hr3 (by positivity : (0:ℝ) ≤ 1920*Cdata^2*(V*I)*κ)
    nlinarith [this]
  have hbnd : ‖∫ u in Icc 0 τ, centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      (10*Cdata*Cvis + 1920*Cdata^2*(V*I))*κ*r := by
    refine hsq.trans (le_of_eq_of_le ?_ key)
    rw [hκr, hshell]
  have hc0 : 0 ≤ charge N := by unfold charge; positivity
  have hcr : 0 ≤ charge N * κ * r := by positivity
  have hBeq : τ*|primitiveB f φ K N τ t z z'| = charge N * ‖∫ u in Icc 0 τ, centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖ := by
    unfold primitiveB
    rw [integral_const_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos (inv_pos.mpr hτpos), Real.norm_eq_abs]
    field_simp
  rw [hBeq,habs]
  calc charge N * ‖∫ u in Icc 0 τ, centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖
      ≤ charge N * ((10*Cdata*Cvis + 1920*Cdata^2*(V*I))*κ*r) :=
        mul_le_mul_of_nonneg_left hbnd hc0
    _ ≤ (10*Cdata*Cvis + 1920*Cdata^2*(V*I) + 1)*charge N*κ*r := by nlinarith [hcr]


end RepulsiveChaos.RestartRest
