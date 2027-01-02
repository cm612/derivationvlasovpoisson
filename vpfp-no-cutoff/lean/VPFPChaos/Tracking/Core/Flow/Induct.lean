module

public import VPFPChaos.Tracking.Core.Flow.Augment

/-!
# Induction on the order of smoothness: generic ingredients

Growth bound for linear variations, existence and differentiability of the endpoint map of an
admissible family, and the induction predicate `trkCF_Good n V` with its base case.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- Growth bound for a variation: if `η` solves `η' = f` with `‖f r‖ ≤ L ‖η r‖`, then `‖η u‖` is
bounded by `(1 + L T e^{LT}) ‖η s‖` on `[s, t] ⊆ [0, T]`. -/
theorem trkCF_lin_grow {η f : ℝ → V} {s t T L : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hL : 0 ≤ L) (hη : ContinuousOn η (Icc s t)) (hfc : ContinuousOn f (Icc s t))
    (hrep : ∀ u ∈ Icc s t, η u = η s + ∫ r in s..u, f r)
    (hf : ∀ r ∈ Icc s t, ‖f r‖ ≤ L * ‖η r‖) :
    ∀ u ∈ Icc s t, ‖η u‖ ≤ (1 + L * T * Real.exp (L * T)) * ‖η s‖ := by
  intro u hu
  have hsT : 0 ≤ t - s := sub_nonneg.2 hst
  have hf' : ∀ r ∈ Icc s t, ‖f r‖ ≤ L * ‖η s‖ + L * ‖η r - η s‖ := by
    intro r hr
    have e : η s + (η r - η s) = η r := by abel
    have h1 : ‖η r‖ ≤ ‖η s‖ + ‖η r - η s‖ := by
      have := norm_add_le (η s) (η r - η s)
      rwa [e] at this
    exact (hf r hr).trans (by nlinarith [norm_nonneg (η r - η s), norm_nonneg (η s)])
  have key := trkCF_integral_bound (e := fun v => η v - η s) (f := f) hst hL
    (mul_nonneg hL (norm_nonneg _)) (hη.sub continuousOn_const) hfc
    (fun v hv => by rw [hrep v hv]; abel) hf'
  have hku : ‖η u - η s‖ ≤ L * ‖η s‖ * (t - s) * Real.exp (L * (t - s)) := key u hu
  have hexp : (t - s) * Real.exp (L * (t - s)) ≤ T * Real.exp (L * T) :=
    mul_le_mul (by linarith [hu.2]) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hL))
      (Real.exp_pos _).le (by linarith)
  have hnn : 0 ≤ L * ‖η s‖ := mul_nonneg hL (norm_nonneg _)
  have h2 : L * ‖η s‖ * ((t - s) * Real.exp (L * (t - s))) ≤ L * ‖η s‖ * (T * Real.exp (L * T)) :=
    mul_le_mul_of_nonneg_left hexp hnn
  have h4 : ‖η u - η s‖ ≤ L * ‖η s‖ * (T * Real.exp (L * T)) :=
    (hku.trans (le_of_eq (by ring))).trans h2
  have h3 : ‖η u‖ ≤ ‖η s‖ + ‖η u - η s‖ := by
    have h := norm_add_le (η u - η s) (η s)
    rw [sub_add_cancel] at h
    linarith
  calc ‖η u‖ ≤ ‖η s‖ + L * ‖η s‖ * (T * Real.exp (L * T)) := by linarith
    _ = (1 + L * T * Real.exp (L * T)) * ‖η s‖ := by ring

/-- Existence of solutions for an admissible family of order one, from any initial point. -/
theorem trkCF_exists_fam {k : ℕ} {ι : Type*} {F : ι → ℝ → V → V} (hF : trkCF_Fam k F)
    (hk : 1 ≤ k) (i : ι) {T s t : ℝ} (hsub : Icc s t ⊆ Icc 0 T) (hst : s ≤ t) (x : V) :
    ∃ γ : ℝ → V, trkCF_IsSol (F i) s t γ ∧ γ s = x := by
  obtain ⟨L, hL⟩ := trkCF_fam_lip hF hk
  have hL0 : 0 ≤ max L 0 := le_max_right _ _
  have hlip : ∀ r ∈ Icc (0 : ℝ) T, ∀ y y' : V, ‖F i r y - F i r y'‖ ≤ max L 0 * ‖y - y'‖ :=
    fun r _ y y' => (hL i r y y').trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hjoint : Continuous fun p : ℝ × V => F i p.1 p.2 :=
    trkCF_joint_of_lip (L := max L 0) (fun y => hF.cont i y) (fun r y y' => (hL i r y y').trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hF.cont i 0).continuousOn
  exact trkCF_exists (G := F i) (L := max L 0) (B := max B 0) hjoint.continuousOn
    hlip (fun r hr => (hB r hr).trans (le_max_left _ _)) hL0 (le_max_right _ _) hsub hst x

/-- Joint continuity of an admissible family of order one. -/
theorem trkCF_fam_joint {k : ℕ} {ι : Type*} {F : ι → ℝ → V → V} (hF : trkCF_Fam k F)
    (hk : 1 ≤ k) (i : ι) : Continuous fun p : ℝ × V => F i p.1 p.2 := by
  obtain ⟨L, hL⟩ := trkCF_fam_lip hF hk
  exact trkCF_joint_of_lip (L := max L 0) (fun y => hF.cont i y) (fun r y y' =>
    (hL i r y y').trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))

/-- Differentiability of the endpoint map of an admissible family of order at least two. -/
theorem trkCF_deriv_fam {k : ℕ} {ι : Type*} {F : ι → ℝ → V → V} (hF : trkCF_Fam k F)
    (hk : 2 ≤ k) (i : ι) {T s t : ℝ} (hsub : Icc s t ⊆ Icc 0 T) (hst : s ≤ t) {Φ : V → V}
    (hΦ : ∀ z, ∃ γ : ℝ → V, trkCF_IsSol (F i) s t γ ∧ γ s = z ∧ Φ z = γ t) (z : V) :
    ∃ Lz : V →L[ℝ] V, HasFDerivAt Φ Lz z ∧
      ∀ (γ η : ℝ → V) (h : V), trkCF_IsSol (F i) s t γ → γ s = z →
        trkCF_linSol (fun r y => fderiv ℝ (F i r) y) γ s t η h → Lz h = η t := by
  obtain ⟨M₁, hM₁⟩ := hF.bd 1 le_rfl (by omega)
  obtain ⟨M₂, hM₂⟩ := hF.bd 2 (by norm_num) hk
  have hd1 : ∀ r y, ‖fderiv ℝ (F i r) y‖ ≤ M₁ := fun r y => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hM₁ i r y
  have hdiff : ∀ r, Differentiable ℝ (F i r) := fun r => (hF.smooth i r).differentiable (by simp)
  have hlipAll : ∀ (r : ℝ) (y y' : V), ‖F i r y - F i r y'‖ ≤ max M₁ 0 * ‖y - y'‖ :=
    fun r y y' => (trkCF_lip_of_fderiv (hdiff r) (fun y => hd1 r y) y y').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hdlip : ∀ r, ∀ y y' : V, ‖fderiv ℝ (F i r) y - fderiv ℝ (F i r) y'‖ ≤ max M₂ 0 * ‖y - y'‖ :=
    fun r y y' => trkCF_fderiv_lip (M := max M₂ 0) (hF.smooth i r)
      (fun z => (hM₂ i r z).trans (le_max_left _ _)) y y'
  set K : ℝ := |M₁| + |M₂| with hKdef
  have hK1 : max M₁ 0 ≤ K := max_le (by linarith [le_abs_self M₁, abs_nonneg M₂])
    (by linarith [abs_nonneg M₁, abs_nonneg M₂])
  have hK2 : max M₂ 0 ≤ K := max_le (by linarith [le_abs_self M₂, abs_nonneg M₁])
    (by linarith [abs_nonneg M₁, abs_nonneg M₂])
  have hc : ContinuousOn (fun p : ℝ × V => F i p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (trkCF_joint_of_lip (L := max M₁ 0) (fun y => hF.cont i y)
      (fun r y y' => hlipAll r y y')).continuousOn
  have hDy : ∀ (r : ℝ) (y y' v : V), ‖fderiv ℝ (F i r) y v - fderiv ℝ (F i r) y' v‖ ≤
      K * ‖y - y'‖ * ‖v‖ := by
    intro r y y' v
    have h1 : ‖fderiv ℝ (F i r) y v - fderiv ℝ (F i r) y' v‖ ≤
        ‖fderiv ℝ (F i r) y - fderiv ℝ (F i r) y'‖ * ‖v‖ := by
      simpa using (fderiv ℝ (F i r) y - fderiv ℝ (F i r) y').le_opNorm v
    have h2 := hdlip r y y'
    calc ‖fderiv ℝ (F i r) y v - fderiv ℝ (F i r) y' v‖
        ≤ ‖fderiv ℝ (F i r) y - fderiv ℝ (F i r) y'‖ * ‖v‖ := h1
      _ ≤ (max M₂ 0 * ‖y - y'‖) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ K * ‖y - y'‖ * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)
  have hDv : ∀ (r : ℝ) (y v v' : V), ‖fderiv ℝ (F i r) y v - fderiv ℝ (F i r) y v'‖ ≤
      K * ‖v - v'‖ := by
    intro r y v v'
    rw [← map_sub]
    have h1 := (fderiv ℝ (F i r) y).le_opNorm (v - v')
    calc ‖fderiv ℝ (F i r) y (v - v')‖ ≤ ‖fderiv ℝ (F i r) y‖ * ‖v - v'‖ := h1
      _ ≤ K * ‖v - v'‖ := mul_le_mul_of_nonneg_right ((hd1 r y).trans (le_max_left _ _ |>.trans hK1))
          (norm_nonneg _)
  have hDc : ContinuousOn (fun q : ℝ × V × V => fderiv ℝ (F i q.1) q.2.1 q.2.2)
      (Icc 0 T ×ˢ univ ×ˢ univ) :=
    (trkCF_joint_applied (D := fun r y v => fderiv ℝ (F i r) y v) (K := K)
      (fun y v => trkCF_deriv_cont hF hk i y v) hDy hDv).continuousOn
  have hDn : ∀ r ∈ Icc (0 : ℝ) T, ∀ y : V, ‖fderiv ℝ (F i r) y‖ ≤ max M₁ 0 :=
    fun r _ y => (hd1 r y).trans (le_max_left _ _)
  have hDl : ∀ r ∈ Icc (0 : ℝ) T, ∀ y y' : V,
      ‖fderiv ℝ (F i r) y - fderiv ℝ (F i r) y'‖ ≤ max M₂ 0 * ‖y - y'‖ :=
    fun r _ y y' => hdlip r y y'
  have hd : ∀ r ∈ Icc (0 : ℝ) T, ∀ y : V, HasFDerivAt (F i r) (fderiv ℝ (F i r) y) y :=
    fun r _ y => ((hdiff r) y).hasFDerivAt
  obtain ⟨Lz, hLz, hprop⟩ := trkCF_hasFDerivAt (G := F i) (Dg := fun r y => fderiv ℝ (F i r) y)
    (T := T) (L := max M₁ 0) (K₂ := max M₂ 0) hc (fun r _ y y' => hlipAll r y y')
    (le_max_right _ _) hd hDc hDn hDl (le_max_right _ _) hsub hst hΦ z
  exact ⟨Lz, hLz, hprop⟩

/-- The induction predicate: for every admissible family of order `n + 1` on a finite-dimensional
space `V`, there is a constant such that every endpoint map is `C^n` with derivatives of orders
`1, …, n` bounded by it, uniformly in the index, the times and the point. -/
def trkCF_Good (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] : Prop :=
  ∀ (ι : Type) (F : ι → ℝ → V → V), trkCF_Fam (n + 1) F → ∀ T : ℝ, ∃ M : ℝ,
    ∀ (i : ι) (s t : ℝ) (Φ : V → V), 0 ≤ s → s ≤ t → t ≤ T →
      (∀ z, ∃ γ : ℝ → V, trkCF_IsSol (F i) s t γ ∧ γ s = z ∧ Φ z = γ t) →
      ContDiff ℝ (n : ℕ∞) Φ ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ z : V, ‖iteratedFDeriv ℝ j Φ z‖ ≤ M

/-- Base case: the endpoint map is Lipschitz, hence continuous. -/
theorem trkCF_good_zero (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] : trkCF_Good 0 V := by
  intro ι F hF T
  refine ⟨0, fun i s t Φ hs hst htT hΦ => ⟨?_, fun j hj1 hj2 z => absurd hj2 (by omega)⟩⟩
  obtain ⟨L, hL⟩ := trkCF_fam_lip hF (by norm_num)
  have hL' : ∀ (r : ℝ) (y y' : V), ‖F i r y - F i r y'‖ ≤ max L 0 * ‖y - y'‖ := fun r y y' =>
    (hL i r y y').trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hc : ContinuousOn (fun p : ℝ × V => F i p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (trkCF_fam_joint hF (by norm_num) i).continuousOn
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have hlipK : ∀ z z' : V, dist (Φ z) (Φ z') ≤
      Real.exp (max L 0 * (t - s)) * dist z z' := by
    intro z z'
    obtain ⟨γ, hγ, hγs, hΦγ⟩ := hΦ z
    obtain ⟨γ', hγ', hγs', hΦγ'⟩ := hΦ z'
    have h := trkCF_diff_le (G := F i) (T := T) (L := max L 0) hc
      (fun r _ y y' => hL' r y y') (le_max_right L 0) hsub hst hγ hγ' t ⟨hst, le_rfl⟩
    rw [hγs, hγs'] at h
    rw [dist_eq_norm, dist_eq_norm, hΦγ, hΦγ']
    rw [mul_comm]
    exact h
  exact contDiff_zero.2 (LipschitzWith.of_dist_le' hlipK).continuous

end VPFPChaos.Tracking.Core.Flow
