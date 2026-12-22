module

public import CoulombCutoff.Long.S5Paths.Group

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The group lemma at one fixed size and with one specified constant. -/
def PathsBootstrapGroupBound (C Cr : ℝ) (r : ℕ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
  ∀ G : Pos → Pos, Measurable G → (∀ y, G (-y) = -G y) →
  (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
  ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → ∀ X V b : Fin r → ℝ → Pos,
    (∀ i, IntervalIntegrable (b i) volume t₀ t₁) →
    (∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁)) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, X i t = X i t₀ + ∫ s in t₀..t, V i s) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) →
    ∀ i, ∀ t ∈ Set.Icc t₀ t₁,
      ‖V i t - V i t₀ - ∫ s in t₀..t, (r : ℝ)⁻¹ • ∑ j, b j s‖ ≤
        Cr * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) +
          ∫ s in t₀..t₁, ∑ j, ‖b j s - (r : ℝ)⁻¹ • ∑ k, b k s‖)

/-- Choose one group constant for all sizes bounded by the initial component bound. -/
theorem pathsBootstrap_group_uniform (hg : GroupMotionStatement) (C : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, 1 ≤ r → r ≤ m → PathsBootstrapGroupBound C K r := by
  classical
  have hex (r : ℕ) (hr : 1 ≤ r) : ∃ K, PathsBootstrapGroupBound C K r := hg C r hr
  choose L hL using hex
  let F (r : ℕ) := if hr : 1 ≤ r then max (L r hr) 0 else 0
  let K := ∑ r ∈ Finset.range (m+1), F r
  have hF (r : ℕ) : 0 ≤ F r := by dsimp [F]; split <;> positivity
  refine ⟨K, Finset.sum_nonneg (fun r _ => hF r), ?_⟩
  intro r hr hm N hN ε hε G hG hodd hb t₀ t₁ ht X V b hbi hXc hX hV i t hti
  have hk : L r hr ≤ K := by
    calc
      _ ≤ F r := by simp [F, hr]
      _ ≤ _ := Finset.single_le_sum (fun j _ => hF j) (Finset.mem_range.mpr (by omega))
  refine (hL r hr N hN ε hε G hG hodd hb t₀ t₁ ht X V b hbi hXc hX hV i t hti).trans ?_
  apply mul_le_mul_of_nonneg_right hk
  exact add_nonneg (Real.rpow_nonneg (by positivity) _)
    (intervalIntegral.integral_nonneg ht (fun s _ => Finset.sum_nonneg (fun j _ => norm_nonneg _)))

/-- The group estimate can be expressed relative to any common reference acceleration.
The deviation from the group mean costs at most twice the sum of deviations from it. -/
theorem pathsBootstrap_group_common {C K : ℝ} {r : ℕ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hg : PathsBootstrapGroupBound C K r)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (G : Pos → Pos) (hG : Measurable G) (hodd : ∀ y, G (-y) = -G y)
    (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ)))
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (X V b : Fin r → ℝ → Pos)
    (hbi : ∀ i, IntervalIntegrable (b i) volume t₀ t₁)
    (hXc : ∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁))
    (hX : ∀ i, ∀ t ∈ Set.Icc t₀ t₁, X i t = X i t₀ + ∫ s in t₀..t, V i s)
    (hV : ∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s))
    (u : ℝ → Pos) (hu : IntervalIntegrable u volume t₀ t₁)
    (i : Fin r) {t : ℝ} (hti : t ∈ Set.Icc t₀ t₁) :
    ‖V i t - V i t₀ - ∫ s in t₀..t, u s‖ ≤
      K * ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) +
        (2 * K + 1) * (∫ s in t₀..t₁, ∑ j, ‖b j s - u s‖) := by
  let mean (s : ℝ) := (r : ℝ)⁻¹ • ∑ j, b j s
  let D (s : ℝ) := ∑ j, ‖b j s - u s‖
  let V₁ (s : ℝ) := ∑ j, ‖b j s - mean s‖
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hmean : IntervalIntegrable mean volume t₀ t₁ := by
    convert (IntervalIntegrable.sum Finset.univ (fun j _ => hbi j)).smul ((r : ℝ)⁻¹) using 1
    ext s
    simp [mean, Finset.sum_apply]
  have hD : IntervalIntegrable D volume t₀ t₁ := by
    convert (IntervalIntegrable.sum Finset.univ (fun j _ => (hbi j |>.sub hu).norm)) using 1
    ext s
    simp [D, Finset.sum_apply]
  have hV₁ : IntervalIntegrable V₁ volume t₀ t₁ := by
    convert (IntervalIntegrable.sum Finset.univ (fun j _ => (hbi j |>.sub hmean).norm)) using 1
    ext s
    simp [V₁, Finset.sum_apply]
  have hD0 (s : ℝ) : 0 ≤ D s := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hpoint (s : ℝ) : ‖mean s - u s‖ ≤ (r : ℝ)⁻¹ * D s := by
    have hu' : (r : ℝ)⁻¹ • ∑ _j : Fin r, u s = u s := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    calc
      _ = ‖(r : ℝ)⁻¹ • ∑ j, (b j s - u s)‖ := by
        rw [Finset.sum_sub_distrib, smul_sub, hu']
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr0.le)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hr0.le)
  have hdeviation (s : ℝ) : V₁ s ≤ 2 * D s := by
    calc
      _ ≤ ∑ j : Fin r, (‖b j s - u s‖ + ‖mean s - u s‖) := by
        apply Finset.sum_le_sum
        intro j _
        have hh := norm_sub_le (b j s - u s) (mean s - u s)
        convert hh using 1
        congr 1
        abel
      _ = D s + (r : ℝ) * ‖mean s - u s‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ D s + (r : ℝ) * ((r : ℝ)⁻¹ * D s) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpoint s) hr0.le)
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]; ring
  have hmeanpoint (s : ℝ) : ‖mean s - u s‖ ≤ D s :=
    (hpoint s).trans (mul_le_of_le_one_left (hD0 s) (inv_le_one_of_one_le₀ hr1))
  have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ t₁ := by
    rw [Set.uIcc_of_le hti.1, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc le_rfl hti.2
  have hmeanInt : ‖(∫ s in t₀..t, mean s) - ∫ s in t₀..t, u s‖ ≤ ∫ s in t₀..t₁, D s := by
    rw [← intervalIntegral.integral_sub (hmean.mono_set hsub) (hu.mono_set hsub)]
    calc
      _ ≤ ∫ s in t₀..t, ‖mean s - u s‖ := intervalIntegral.norm_integral_le_integral_norm hti.1
      _ ≤ ∫ s in t₀..t, D s := intervalIntegral.integral_mono_on hti.1
        (((hmean.sub hu).norm).mono_set hsub) (hD.mono_set hsub) (fun s _ => hmeanpoint s)
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hti.1 hti.2
        (Filter.Eventually.of_forall hD0) hD
  have hdevInt : (∫ s in t₀..t₁, V₁ s) ≤ 2 * ∫ s in t₀..t₁, D s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht hV₁ (hD.const_mul _) (fun s _ => hdeviation s)
  have hboot := hg N hN ε hε G hG hodd hGb t₀ t₁ ht X V b hbi hXc hX hV i t hti
  change ‖V i t - V i t₀ - ∫ s in t₀..t, mean s‖ ≤
    K * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + ∫ s in t₀..t₁, V₁ s) at hboot
  calc
    _ = ‖(V i t - V i t₀ - ∫ s in t₀..t, mean s) +
        ((∫ s in t₀..t, mean s) - ∫ s in t₀..t, u s)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hboot hmeanInt
    _ ≤ K * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + 2 * ∫ s in t₀..t₁, D s) +
          ∫ s in t₀..t₁, D s := add_le_add (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl hdevInt) hK) le_rfl
    _ = _ := by ring

end CoulombCutoff
