module

public import CoulombCutoff.Long.S5Paths.Defs
public import CoulombCutoff.Long.S5Paths.GroupAux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# rev3 §5.1: the motion of a finite group (Lemma 13, `lem:group`, node B.5.1)

Realises Lemma 13 of rev3 (L1536-1547): let `G` be odd with `|G(y)| ≤ C(ε + |y|)⁻²` and consider
`r` particles interacting through `G/N` with additional integrable accelerations `b_i` on
`I = [t_0, t_1]`; with mean `b̄ = r⁻¹ ∑ b_i` there is `C_r`, depending only on `C` and `r`, such that
`max_i sup_{t∈I} |V_i(t) - V_i(t_0) - ∫_{t_0}^t b̄| ≤ C_r(η + ∫_I ∑_i |b_i - b̄| ds)`,
`η² = 1/(Nε)`.  (The lemma applies "even to particles trapped in the core".)

Lean form: trajectories `X_i, V_i : ℝ → ℝ³` satisfying the integral equations
`V_i(t) = V_i(t_0) + ∫_{t_0}^t ((1/N)∑_{j≠i} G(X_i - X_j) + b_i)`, `X_i(t) = X_i(t_0) + ∫ V_i`
(so no differentiability of `V` is assumed; `b_i` interval integrable).
Differs from the paper: `G` is assumed measurable (implicit in the integrals); `N ≥ 1` and
`ε > 0` are explicit; `r ≥ 1`; `C_r` is chosen after `C, r` and before `N, ε, G`, as printed
("depending only on `C` and `r`"); `X_i` continuous on `I` (implied by the integral equation).

Main declarations: `GroupMotionStatement`, `group_motion`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Lemma 13** (rev3 L1536-1547; B.5.1); see the module docstring. -/
def GroupMotionStatement : Prop :=
  ∀ C : ℝ, ∀ r : ℕ, 1 ≤ r → ∃ Cr : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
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

/-- **Mean-zero reduction** (rev3 L1549, "subtract the common acceleration `b̄`"; B.5.1,
sub-lemma of `group_motion`; risk L): `group_motion` follows from the same statement restricted to
`∑_i b_i = 0`.  Informal proof: replace `V_i` by `V_i - ∫_{t_0}^t b̄` and `b_i` by `b_i - b̄`; the
positions change by a common (time-dependent) translation `∫∫ b̄` that does not affect the
differences `X_i - X_j` in `G (X_i - X_j)`, the integral equations persist, and the right-hand side
`∫ ∑ |b_i - b̄|` is unchanged. -/
def GroupMotionMeanZeroStatement : Prop :=
  ∀ C : ℝ, ∀ r : ℕ, 1 ≤ r → ∃ Cr : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
  ∀ G : Pos → Pos, Measurable G → (∀ y, G (-y) = -G y) →
  (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
  ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → ∀ X V b : Fin r → ℝ → Pos,
    (∀ i, IntervalIntegrable (b i) volume t₀ t₁) → (∀ s, ∑ j, b j s = 0) →
    (∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁)) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, X i t = X i t₀ + ∫ s in t₀..t, V i s) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) →
    ∀ i, ∀ t ∈ Set.Icc t₀ t₁,
      ‖V i t - V i t₀‖ ≤
        Cr * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + ∫ s in t₀..t₁, ∑ j, ‖b j s‖)

/-- rev3 L1549 (B.5.1), risk L; see `GroupMotionMeanZeroStatement`. -/
theorem group_motion_of_mean_zero (h : GroupMotionMeanZeroStatement) : GroupMotionStatement := by
  intro C r hr
  obtain ⟨Cr, hCr⟩ := h C r hr
  refine ⟨Cr, ?_⟩
  intro N hN ε hε G hGm hGodd hGb t₀ t₁ ht X V b hbi hXc hX hV i t ht'
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsub : ∀ u ∈ Set.Icc t₀ t₁, Set.uIcc t₀ u ⊆ Set.uIcc t₀ t₁ := by
    intro u hu
    rw [Set.uIcc_of_le ht, Set.uIcc_of_le hu.1]
    exact Set.Icc_subset_Icc le_rfl hu.2
  have hI : ∀ f : ℝ → Pos, IntervalIntegrable f volume t₀ t₁ →
      IntegrableOn f (Set.uIcc t₀ t₁) := fun f hf => by
    rw [Set.uIcc_of_le ht]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 hf
  set bb : ℝ → Pos := fun s => (r : ℝ)⁻¹ • ∑ k, b k s with hbb
  have hbbi : IntervalIntegrable bb volume t₀ t₁ := by
    convert (IntervalIntegrable.sum Finset.univ (fun k _ => hbi k)).smul ((r : ℝ)⁻¹) using 1
    ext s; simp [hbb]
  set B : ℝ → Pos := fun s => ∫ u in t₀..s, bb u with hB
  have hBc : ContinuousOn B (Set.uIcc t₀ t₁) :=
    intervalIntegral.continuousOn_primitive_interval (hI _ hbbi)
  set A : ℝ → Pos := fun s => ∫ u in t₀..s, B u with hA
  have hAc : ContinuousOn A (Set.uIcc t₀ t₁) :=
    intervalIntegral.continuousOn_primitive_interval (hI _ (hBc.intervalIntegrable))
  -- the interaction term is interval integrable
  set gf : Fin r → ℝ → Pos := fun i s =>
    (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) with hgf
  have hgi : ∀ i, IntervalIntegrable (gf i) volume t₀ t₁ := by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hcont : ∀ j, ContinuousOn (X j) (Set.Ioc t₀ t₁) := fun j =>
      (hXc j).mono (Set.Ioc_subset_Icc_self)
    have hmeas : AEStronglyMeasurable (gf i) (volume.restrict (Set.Ioc t₀ t₁)) := by
      have hsum : AEMeasurable (fun s => ∑ j ∈ Finset.univ.erase i, G (X i s - X j s))
          (volume.restrict (Set.Ioc t₀ t₁)) := by
       have : (fun s => ∑ j ∈ Finset.univ.erase i, G (X i s - X j s)) =
          ∑ j ∈ Finset.univ.erase i, (G ∘ fun s => X i s - X j s) := by
         ext s; simp
       rw [this]
       refine Finset.aemeasurable_sum _ (fun j _ => ?_)
       refine hGm.comp_aemeasurable ?_
       exact ((hcont i).aestronglyMeasurable measurableSet_Ioc).aemeasurable.sub
         ((hcont j).aestronglyMeasurable measurableSet_Ioc).aemeasurable
      exact (hsum.const_smul (N : ℝ)⁻¹).aestronglyMeasurable
    have hbd : ∀ s, ‖gf i s‖ ≤ (N : ℝ)⁻¹ * (r * (|C| * ε ^ (-(2 : ℝ)))) := by
      intro s
      rw [hgf]
      simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hN0).le
      refine (norm_sum_le _ _).trans ?_
      have : ∀ j ∈ Finset.univ.erase i, ‖G (X i s - X j s)‖ ≤ |C| * ε ^ (-(2 : ℝ)) := by
        intro j _
        refine (hGb _).trans ?_
        refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Real.rpow_le_rpow_of_nonpos hε (by linarith [norm_nonneg (X i s - X j s)]) (by norm_num)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have : ((Finset.univ.erase i).card : ℝ) ≤ r := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact Integrable.mono' (g := fun _ => (N : ℝ)⁻¹ * (r * (|C| * ε ^ (-(2 : ℝ)))))
      (integrable_const _) hmeas (Filter.Eventually.of_forall hbd)
  have hVi : ∀ i, ∀ u ∈ Set.Icc t₀ t₁, V i u = V i t₀ + ∫ s in t₀..u, (gf i s + b i s) := hV
  have hVc : ∀ i, ContinuousOn (V i) (Set.uIcc t₀ t₁) := by
    intro i
    rw [Set.uIcc_of_le ht]
    have h1 : ContinuousOn (fun u => V i t₀ + ∫ s in t₀..u, (gf i s + b i s)) (Set.uIcc t₀ t₁) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval
        (hI _ ((hgi i).add (hbi i))))
    rw [Set.uIcc_of_le ht] at h1
    exact h1.congr (fun u hu => hVi i u hu)
  -- the shifted variables
  have key := hCr N hN ε hε G hGm hGodd hGb t₀ t₁ ht (fun i s => X i s - A s) (fun i s => V i s - B s)
    (fun i s => b i s - bb s) (fun i => (hbi i).sub hbbi) ?_ ?_ ?_ ?_ i t ht'
  · have hB0 : B t₀ = 0 := by simp [hB]
    have e : V i t - V i t₀ - ∫ s in t₀..t, bb s = (V i t - B t) - (V i t₀ - B t₀) := by
      rw [hB0]; simp only [hB, sub_zero]; abel
    rw [e]
    exact key
  · intro s
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hbb]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hr0, one_smul, sub_self]
  · intro j
    exact (hXc j).sub (hAc.mono (by rw [Set.uIcc_of_le ht]))
  · intro j u hu
    have hA0 : A t₀ = 0 := by simp [hA]
    have h1 : IntervalIntegrable (V j) volume t₀ u :=
      ((hVc j).mono (hsub u hu)).intervalIntegrable
    have h2 : IntervalIntegrable B volume t₀ u := (hBc.mono (hsub u hu)).intervalIntegrable
    have : (∫ s in t₀..u, (V j s - B s)) = (∫ s in t₀..u, V j s) - A u := by
      rw [intervalIntegral.integral_sub h1 h2]
    show X j u - A u = (X j t₀ - A t₀) + ∫ s in t₀..u, (V j s - B s)
    rw [this, hA0, hX j u hu]
    abel
  · intro j u hu
    have hB0 : B t₀ = 0 := by simp [hB]
    have h1 : IntervalIntegrable (fun s => gf j s + b j s) volume t₀ u :=
      ((hgi j).add (hbi j)).mono_set (hsub u hu)
    have h2 : IntervalIntegrable bb volume t₀ u := hbbi.mono_set (hsub u hu)
    have hcongr : (∫ s in t₀..u, ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase j,
          G ((X j s - A s) - (X k s - A s)) + (b j s - bb s))) =
        ∫ s in t₀..u, ((gf j s + b j s) - bb s) := by
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      simp only [sub_sub_sub_cancel_right, hgf]
      abel
    show V j u - B u = (V j t₀ - B t₀) + ∫ s in t₀..u, ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase j,
          G ((X j s - A s) - (X k s - A s)) + (b j s - bb s))
    rw [hcongr, intervalIntegral.integral_sub h1 h2, hB0, hVi j u hu]
    simp only [hB]
    abel

/-- **Pair impulse** (rev3 L1560-1563, "the projection of a relative position ... has derivative at
least `AB/2`"; B.5.1, sub-lemma of `group_motion`; risk M): if the relative position `y` of two
particles has `HasDerivAt y (v s) s` and its projection on a unit vector `e` has derivative
`⟪v, e⟫ ≥ w/2 > 0` on `[t_0, t_1]`, then `∫ |G(y)| ≤ 4C/(w ε)` for `|G| ≤ C (ε + |·|)^{-2}`
(so the impulse `N⁻¹ ∫|G(y)|` is `≤ 4 C η²/w`).  Informal proof: substitute `u = ⟪y(s), e⟫`
(strictly increasing, `du ≥ (w/2) ds`), `|y| ≥ |u|`, and `∫_ℝ (ε + |u|)^{-2} du = 2/ε`. -/
def GroupPairImpulseStatement : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∀ G : Pos → Pos, (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
  ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → ∀ y v : ℝ → Pos, ∀ e : Pos, ‖e‖ = 1 → ∀ w : ℝ, 0 < w →
    (∀ s ∈ Set.Icc t₀ t₁, HasDerivAt y (v s) s) → (∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (v s) e) →
    ∫ s in t₀..t₁, ‖G (y s)‖ ≤ 4 * C / (w * ε)

/-- rev3 L1560-1563 (B.5.1), risk M; see `GroupPairImpulseStatement`. -/
theorem group_pair_impulse : GroupPairImpulseStatement :=
  fun _ _ hε _ hG _ _ ht _ _ _ he _ hw hy hsp => group_pair_impulse_aux hε hG ht he hw hy hsp

/-- **Mean-zero case of Lemma 13** (rev3 L1549-1563; B.5.1; risk H).  Route: induction on `r`,
projection on the relative velocity, using `group_pair_impulse` (impulse between two separating
components).  Informal proof: for `r ≥ 2` and `B = η + ∫ ∑|b_i|` (mean-zero case), fix `A` large;
before the first time the velocity diameter reaches `r A B` every velocity is within `r A B` of the
(constant) mean; at that time connect velocities within `A B` (graph on `r` labels, disconnected),
stop when the total absolute impulse between components reaches `B`; the components have external
accelerations of `L¹` norm `≤ 6B` after centring, so the induction hypothesis (for `r' < r`, constant
`C'_r` independent of `A`) bounds later velocity changes of each component by `C'_r B`; for
`A > 4 C'_r` the relative positions of components separate with projection derivative `≥ AB/2`,
`group_pair_impulse` bounds each pair's impulse by `4C η²/(A B) ≤ B/(2 r²)` for `A` large (using
`η² ≤ B²`... i.e. `η ≤ B`), which excludes the stop; hence the diameter stays `< r A B` and each
`|V_i - V_i(t_0)| ≤ r A B`.  Lean: `group_mean_zero_all` (`GroupAux`), strong induction; the
bootstrap after the split is the leaf `group_split_bootstrap`. -/
theorem group_motion_mean_zero : GroupMotionMeanZeroStatement :=
  fun C r hr => group_mean_zero_all C r hr

/-- rev3 Lemma 13 (`lem:group`, L1536-1547; B.5.1): `group_motion_of_mean_zero` and
`group_motion_mean_zero`. -/
theorem group_motion : GroupMotionStatement :=
  group_motion_of_mean_zero group_motion_mean_zero

end CoulombCutoff
