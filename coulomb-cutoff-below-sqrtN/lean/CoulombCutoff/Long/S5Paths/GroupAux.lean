module

public import CoulombCutoff.Long.S5Paths.ImpulseAux
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice

/-!
# Helpers for rev3 Lemma 13 (`lem:group`, L1536-1563; node B.5.1)

Decomposition of the mean-zero case of Lemma 13 (`group_motion_mean_zero`) by strong induction on
the number `r` of particles, following rev3 L1549-1563:

* `group_pair_impulse_aux`: the pair impulse bound `∫ |G(y)| ≤ 4C/(w ε)` along a sustained
  approach (proved, via `ImpulseAux`);
* `GroupMotionAt C r Cr`, `GroupMotionMeanZeroAt C r Cr`: the bodies of `GroupMotionStatement`,
  `GroupMotionMeanZeroStatement` at fixed `C, r` and constant `Cr`;
* `group_motion_at_of_mean_zero_at` (proved): the mean-zero reduction at fixed `r`;
* `group_mean_zero_one` (proved): `r = 1`;
* `group_sum_velocity_const` (proved): the total velocity is conserved (`G` odd, `∑ b_i = 0`);
* `group_diam_bound` (proved): velocity diameter `≤ D` at two times bounds the change by `2D`;
* `group_first_hit` (proved): the first time the velocity diameter reaches `D` (intermediate value);
* `group_rebase` (proved): the integral equations restart at an intermediate time;
* `velocity_gap_split` (proved): a velocity difference `≥ r a` forces a proper cut `S` with all
  cross differences `> a` (projection and pigeonhole);
* `groupMotionAt_mono`, `group_IH_uniform` (proved): one constant `C_m` for all sizes `r' < r`;
* `group_part_motion` (proved): Lemma 13 applied to a part `P` (reindexed by `Fin |P|`) with the
  cross forces moved into the external accelerations;
* `group_cross_pair_impulse`, `group_gap_cross_small` (proved): the cross impulse is `≤ B/4` while
  the velocities move by `O(B)`;
* `group_split_bootstrap_of_gap` (proved): after such a cut at threshold `A B` the induction
  hypothesis and the pair impulse bound give later velocity changes `O(B)` (continuity of the
  cross impulse and the intermediate value theorem);
* `group_split_bootstrap` (proved from the two previous items);
* `group_mean_zero_step`, `group_mean_zero_all` (proved from the above).

Differs from the paper: the bootstrap is stated for any `B_d ≥ η + ∫ ∑ |b_i|` and from an arbitrary
start `τ` (the first time the diameter reaches `r A B`, or `t₀`); the parts are the cut `S` and its
complement (not the components of the velocity graph), `K = 5 C_m + 2`,
`A = 4K + 16 |C| r² + 1`.

Main declarations: `GroupMotionAt`, `GroupMotionMeanZeroAt`, `group_split_bootstrap_of_gap`,
`group_mean_zero_all`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- **Pair impulse** (rev3 L1560-1563): if `y' = v` and `⟨v, e⟩ ≥ w/2 > 0` on `[t₀, t₁]`
(`‖e‖ = 1`) and `‖G‖ ≤ C (ε + |·|)⁻²`, then `∫ ‖G(y)‖ ≤ 4C/(w ε)`. -/
theorem group_pair_impulse_aux {C ε : ℝ} (hε : 0 < ε) {G : Pos → Pos}
    (hG : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {y v : ℝ → Pos}
    {e : Pos} (he : ‖e‖ = 1) {w : ℝ} (hw : 0 < w)
    (hy : ∀ s ∈ Icc t₀ t₁, HasDerivAt y (v s) s)
    (hsp : ∀ s ∈ Icc t₀ t₁, w / 2 ≤ inner ℝ (v s) e) :
    ∫ s in t₀..t₁, ‖G (y s)‖ ≤ 4 * C / (w * ε) := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg (G 0)).trans (hG 0)
    have hpos : 0 < (ε + ‖(0 : Pos)‖) ^ (-(2 : ℝ)) :=
      Real.rpow_pos_of_pos (by simpa using hε) _
    exact (mul_nonneg_iff_of_pos_right hpos).1 h
  refine (integral_le_of_le_proj (F := fun s => ‖G (y s)‖) (p := fun t => inner ℝ (y t) e)
    (K := C) (δ := ε) hC hε hw ht (fun s hs => proj_hasDerivAt (hy s hs)) hsp
    (fun s _ => ?_)).trans (le_of_eq (by ring))
  exact (hG _).trans (mul_le_mul_of_nonneg_left (inv_sq_norm_le_proj he hε le_rfl) hC)

/-- Lemma 13 (`GroupMotionStatement`) at fixed `C`, `r` and constant `Cr`. -/
def GroupMotionAt (C : ℝ) (r : ℕ) (Cr : ℝ) : Prop :=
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

/-- The mean-zero case of Lemma 13 (`GroupMotionMeanZeroStatement`) at fixed `C`, `r`, `Cr`. -/
def GroupMotionMeanZeroAt (C : ℝ) (r : ℕ) (Cr : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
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

/-- The interaction term `N⁻¹ ∑_{j ≠ i} G(X_i - X_j)` is interval integrable (bounded by
`N⁻¹ r |C| ε⁻²`, measurable as `G` is measurable and the `X_j` continuous). -/
theorem group_interaction_intervalIntegrable {r N : ℕ} (hN : 1 ≤ N) {C ε : ℝ} (hε : 0 < ε)
    {G : Pos → Pos} (hGm : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ)))
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {X : Fin r → ℝ → Pos}
    (hXc : ∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁)) (i : Fin r) :
    IntervalIntegrable (fun s => (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s))
      volume t₀ t₁ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hcont : ∀ j, ContinuousOn (X j) (Set.Ioc t₀ t₁) := fun j =>
    (hXc j).mono (Set.Ioc_subset_Icc_self)
  have hmeas : AEStronglyMeasurable
      (fun s => (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s))
      (volume.restrict (Set.Ioc t₀ t₁)) := by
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
  have hbd : ∀ s, ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s)‖ ≤
      (N : ℝ)⁻¹ * (r * (|C| * ε ^ (-(2 : ℝ)))) := by
    intro s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hN0).le
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ.erase i, ‖G (X i s - X j s)‖ ≤ |C| * ε ^ (-(2 : ℝ)) := by
      intro j _
      refine (hGb _).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos hε (by linarith [norm_nonneg (X i s - X j s)])
        (by norm_num)
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((Finset.univ.erase i).card : ℝ) ≤ r := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    exact mul_le_mul_of_nonneg_right this (by positivity)
  exact Integrable.mono' (g := fun _ => (N : ℝ)⁻¹ * (r * (|C| * ε ^ (-(2 : ℝ)))))
    (integrable_const _) hmeas (Filter.Eventually.of_forall hbd)

/-- **Mean-zero reduction at fixed `r`** (rev3 L1549; the argument of `group_motion_of_mean_zero`
in `Group.lean` at fixed `C`, `r`, `Cr`): subtract the common acceleration `b̄`. -/
theorem group_motion_at_of_mean_zero_at {C : ℝ} {r : ℕ} (hr : 1 ≤ r) {Cr : ℝ}
    (hCr : GroupMotionMeanZeroAt C r Cr) : GroupMotionAt C r Cr := by
  intro N hN ε hε G hGm hGodd hGb t₀ t₁ ht X V b hbi hXc hX hV i t ht'
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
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
  set gf : Fin r → ℝ → Pos := fun i s =>
    (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) with hgf
  have hgi : ∀ i, IntervalIntegrable (gf i) volume t₀ t₁ :=
    group_interaction_intervalIntegrable hN hε hGm hGb ht hXc
  have hVi : ∀ i, ∀ u ∈ Set.Icc t₀ t₁, V i u = V i t₀ + ∫ s in t₀..u, (gf i s + b i s) := hV
  have hVc : ∀ i, ContinuousOn (V i) (Set.uIcc t₀ t₁) := by
    intro i
    rw [Set.uIcc_of_le ht]
    have h1 : ContinuousOn (fun u => V i t₀ + ∫ s in t₀..u, (gf i s + b i s)) (Set.uIcc t₀ t₁) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval
        (hI _ ((hgi i).add (hbi i))))
    rw [Set.uIcc_of_le ht] at h1
    exact h1.congr (fun u hu => hVi i u hu)
  have key := hCr N hN ε hε G hGm hGodd hGb t₀ t₁ ht (fun i s => X i s - A s)
    (fun i s => V i s - B s) (fun i s => b i s - bb s) (fun i => (hbi i).sub hbbi) ?_ ?_ ?_ ?_ i t ht'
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

/-- **One particle** (rev3 L1549): for `r = 1` the mean-zero external acceleration vanishes and
there is no interaction, so `V` is constant (`C_1 = 0`). -/
theorem group_mean_zero_one (C : ℝ) : GroupMotionMeanZeroAt C 1 0 := by
  intro N hN ε hε G hGm hGodd hGb t₀ t₁ ht X V b hbi hb0 hXc hX hV i t ht'
  have hi : ∀ j : Fin 1, j = i := fun j => Subsingleton.elim j i
  have hbz : ∀ s, b i s = 0 := fun s => by
    have := hb0 s
    rwa [Fin.sum_univ_one, hi 0] at this
  have her : Finset.univ.erase i = ∅ := by
    ext j; simp [hi j]
  rw [hV i t ht', her]
  simp [hbz]

/-- `∑_i ∑_{j ≠ i} G(x_i - x_j) = 0` for odd `G` (pairwise cancellation). -/
theorem sum_erase_odd_eq_zero {r : ℕ} {G : Pos → Pos} (hGodd : ∀ y, G (-y) = -G y)
    (x : Fin r → Pos) : ∑ i, ∑ j ∈ Finset.univ.erase i, G (x i - x j) = 0 := by
  have h2 : ∀ v : Pos, v = -v → v = 0 := fun v hv => by
    have : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 2 [hv]; exact add_neg_cancel v
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have hG0 : G 0 = 0 := h2 _ (by simpa using hGodd 0)
  set T := ∑ i, ∑ j, G (x i - x j) with hT
  have hTT : T = -T := by
    calc T = ∑ j, ∑ i, G (x i - x j) := Finset.sum_comm
      _ = ∑ j, ∑ i, -G (x j - x i) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          rw [← hGodd, neg_sub]
      _ = -T := by simp [hT, Finset.sum_neg_distrib]
  have hT0 : T = 0 := h2 T hTT
  calc ∑ i, ∑ j ∈ Finset.univ.erase i, G (x i - x j)
      = ∑ i, (∑ j, G (x i - x j) - G (x i - x i)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_erase_eq_sub (Finset.mem_univ i))
    _ = 0 := by simp [hG0, ← hT, hT0]

/-- **Conservation of the total velocity** (rev3 L1549, mean-zero case): `G` odd and `∑ b_i = 0`
give `∑_i V_i(t) = ∑_i V_i(t₀)` on `[t₀, t₁]`. -/
theorem group_sum_velocity_const {r N : ℕ} (hN : 1 ≤ N) {C ε : ℝ} (hε : 0 < ε) {G : Pos → Pos}
    (hGm : Measurable G) (hGodd : ∀ y, G (-y) = -G y)
    (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {X V b : Fin r → ℝ → Pos} (hbi : ∀ i, IntervalIntegrable (b i) volume t₀ t₁)
    (hb0 : ∀ s, ∑ j, b j s = 0) (hXc : ∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁))
    (hV : ∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) :
    ∀ t ∈ Set.Icc t₀ t₁, ∑ i, V i t = ∑ i, V i t₀ := by
  intro t ht'
  have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ t₁ := by
    rw [Set.uIcc_of_le ht, Set.uIcc_of_le ht'.1]
    exact Set.Icc_subset_Icc le_rfl ht'.2
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin r)), IntervalIntegrable
      (fun s => (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s) volume t₀ t :=
    fun i _ => ((group_interaction_intervalIntegrable hN hε hGm hGb ht hXc i).add
      (hbi i)).mono_set hsub
  have hzero : ∀ s, ∑ i, ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s) = 0 := by
    intro s
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_erase_odd_eq_zero hGodd (fun j => X j s),
      hb0 s, smul_zero, add_zero]
  calc ∑ i, V i t = ∑ i, (V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) :=
        Finset.sum_congr rfl (fun i _ => hV i t ht')
    _ = ∑ i, V i t₀ + ∫ s in t₀..t, ∑ i,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s) := by
        rw [Finset.sum_add_distrib, intervalIntegral.integral_finsetSum hint]
    _ = ∑ i, V i t₀ := by simp only [hzero, intervalIntegral.integral_zero, add_zero]

/-- **Diameter bound** (rev3 L1555-1556, "every velocity is within `r A B` of the mean"): if the
total velocity is the same at `t₀` and `t` and all velocity differences are `≤ D` at both times,
then `|V_i(t) - V_i(t₀)| ≤ 2D`. -/
theorem group_diam_bound {r : ℕ} (hr : 1 ≤ r) {V : Fin r → ℝ → Pos} {t₀ t D : ℝ}
    (hsum : ∑ i, V i t = ∑ i, V i t₀) (h0 : ∀ i j, ‖V i t₀ - V j t₀‖ ≤ D)
    (h1 : ∀ i j, ‖V i t - V j t‖ ≤ D) (i : Fin r) : ‖V i t - V i t₀‖ ≤ 2 * D := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hdev : ∀ u, (r : ℝ) • V i u - ∑ j, V j u = ∑ j, (V i u - V j u) := fun u => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hbd : ∀ u, (∀ i j, ‖V i u - V j u‖ ≤ D) → ‖(r : ℝ) • V i u - ∑ j, V j u‖ ≤ r * D :=
    fun u hu => by
      rw [hdev]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun j _ => hu i j)).trans ?_
      simp
  have e : (r : ℝ) • (V i t - V i t₀) =
      ((r : ℝ) • V i t - ∑ j, V j t) - ((r : ℝ) • V i t₀ - ∑ j, V j t₀) := by
    rw [hsum, smul_sub]; abel
  have hn : (r : ℝ) * ‖V i t - V i t₀‖ ≤ r * D + r * D := by
    have := norm_sub_le ((r : ℝ) • V i t - ∑ j, V j t) ((r : ℝ) • V i t₀ - ∑ j, V j t₀)
    rw [← e, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at this
    exact this.trans (add_le_add (hbd t h1) (hbd t₀ h0))
  nlinarith

/-- **First time the velocity diameter reaches `D`** (rev3 L1556-1557, intermediate value
theorem): if all differences are `≤ D` at `t₀` and some difference is `≥ D` at `t`, there is
`τ ∈ [t₀, t]` where all differences are `≤ D` and some difference is `≥ D`. -/
theorem group_first_hit {r : ℕ} (hr : 1 ≤ r) {V : Fin r → ℝ → Pos} {t₀ t D : ℝ} (ht : t₀ ≤ t)
    (hVc : ∀ i, ContinuousOn (V i) (Icc t₀ t)) (h0 : ∀ i j, ‖V i t₀ - V j t₀‖ ≤ D)
    (h1 : ∃ i j, D ≤ ‖V i t - V j t‖) :
    ∃ τ ∈ Icc t₀ t, (∀ i j, ‖V i τ - V j τ‖ ≤ D) ∧ ∃ i j, D ≤ ‖V i τ - V j τ‖ := by
  have hne : (Finset.univ : Finset (Fin r × Fin r)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  set d : ℝ → ℝ := fun s =>
    Finset.univ.sup' hne (fun p : Fin r × Fin r => ‖V p.1 s - V p.2 s‖) with hd
  have hdc : ContinuousOn d (Icc t₀ t) :=
    ContinuousOn.finset_sup'_apply hne (fun p _ => ((hVc p.1).sub (hVc p.2)).norm)
  have hd0 : d t₀ ≤ D := Finset.sup'_le hne _ (fun p _ => h0 p.1 p.2)
  have hd1 : D ≤ d t := by
    obtain ⟨i, j, h⟩ := h1
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (i, j)) h
  obtain ⟨τ, hτ, hτD⟩ := intermediate_value_Icc ht hdc ⟨hd0, hd1⟩
  refine ⟨τ, hτ, fun i j => ?_, ?_⟩
  · rw [← hτD]
    exact Finset.le_sup' (fun p : Fin r × Fin r => ‖V p.1 τ - V p.2 τ‖) (Finset.mem_univ (i, j))
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' hne
      (fun p : Fin r × Fin r => ‖V p.1 τ - V p.2 τ‖)
    refine ⟨p.1, p.2, ?_⟩
    have : d τ = ‖V p.1 τ - V p.2 τ‖ := hp
    rw [← this, hτD]

/-- **Restart at an intermediate time**: the hypotheses of Lemma 13 on `[t₀, t₁]` give those on
`[τ, t₁]` for `τ ∈ [t₀, t₁]` (difference of the integral equations at `t` and at `τ`). -/
theorem group_rebase {r N : ℕ} (hN : 1 ≤ N) {C ε : ℝ} (hε : 0 < ε) {G : Pos → Pos}
    (hGm : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) {t₀ t₁ τ : ℝ}
    (ht : t₀ ≤ t₁) (hτ : τ ∈ Icc t₀ t₁) {X V b : Fin r → ℝ → Pos}
    (hbi : ∀ i, IntervalIntegrable (b i) volume t₀ t₁)
    (hXc : ∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁))
    (hX : ∀ i, ∀ t ∈ Set.Icc t₀ t₁, X i t = X i t₀ + ∫ s in t₀..t, V i s)
    (hV : ∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) :
    (∀ i, IntervalIntegrable (b i) volume τ t₁) ∧ (∀ i, ContinuousOn (X i) (Set.Icc τ t₁)) ∧
    (∀ i, ∀ t ∈ Set.Icc τ t₁, X i t = X i τ + ∫ s in τ..t, V i s) ∧
    (∀ i, ∀ t ∈ Set.Icc τ t₁, V i t = V i τ + ∫ s in τ..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) ∧
    (∀ i, ContinuousOn (V i) (Set.Icc t₀ t₁)) := by
  have hsub : ∀ u ∈ Set.Icc t₀ t₁, Set.uIcc t₀ u ⊆ Set.uIcc t₀ t₁ := by
    intro u hu
    rw [Set.uIcc_of_le ht, Set.uIcc_of_le hu.1]
    exact Set.Icc_subset_Icc le_rfl hu.2
  have hsubτ : Set.uIcc τ t₁ ⊆ Set.uIcc t₀ t₁ := by
    rw [Set.uIcc_of_le ht, Set.uIcc_of_le hτ.2]
    exact Set.Icc_subset_Icc hτ.1 le_rfl
  have hF : ∀ i, IntervalIntegrable
      (fun s => (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s) volume t₀ t₁ :=
    fun i => (group_interaction_intervalIntegrable hN hε hGm hGb ht hXc i).add (hbi i)
  have hVc : ∀ i, ContinuousOn (V i) (Set.Icc t₀ t₁) := by
    intro i
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (hF i) |>.mono_set
        (by rw [Set.uIcc_of_le ht]))
    rw [Set.uIcc_of_le ht] at h1
    exact (continuousOn_const.add h1).congr (fun u hu => hV i u hu)
  have hmem : ∀ u ∈ Set.Icc τ t₁, u ∈ Set.Icc t₀ t₁ := fun u hu => ⟨hτ.1.trans hu.1, hu.2⟩
  refine ⟨fun i => (hbi i).mono_set hsubτ, fun i => (hXc i).mono (fun u hu => hmem u hu),
    fun i t ht' => ?_, fun i t ht' => ?_, hVc⟩
  · have hVi : IntervalIntegrable (V i) volume t₀ t₁ := (hVc i).intervalIntegrable_of_Icc ht
    have e := intervalIntegral.integral_interval_sub_left (hVi.mono_set (hsub t (hmem t ht')))
      (hVi.mono_set (hsub τ hτ))
    rw [hX i t (hmem t ht'), hX i τ hτ, ← e]
    abel
  · have e := intervalIntegral.integral_interval_sub_left ((hF i).mono_set (hsub t (hmem t ht')))
      ((hF i).mono_set (hsub τ hτ))
    rw [hV i t (hmem t ht'), hV i τ hτ, ← e]
    abel

/-- **A velocity gap** (rev3 L1556-1557, "connect velocities within `A B`; the graph is
disconnected"): if `|v_{i₀} - v_{j₀}| ≥ r a` (`a > 0`) there is a set `S ∋ i₀` with `j₀ ∉ S` and
`|v_i - v_j| > a` for `i ∈ S`, `j ∉ S`.  Proof: project on `u = (v_{j₀} - v_{i₀})/|v_{j₀} - v_{i₀}|`;
the at most `r - 2` other projections miss one of the `r - 1` intervals `(m a, (m+1) a]`,
`m < r - 1` (pigeonhole); cut there. -/
theorem velocity_gap_split {r : ℕ} (v : Fin r → Pos) {a : ℝ} (ha : 0 < a) {i₀ j₀ : Fin r}
    (h : (r : ℝ) * a ≤ ‖v i₀ - v j₀‖) :
    ∃ S : Finset (Fin r), i₀ ∈ S ∧ j₀ ∉ S ∧ ∀ i ∈ S, ∀ j ∉ S, a < ‖v i - v j‖ := by
  classical
  have hr0 : (0 : ℝ) < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; exact i₀.elim0
    · exact_mod_cast h0
  set d := v j₀ - v i₀ with hd
  have hdn : ‖d‖ = ‖v i₀ - v j₀‖ := by rw [hd, norm_sub_rev]
  have hra : 0 < (r : ℝ) * a := mul_pos hr0 ha
  have hd0 : 0 < ‖d‖ := by rw [hdn]; linarith
  have hij : i₀ ≠ j₀ := by
    intro e; rw [e, sub_self, norm_zero] at h; linarith
  have hr2 : 2 ≤ r := by
    have := Finset.card_le_univ ({i₀, j₀} : Finset (Fin r))
    rwa [Finset.card_pair hij, Fintype.card_fin] at this
  set u : Pos := ‖d‖⁻¹ • d with hu
  have hu1 : ‖u‖ = 1 := by rw [hu]; exact norm_smul_inv_norm (norm_pos_iff.1 hd0)
  set p : Fin r → ℝ := fun k => inner ℝ (v k - v i₀) u with hp
  have hpi : p i₀ = 0 := by simp [hp]
  have hpj : p j₀ = ‖d‖ := by
    simp only [hp, ← hd, hu, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hpd : ∀ k l, |p l - p k| ≤ ‖v l - v k‖ := fun k l => by
    have : p l - p k = inner ℝ (v l - v k) u := by
      simp only [hp, ← inner_sub_left]; congr 1; abel
    rw [this]; exact abs_inner_unit_le hu1
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set T := Finset.univ.filter (fun k => 0 < p k ∧ p k ≤ ((r : ℝ) - 1) * a) with hT
  have hTsub : T ⊆ (Finset.univ.erase i₀).erase j₀ := by
    intro k hk
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hkj => ?_, fun hki => ?_⟩
    · subst hkj; rw [hpj] at hk; nlinarith [hk.2]
    · subst hki; rw [hpi] at hk; exact lt_irrefl _ hk.1
  have hTcard : T.card < r - 1 := by
    have h1 := Finset.card_le_card hTsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    omega
  set f : Fin r → ℕ := fun k => ⌈p k / a⌉₊ - 1 with hf
  have himg : (T.image f).card < (Finset.range (r - 1)).card := by
    rw [Finset.card_range]; exact (Finset.card_image_le).trans_lt hTcard
  obtain ⟨m, hm, hmT⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  rw [Finset.mem_range] at hm
  have hm1 : (m : ℝ) + 1 ≤ (r : ℝ) - 1 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ r - 1)
    rw [hr1] at this; push_cast at this; exact this
  refine ⟨Finset.univ.filter (fun k => p k ≤ m * a), ?_, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpi]; positivity
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpj, not_le]
    nlinarith
  · intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hj
    have hpj' : ((m : ℝ) + 1) * a < p j := by
      by_contra hcon
      push Not at hcon
      have hjT : j ∈ T := by
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨lt_of_le_of_lt (by positivity) hj, hcon.trans ?_⟩
        exact mul_le_mul_of_nonneg_right hm1 ha.le
      have hfj : f j = m := by
        have hc : ⌈p j / a⌉₊ = m + 1 := by
          rw [Nat.ceil_eq_iff (by omega)]
          simp only [Nat.add_sub_cancel]
          constructor
          · rw [lt_div_iff₀ ha]; exact hj
          · rw [div_le_iff₀ ha]; push_cast; exact hcon
        simp only [hf, hc, Nat.add_sub_cancel]
      exact hmT (Finset.mem_image.2 ⟨j, hjT, hfj⟩)
    have := hpd i j
    rw [norm_sub_rev] at this
    have h2 : a < p j - p i := by nlinarith
    exact h2.trans_le ((le_abs_self _).trans this)

/-- `GroupMotionAt` is monotone in the constant (the bracket `η + ∫ ∑ |b_j - b̄|` is `≥ 0`). -/
theorem groupMotionAt_mono {C : ℝ} {r : ℕ} {Cr Cr' : ℝ} (h : GroupMotionAt C r Cr)
    (hle : Cr ≤ Cr') : GroupMotionAt C r Cr' := by
  intro N hN ε hε G hGm hGodd hGb t₀ t₁ ht X V b hbi hXc hX hV i t ht'
  refine (h N hN ε hε G hGm hGodd hGb t₀ t₁ ht X V b hbi hXc hX hV i t ht').trans ?_
  refine mul_le_mul_of_nonneg_right hle ?_
  have h1 : 0 ≤ ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg N) hε.le) _
  have h2 : 0 ≤ ∫ s in t₀..t₁, ∑ j, ‖b j s - (r : ℝ)⁻¹ • ∑ k, b k s‖ :=
    intervalIntegral.integral_nonneg ht (fun s _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
  linarith

/-- **A uniform constant for the induction hypothesis**: Lemma 13 for each size `r' < r` gives a
single constant `C_m ≥ 0` valid for all sizes `1 ≤ r' < r` (`groupMotionAt_mono`, finite max). -/
theorem group_IH_uniform {C : ℝ} {r : ℕ}
    (IH : ∀ r', 1 ≤ r' → r' < r → ∃ Cr', GroupMotionAt C r' Cr') :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ r', 1 ≤ r' → r' < r → GroupMotionAt C r' Cm := by
  suffices h : ∀ m, m ≤ r → ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ r', 1 ≤ r' → r' < m → GroupMotionAt C r' Cm from
    h r le_rfl
  intro m
  induction m with
  | zero => exact fun _ => ⟨0, le_rfl, fun r' _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨Cm, hCm0, hCm⟩ := ih (by omega)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact ⟨Cm, hCm0, fun r' h1 h2 => absurd h2 (by omega)⟩
    · obtain ⟨C', hC'⟩ := IH m h0 (by omega)
      refine ⟨max Cm C', le_max_of_le_left hCm0, fun r' h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact groupMotionAt_mono (hCm r' h1 h) (le_max_left _ _)
      · subst h
        exact groupMotionAt_mono hC' (le_max_right _ _)

/-- The pair force `s ↦ G(X_i - X_j)` is interval integrable (measurable, bounded by
`|C| ε⁻²`). -/
theorem group_pair_intervalIntegrable {r : ℕ} {C ε : ℝ} (hε : 0 < ε) {G : Pos → Pos}
    (hGm : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {X : Fin r → ℝ → Pos} (hXc : ∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁))
    (i j : Fin r) : IntervalIntegrable (fun s => G (X i s - X j s)) volume t₀ t₁ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hcont : ∀ k, ContinuousOn (X k) (Set.Ioc t₀ t₁) := fun k =>
    (hXc k).mono (Set.Ioc_subset_Icc_self)
  have hmeas : AEStronglyMeasurable (fun s => G (X i s - X j s))
      (volume.restrict (Set.Ioc t₀ t₁)) :=
    (hGm.comp_aemeasurable (((hcont i).aestronglyMeasurable measurableSet_Ioc).aemeasurable.sub
      ((hcont j).aestronglyMeasurable measurableSet_Ioc).aemeasurable)).aestronglyMeasurable
  have hbd : ∀ s, ‖G (X i s - X j s)‖ ≤ |C| * ε ^ (-(2 : ℝ)) := by
    intro s
    refine (hGb _).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos hε (by linarith [norm_nonneg (X i s - X j s)])
      (by norm_num)
  exact Integrable.mono' (g := fun _ => |C| * ε ^ (-(2 : ℝ))) (integrable_const _) hmeas
    (Filter.Eventually.of_forall hbd)

/-- The pair force norm `s ↦ |G(X_i - X_j)|` is interval integrable. -/
theorem group_pair_norm_intervalIntegrable {r : ℕ} {C ε : ℝ} (hε : 0 < ε) {G : Pos → Pos}
    (hGm : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {X : Fin r → ℝ → Pos} (hXc : ∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁))
    (i j : Fin r) : IntervalIntegrable (fun s => ‖G (X i s - X j s)‖) volume t₀ t₁ :=
  (group_pair_intervalIntegrable hε hGm hGb ht hXc i j).norm

/-- **The bracket of a part** (rev3 L1557-1559): for `m ≥ 1` accelerations `b'_l` with
`∑_l |b'_l| ≤ φ` on `[τ, σ]` and `∫_τ^σ φ ≤ 2 B_d`: `∫ ∑_l |b'_l - b̄'| ≤ 4 B_d` and
`|∫_τ^t b̄'| ≤ 2 B_d` for `t ∈ [τ, σ]` (`b̄' = m⁻¹ ∑ b'_k`). -/
theorem group_part_bracket {m : ℕ} (hm : 1 ≤ m) {τ σ : ℝ} (hτσ : τ ≤ σ) {b' : Fin m → ℝ → Pos}
    (hb'i : ∀ l, IntervalIntegrable (b' l) volume τ σ) {φ : ℝ → ℝ}
    (hφi : IntervalIntegrable φ volume τ σ) (hφ : ∀ s ∈ Set.Icc τ σ, ∑ l, ‖b' l s‖ ≤ φ s)
    {Bd : ℝ} (hφB : ∫ s in τ..σ, φ s ≤ 2 * Bd) :
    (∫ s in τ..σ, ∑ l, ‖b' l s - (m : ℝ)⁻¹ • ∑ k, b' k s‖) ≤ 4 * Bd ∧
      ∀ t ∈ Set.Icc τ σ, ‖∫ s in τ..t, (m : ℝ)⁻¹ • ∑ k, b' k s‖ ≤ 2 * Bd := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmean : ∀ s, ‖(m : ℝ)⁻¹ • ∑ k, b' k s‖ ≤ (m : ℝ)⁻¹ * ∑ k, ‖b' k s‖ := fun s => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm0)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.2 hm0).le
  have hmean' : ∀ s, (m : ℝ)⁻¹ * ∑ k, ‖b' k s‖ ≤ ∑ k, ‖b' k s‖ := fun s =>
    mul_le_of_le_one_left (Finset.sum_nonneg (fun k _ => norm_nonneg _))
      (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have hdev : ∀ s, ∑ l, ‖b' l s - (m : ℝ)⁻¹ • ∑ k, b' k s‖ ≤ 2 * ∑ k, ‖b' k s‖ := fun s => by
    calc ∑ l, ‖b' l s - (m : ℝ)⁻¹ • ∑ k, b' k s‖
        ≤ ∑ l, (‖b' l s‖ + ‖(m : ℝ)⁻¹ • ∑ k, b' k s‖) :=
          Finset.sum_le_sum (fun l _ => norm_sub_le _ _)
      _ = ∑ l, ‖b' l s‖ + m * ‖(m : ℝ)⁻¹ • ∑ k, b' k s‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ l, ‖b' l s‖ + m * ((m : ℝ)⁻¹ * ∑ k, ‖b' k s‖) := by
          have := mul_le_mul_of_nonneg_left (hmean s) hm0.le
          linarith
      _ = 2 * ∑ k, ‖b' k s‖ := by field_simp; ring
  have hmeanI : IntervalIntegrable (fun s => (m : ℝ)⁻¹ • ∑ k, b' k s) volume τ σ := by
    convert (IntervalIntegrable.sum Finset.univ (fun k _ => hb'i k)).smul ((m : ℝ)⁻¹) using 1
    ext s; simp
  have hdevI : IntervalIntegrable (fun s => ∑ l, ‖b' l s - (m : ℝ)⁻¹ • ∑ k, b' k s‖)
      volume τ σ := by
    convert IntervalIntegrable.sum Finset.univ (fun l _ => ((hb'i l).sub hmeanI).norm) using 1
    ext s; simp
  have hφ0 : ∀ s ∈ Set.Icc τ σ, 0 ≤ φ s := fun s hs =>
    (Finset.sum_nonneg (fun l _ => norm_nonneg _)).trans (hφ s hs)
  refine ⟨?_, ?_⟩
  · calc (∫ s in τ..σ, ∑ l, ‖b' l s - (m : ℝ)⁻¹ • ∑ k, b' k s‖) ≤ ∫ s in τ..σ, 2 * φ s :=
          intervalIntegral.integral_mono_on hτσ hdevI (hφi.const_mul 2)
            (fun s hs => (hdev s).trans (by linarith [hφ s hs]))
      _ = 2 * ∫ s in τ..σ, φ s := intervalIntegral.integral_const_mul 2 φ
      _ ≤ 4 * Bd := by linarith
  · intro t ht
    have hsub : Set.uIcc τ t ⊆ Set.uIcc τ σ := by
      rw [Set.uIcc_of_le hτσ, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2
    calc ‖∫ s in τ..t, (m : ℝ)⁻¹ • ∑ k, b' k s‖ ≤ ∫ s in τ..t, ‖(m : ℝ)⁻¹ • ∑ k, b' k s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in τ..t, φ s :=
          intervalIntegral.integral_mono_on ht.1 (hmeanI.norm.mono_set hsub) (hφi.mono_set hsub)
            (fun s hs => ((hmean s).trans (hmean' s)).trans (hφ s ⟨hs.1, hs.2.trans ht.2⟩))
      _ ≤ ∫ s in τ..σ, φ s :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            ((ae_restrict_iff' measurableSet_Ioc).2
              (Filter.Eventually.of_forall (fun s hs => hφ0 s ⟨hs.1.le, hs.2⟩))) hφi
      _ ≤ 2 * Bd := hφB

/-- **Restriction to a part** (rev3 L1557-1559; leaf, risk M).  Lemma 13 at size `m` (constant
`C_m ≥ 0`) applied to the particles of a part `P` (`|P| = m`), reindexed by `Fin m`, with the
external accelerations `b'_i = b_i + N⁻¹ ∑_{j ∉ P} G(X_i - X_j)`: if `η ≤ B_d`,
`∫ ∑ |b| ≤ B_d` and the cross impulse `∫ ∑_{i ∈ P, j ∉ P} N⁻¹ |G(X_i - X_j)| ≤ B_d` on `[τ, σ]`,
then `|V_i(t) - V_i(τ)| ≤ (5 C_m + 2) B_d` for `i ∈ P`, `t ∈ [τ, σ]`.

Informal proof: reindex `P ≃ Fin m` (`Finset.equivFin`); `∑_{j ≠ i} G(X_i - X_j)` splits into
`∑_{j ∈ P, j ≠ i}` (the interaction of the part) and `∑_{j ∉ P}` (moved into `b'_i`); `b'_i` is
interval integrable (`group_interaction_intervalIntegrable`).  `GroupMotionAt C m C_m` bounds
`|V_i(t) - V_i(τ) - ∫ b̄'|` by `C_m (η + ∫ ∑_{i ∈ P} |b'_i - b̄'|)`; `∑ |b'_i - b̄'| ≤ 2 ∑ |b'_i|`
and `∫ ∑_{i ∈ P} |b'_i| ≤ ∫ ∑ |b_i| + (cross impulse) ≤ 2 B_d`, so the bracket is `≤ 5 B_d`, and
`|∫_τ^t b̄'| ≤ ∫_τ^σ ∑ |b'_i| ≤ 2 B_d` (`m ≥ 1`). -/
theorem group_part_motion {C : ℝ} {r m : ℕ} {Cm : ℝ} (hCm : GroupMotionAt C m Cm) (hCm0 : 0 ≤ Cm)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) {G : Pos → Pos} (hGm : Measurable G)
    (hGodd : ∀ y, G (-y) = -G y) (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ)))
    {τ σ : ℝ} (hτσ : τ ≤ σ) {X V b : Fin r → ℝ → Pos}
    (hbi : ∀ i, IntervalIntegrable (b i) volume τ σ)
    (hXc : ∀ i, ContinuousOn (X i) (Set.Icc τ σ))
    (hX : ∀ i, ∀ t ∈ Set.Icc τ σ, X i t = X i τ + ∫ s in τ..t, V i s)
    (hV : ∀ i, ∀ t ∈ Set.Icc τ σ, V i t = V i τ + ∫ s in τ..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s))
    {Bd : ℝ} (hη : ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) ≤ Bd)
    (hb : ∫ s in τ..σ, ∑ j, ‖b j s‖ ≤ Bd) (P : Finset (Fin r)) (hP : P.card = m)
    (hcross : ∫ s in τ..σ, ∑ i ∈ P, ∑ j ∈ Pᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ ≤ Bd) :
    ∀ i ∈ P, ∀ t ∈ Set.Icc τ σ, ‖V i t - V i τ‖ ≤ (5 * Cm + 2) * Bd := by
  classical
  intro i hi t ht
  have hm : 1 ≤ m := hP ▸ Finset.card_pos.2 ⟨i, hi⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set e : Fin m ≃ P := (Finset.equivFinOfCardEq hP).symm with he
  set ι : Fin m → Fin r := fun k => (e k).1 with hι
  have hreindex : ∀ {E : Type} [AddCommMonoid E] (g : Fin r → E),
      ∑ k, g (ι k) = ∑ j ∈ P, g j := by
    intro E _ g
    rw [← Finset.sum_coe_sort P g]
    exact Equiv.sum_comp e (fun x : P => g x.1)
  have hsplit : ∀ (g : Fin r → Pos) (k : Fin m), ∑ j ∈ Finset.univ.erase (ι k), g j =
      ∑ l ∈ Finset.univ.erase k, g (ι l) + ∑ j ∈ Pᶜ, g j := by
    intro g k
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (ι k)),
      Finset.sum_erase_eq_sub (Finset.mem_univ k), hreindex g, ← Finset.sum_add_sum_compl P g]
    abel
  set b' : Fin m → ℝ → Pos := fun k s =>
    b (ι k) s + (N : ℝ)⁻¹ • ∑ j ∈ Pᶜ, G (X (ι k) s - X j s) with hb'
  have hGI := group_pair_intervalIntegrable hε hGm hGb hτσ hXc
  have hb'i : ∀ k, IntervalIntegrable (b' k) volume τ σ := by
    intro k
    refine (hbi (ι k)).add ?_
    convert (IntervalIntegrable.sum Pᶜ (fun j _ => hGI (ι k) j)).smul ((N : ℝ)⁻¹) using 1
    ext s; simp
  have hV'eq : ∀ k, ∀ t ∈ Set.Icc τ σ, V (ι k) t = V (ι k) τ + ∫ s in τ..t,
      ((N : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase k, G (X (ι k) s - X (ι l) s) + b' k s) := by
    intro k t ht
    rw [hV (ι k) t ht]
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hb']
    rw [hsplit (fun j => G (X (ι k) s - X j s)) k, smul_add]
    abel
  have hιi : ι (e.symm ⟨i, hi⟩) = i := by
    simp only [hι, Equiv.apply_symm_apply]
  have key := hCm N hN ε hε G hGm hGodd hGb τ σ hτσ (fun k => X (ι k)) (fun k => V (ι k)) b' hb'i
    (fun k => hXc (ι k)) (fun k t ht => hX (ι k) t ht) hV'eq (e.symm ⟨i, hi⟩) t ht
  simp only [hιi] at key
  set φ : ℝ → ℝ := fun s => ∑ j, ‖b j s‖ + ∑ i ∈ P, ∑ j ∈ Pᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖
    with hφ
  have hnormi : IntervalIntegrable (fun s => ∑ j, ‖b j s‖) volume τ σ := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => (hbi j).norm) using 1
    ext s; simp
  have hcrossI : IntervalIntegrable
      (fun s => ∑ i ∈ P, ∑ j ∈ Pᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖) volume τ σ := by
    convert IntervalIntegrable.sum P (fun i _ =>
      IntervalIntegrable.sum Pᶜ (fun j _ => (hGI i j).norm.const_mul (N : ℝ)⁻¹)) using 1
    ext s; simp
  have hφi : IntervalIntegrable φ volume τ σ := hnormi.add hcrossI
  have hφle : ∀ s ∈ Set.Icc τ σ, ∑ l, ‖b' l s‖ ≤ φ s := by
    intro s _
    have h1 : ∀ l, ‖b' l s‖ ≤
        ‖b (ι l) s‖ + ∑ j ∈ Pᶜ, (N : ℝ)⁻¹ * ‖G (X (ι l) s - X j s)‖ := by
      intro l
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.2 hN0).le
    refine (Finset.sum_le_sum (fun l _ => h1 l)).trans ?_
    rw [Finset.sum_add_distrib, hreindex (fun j => ‖b j s‖),
      hreindex (fun i => ∑ j ∈ Pᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖)]
    have h2 : ∑ j ∈ P, ‖b j s‖ ≤ ∑ j, ‖b j s‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
        (fun j _ _ => norm_nonneg _)
    simp only [hφ]
    linarith
  have hφB : ∫ s in τ..σ, φ s ≤ 2 * Bd := by
    have e1 : (∫ s in τ..σ, φ s) = (∫ s in τ..σ, ∑ j, ‖b j s‖) +
        ∫ s in τ..σ, ∑ i ∈ P, ∑ j ∈ Pᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ :=
      intervalIntegral.integral_add hnormi hcrossI
    rw [e1]
    linarith
  obtain ⟨h4, h2⟩ := group_part_bracket hm hτσ hb'i hφi hφle hφB
  have hI := h2 t ht
  have htri := norm_add_le (V i t - V i τ - ∫ s in τ..t, (m : ℝ)⁻¹ • ∑ k, b' k s)
    (∫ s in τ..t, (m : ℝ)⁻¹ • ∑ k, b' k s)
  rw [sub_add_cancel] at htri
  have hbr : Cm * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) +
      ∫ s in τ..σ, ∑ j, ‖b' j s - (m : ℝ)⁻¹ • ∑ k, b' k s‖) ≤ Cm * (5 * Bd) :=
    mul_le_mul_of_nonneg_left (by linarith) hCm0
  linarith

/-- The cross impulse seen from the complement: `∑_{i ∉ S} ∑_{j ∈ S}` equals `∑_{i ∈ S} ∑_{j ∉ S}`
(`G` odd, so `|G(-y)| = |G(y)|`). -/
theorem group_cross_sum_compl {r N : ℕ} {G : Pos → Pos} (hGodd : ∀ y, G (-y) = -G y)
    (x : Fin r → Pos) (S : Finset (Fin r)) :
    ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜᶜ, (N : ℝ)⁻¹ * ‖G (x i - x j)‖ =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, (N : ℝ)⁻¹ * ‖G (x i - x j)‖ := by
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← neg_sub, hGodd, norm_neg]

/-- **Cross pair impulse** (rev3 L1560-1563): if `|V_i(τ) - V_j(τ)| > w > 0` and both velocities
move by at most `D ≤ w/4` on `[τ, σ]` (`X' = V` in integral form, `V` continuous), then
`∫_τ^σ |G(X_i - X_j)| ≤ 4C/(w ε)`: the relative velocity has projection `≥ w/2` on the unit
vector of `V_i(τ) - V_j(τ)`; `group_pair_impulse_aux` is applied to the extension
`ỹ(s) = y(τ) + ∫_τ^s ṽ` of `y = X_i - X_j` by the clamped relative velocity `ṽ`, which is
differentiable everywhere and equals `y` on `[τ, σ]`. -/
theorem group_cross_pair_impulse {C ε : ℝ} (hε : 0 < ε) {G : Pos → Pos}
    (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) {τ σ : ℝ} (hτσ : τ ≤ σ)
    {Xi Xj Vi Vj : ℝ → Pos} (hVic : ContinuousOn Vi (Set.Icc τ σ))
    (hVjc : ContinuousOn Vj (Set.Icc τ σ))
    (hXi : ∀ t ∈ Set.Icc τ σ, Xi t = Xi τ + ∫ s in τ..t, Vi s)
    (hXj : ∀ t ∈ Set.Icc τ σ, Xj t = Xj τ + ∫ s in τ..t, Vj s)
    {w D : ℝ} (hw : 0 < w) (hgap : w < ‖Vi τ - Vj τ‖) (hD : 4 * D ≤ w)
    (hi : ∀ t ∈ Set.Icc τ σ, ‖Vi t - Vi τ‖ ≤ D) (hj : ∀ t ∈ Set.Icc τ σ, ‖Vj t - Vj τ‖ ≤ D) :
    ∫ s in τ..σ, ‖G (Xi s - Xj s)‖ ≤ 4 * C / (w * ε) := by
  set cl : ℝ → ℝ := fun s => max τ (min s σ) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm : ∀ s, cl s ∈ Set.Icc τ σ := fun s =>
    ⟨le_max_left _ _, max_le hτσ (min_le_right _ _)⟩
  have hclid : ∀ s ∈ Set.Icc τ σ, cl s = s := fun s hs => by
    simp only [hcl, min_eq_left hs.2, max_eq_right hs.1]
  set vt : ℝ → Pos := fun s => Vi (cl s) - Vj (cl s) with hvt
  have hvtc : Continuous vt :=
    (hVic.comp_continuous hclc hclm).sub (hVjc.comp_continuous hclc hclm)
  set yt : ℝ → Pos := fun s => (Xi τ - Xj τ) + ∫ u in τ..s, vt u with hyt
  have hder : ∀ s, HasDerivAt yt (vt s) s := fun s =>
    ((hvtc.integral_hasStrictDerivAt τ s).hasDerivAt).const_add _
  have hsub : ∀ s ∈ Set.Icc τ σ, Set.uIcc τ s ⊆ Set.Icc τ σ := fun s hs => by
    rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc le_rfl hs.2
  have hyeq : ∀ s ∈ Set.Icc τ σ, yt s = Xi s - Xj s := by
    intro s hs
    have h1 : IntervalIntegrable Vi volume τ s := (hVic.mono (hsub s hs)).intervalIntegrable
    have h2 : IntervalIntegrable Vj volume τ s := (hVjc.mono (hsub s hs)).intervalIntegrable
    have h3 : (∫ u in τ..s, vt u) = ∫ u in τ..s, (Vi u - Vj u) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      simp only [hvt, hclid u (hsub s hs hu)]
    rw [hXi s hs, hXj s hs]
    show Xi τ - Xj τ + (∫ u in τ..s, vt u) = _
    rw [h3, intervalIntegral.integral_sub h1 h2]
    abel
  set u0 : Pos := Vi τ - Vj τ with hu0
  have hu0pos : 0 < ‖u0‖ := hw.trans hgap
  set e : Pos := ‖u0‖⁻¹ • u0 with he
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hu0pos)
  have hue : inner ℝ u0 e = ‖u0‖ := by
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hsp : ∀ s ∈ Set.Icc τ σ, w / 2 ≤ inner ℝ (vt s) e := by
    intro s hs
    have hv : vt s = u0 + ((Vi s - Vi τ) - (Vj s - Vj τ)) := by
      simp only [hvt, hclid s hs, hu0]; abel
    rw [hv, inner_add_left, hue]
    have h1 := abs_inner_unit_le (x := (Vi s - Vi τ) - (Vj s - Vj τ)) he1
    have h2 := norm_sub_le (Vi s - Vi τ) (Vj s - Vj τ)
    have h3 := neg_abs_le (inner ℝ ((Vi s - Vi τ) - (Vj s - Vj τ)) e)
    linarith [hi s hs, hj s hs]
  have hmain := group_pair_impulse_aux hε hGb hτσ he1 hw (y := yt) (v := vt)
    (fun s _ => hder s) hsp
  refine le_trans (le_of_eq ?_) hmain
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [Set.uIcc_of_le hτσ] at hs
  simp only [hyeq s hs]

/-- **Velocities while the cross impulse is small** (rev3 L1557-1559): with the uniform constant
`C_m` of the induction hypothesis, if the cross impulse between `S` and its complement on
`[τ, σ]` is `≤ B_d` then every velocity moves by at most `(5 C_m + 2) B_d` on `[τ, σ]`
(`group_part_motion` for `S` and for `Sᶜ`, both of size in `[1, r)`). -/
theorem group_gap_velocity {C : ℝ} {r : ℕ} {Cm : ℝ} (hCm0 : 0 ≤ Cm)
    (hCm : ∀ r', 1 ≤ r' → r' < r → GroupMotionAt C r' Cm)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) {G : Pos → Pos} (hGm : Measurable G)
    (hGodd : ∀ y, G (-y) = -G y) (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ)))
    {τ σ : ℝ} (hτσ : τ ≤ σ) {X V b : Fin r → ℝ → Pos}
    (hbi : ∀ i, IntervalIntegrable (b i) volume τ σ)
    (hXc : ∀ i, ContinuousOn (X i) (Set.Icc τ σ))
    (hX : ∀ i, ∀ t ∈ Set.Icc τ σ, X i t = X i τ + ∫ s in τ..t, V i s)
    (hV : ∀ i, ∀ t ∈ Set.Icc τ σ, V i t = V i τ + ∫ s in τ..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s))
    {Bd : ℝ} (hη : ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) ≤ Bd)
    (hb : ∫ s in τ..σ, ∑ j, ‖b j s‖ ≤ Bd) (S : Finset (Fin r)) (hS : ∃ i₀, i₀ ∈ S)
    (hSc : ∃ j₀, j₀ ∉ S)
    (hcross : ∫ s in τ..σ, ∑ i ∈ S, ∑ j ∈ Sᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ ≤ Bd) :
    ∀ i, ∀ t ∈ Set.Icc τ σ, ‖V i t - V i τ‖ ≤ (5 * Cm + 2) * Bd := by
  obtain ⟨i₀, hi₀⟩ := hS
  obtain ⟨j₀, hj₀⟩ := hSc
  intro i t ht
  by_cases hiS : i ∈ S
  · have h1 : 1 ≤ S.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
    have h2 : S.card < r := by
      simpa using Finset.card_lt_univ_of_notMem hj₀
    exact group_part_motion (hCm S.card h1 h2) hCm0 hN hε hGm hGodd hGb hτσ hbi hXc hX hV hη hb
      S rfl hcross i hiS t ht
  · have h1 : 1 ≤ Sᶜ.card := Finset.card_pos.2 ⟨j₀, Finset.mem_compl.2 hj₀⟩
    have h2 : Sᶜ.card < r := by
      simpa using Finset.card_lt_univ_of_notMem (s := Sᶜ) (Finset.notMem_compl.2 hi₀)
    have hcross' : ∫ s in τ..σ, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ ≤ Bd := by
      refine le_of_eq_of_le (intervalIntegral.integral_congr (fun s _ => ?_)) hcross
      exact group_cross_sum_compl hGodd (fun k => X k s) S
    exact group_part_motion (hCm Sᶜ.card h1 h2) hCm0 hN hε hGm hGodd hGb hτσ hbi hXc hX hV hη hb
      Sᶜ rfl hcross' i (Finset.mem_compl.2 hiS) t ht

/-- `η² = (N ε)⁻¹` for `η = (N ε)^{-1/2}`, so `η ≤ B_d` gives `(N ε)⁻¹ ≤ B_d²`. -/
theorem group_eta_sq_le {N ε Bd : ℝ} (hNε : 0 < N * ε) (hη : (N * ε) ^ (-(1 / 2 : ℝ)) ≤ Bd) :
    (N * ε)⁻¹ ≤ Bd ^ 2 := by
  have h1 : (N * ε)⁻¹ = ((N * ε) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNε.le, ← Real.rpow_neg_one]
    norm_num
  rw [h1]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hNε.le _) hη 2

/-- **The cross impulse is small** (rev3 L1560-1563): if every velocity moves by at most `K₀ B_d`
on `[τ, σ]` and the cross pairs are separated by `> A B_d` at `τ` with `A ≥ 4 K₀`,
`A ≥ 16 C r²`, then the cross impulse on `[τ, σ]` is `≤ B_d/4`: each cross pair contributes
`≤ N⁻¹ 4C/(A B_d ε) = 4C η²/(A B_d) ≤ 4C B_d/A` (`group_cross_pair_impulse`). -/
theorem group_gap_cross_small {C : ℝ} {r N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {G : Pos → Pos} (hGm : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ)))
    {τ σ : ℝ} (hτσ : τ ≤ σ) {X V : Fin r → ℝ → Pos}
    (hXc : ∀ i, ContinuousOn (X i) (Set.Icc τ σ)) (hVc : ∀ i, ContinuousOn (V i) (Set.Icc τ σ))
    (hX : ∀ i, ∀ t ∈ Set.Icc τ σ, X i t = X i τ + ∫ s in τ..t, V i s)
    {Bd A K₀ : ℝ} (hBd : 0 < Bd) (hη : ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) ≤ Bd)
    (hA : 0 < A) (hAK : 4 * K₀ ≤ A) (hAC : 16 * C * (r : ℝ) ^ 2 ≤ A)
    (S : Finset (Fin r)) (hgap : ∀ i ∈ S, ∀ j ∉ S, A * Bd < ‖V i τ - V j τ‖)
    (hvel : ∀ i, ∀ t ∈ Set.Icc τ σ, ‖V i t - V i τ‖ ≤ K₀ * Bd) :
    ∫ s in τ..σ, ∑ i ∈ S, ∑ j ∈ Sᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ ≤ Bd / 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC : 0 ≤ C := by
    have h := (norm_nonneg (G 0)).trans (hGb 0)
    have hpos : 0 < (ε + ‖(0 : Pos)‖) ^ (-(2 : ℝ)) :=
      Real.rpow_pos_of_pos (by simpa using hε) _
    exact (mul_nonneg_iff_of_pos_right hpos).1 h
  have hint : ∀ i j, IntervalIntegrable (fun s => ‖G (X i s - X j s)‖) volume τ σ :=
    group_pair_norm_intervalIntegrable hε hGm hGb hτσ hXc
  have hpair : ∀ i ∈ S, ∀ j ∈ Sᶜ,
      ∫ s in τ..σ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ ≤ (N : ℝ)⁻¹ * (4 * C / ((A * Bd) * ε)) := by
    intro i hi j hj
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hN0).le
    exact group_cross_pair_impulse hε hGb hτσ (hVc i) (hVc j) (hX i) (hX j) (mul_pos hA hBd)
      (hgap i hi j (Finset.mem_compl.1 hj)) (by nlinarith) (hvel i) (hvel j)
  have hinner : ∀ i ∈ S, IntervalIntegrable
      (fun s => ∑ j ∈ Sᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖) volume τ σ := by
    intro i _
    convert IntervalIntegrable.sum Sᶜ (fun j _ => (hint i j).const_mul (N : ℝ)⁻¹) using 1
    ext s; simp
  rw [intervalIntegral.integral_finsetSum hinner]
  have hrow : ∀ i ∈ S, ∫ s in τ..σ, ∑ j ∈ Sᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ ≤
      Sᶜ.card * ((N : ℝ)⁻¹ * (4 * C / ((A * Bd) * ε))) := by
    intro i hi
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hint i j).const_mul (N : ℝ)⁻¹)]
    refine (Finset.sum_le_sum (fun j hj => hpair i hi j hj)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  set M : ℝ := (N : ℝ)⁻¹ * (4 * C / ((A * Bd) * ε)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hMe : M = 4 * C / (A * Bd) * ((N : ℝ) * ε)⁻¹ := by
    rw [hM]; field_simp
  have hq := group_eta_sq_le (mul_pos hN0 hε) hη
  have hMb : M ≤ 4 * C * Bd / A := by
    rw [hMe]
    calc 4 * C / (A * Bd) * ((N : ℝ) * ε)⁻¹ ≤ 4 * C / (A * Bd) * Bd ^ 2 :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 4 * C * Bd / A := by field_simp
  have hS : (S.card : ℝ) ≤ r := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hSc : (Sᶜ.card : ℝ) ≤ r := by exact_mod_cast (Finset.card_le_univ Sᶜ).trans (by simp)
  have hfin : (r : ℝ) ^ 2 * (4 * C * Bd / A) ≤ Bd / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hA (by norm_num)]
    nlinarith
  calc (S.card : ℝ) * (Sᶜ.card * M) ≤ r * (r * M) := by
        have h1 : (Sᶜ.card : ℝ) * M ≤ r * M := mul_le_mul_of_nonneg_right hSc hM0
        exact mul_le_mul hS h1 (by positivity) (Nat.cast_nonneg _)
    _ = (r : ℝ) ^ 2 * M := by ring
    _ ≤ (r : ℝ) ^ 2 * (4 * C * Bd / A) := mul_le_mul_of_nonneg_left hMb (by positivity)
    _ ≤ Bd / 4 := hfin

/-- **Bootstrap after a velocity gap** (rev3 L1556-1563).  For `r ≥ 2`, given
Lemma 13 (general form) for all group sizes `r' < r` (constant `C'`), there are `A > 0` and `K` such
that: if at time `τ` a proper nonempty set `S` of labels has `|V_i(τ) - V_j(τ)| > A B_d` for all
`i ∈ S`, `j ∉ S`, where `B_d ≥ η + ∫_τ^{t₁} ∑|b_i|`, then `|V_i(t) - V_i(τ)| ≤ K B_d` on `[τ, t₁]`.

Proof (the parts are `S` and `Sᶜ`, both of size in `[1, r)`): `B_d ≥ η > 0`; `C_m` is a common
constant for the sizes `< r` (`group_IH_uniform`), `K = 5 C_m + 2`, `A = 4K + 16 |C| r² + 1`.  Let
`F(σ) = ∑_{i ∈ S, j ∉ S} N⁻¹ ∫_τ^σ |G(X_i - X_j)|` (continuous, `F(τ) = 0`).  Whenever
`F(σ) ≤ B_d`, each part satisfies on `[τ, σ]` the hypotheses of Lemma 13 with external
accelerations `b_i + N⁻¹ ∑_{j ∉ P} G(X_i - X_j)` of `L¹` norm `≤ 2 B_d`, so
`|V_i(t) - V_i(τ)| ≤ K B_d` there (`group_gap_velocity`); then the cross relative velocities have
projection `≥ A B_d/2` on the unit vector of `V_i(τ) - V_j(τ)` and `group_pair_impulse_aux` gives
`F(σ) ≤ r² N⁻¹ 4C/(A B_d ε) ≤ 4C r² B_d/A ≤ B_d/4` (`group_gap_cross_small`).  If `F > B_d/2`
somewhere, the intermediate value theorem gives `σ` with `F(σ) = B_d/2`, contradicting
`F(σ) ≤ B_d/4`; so `F ≤ B_d/2` on `[τ, t₁]` and the velocity bound holds on `[τ, t₁]`. -/
theorem group_split_bootstrap_of_gap (C : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (IH : ∀ r', 1 ≤ r' → r' < r → ∃ Cr', GroupMotionAt C r' Cr') :
    ∃ A K : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
    ∀ G : Pos → Pos, Measurable G → (∀ y, G (-y) = -G y) →
    (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
    ∀ τ t₁ : ℝ, τ ≤ t₁ → ∀ X V b : Fin r → ℝ → Pos,
      (∀ i, IntervalIntegrable (b i) volume τ t₁) → (∀ s, ∑ j, b j s = 0) →
      (∀ i, ContinuousOn (X i) (Set.Icc τ t₁)) →
      (∀ i, ∀ t ∈ Set.Icc τ t₁, X i t = X i τ + ∫ s in τ..t, V i s) →
      (∀ i, ∀ t ∈ Set.Icc τ t₁, V i t = V i τ + ∫ s in τ..t,
          ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) →
      ∀ Bd : ℝ, ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + ∫ s in τ..t₁, ∑ j, ‖b j s‖ ≤ Bd →
      ∀ S : Finset (Fin r), (∃ i₀, i₀ ∈ S) → (∃ j₀, j₀ ∉ S) →
      (∀ i ∈ S, ∀ j ∉ S, A * Bd < ‖V i τ - V j τ‖) →
      ∀ i, ∀ t ∈ Set.Icc τ t₁, ‖V i t - V i τ‖ ≤ K * Bd := by
  obtain ⟨Cm, hCm0, hCm⟩ := group_IH_uniform IH
  have hK₀ : 0 < 5 * Cm + 2 := by linarith
  refine ⟨4 * (5 * Cm + 2) + 16 * |C| * (r : ℝ) ^ 2 + 1, 5 * Cm + 2, by positivity, ?_⟩
  intro N hN ε hε G hGm hGodd hGb τ t₁ ht X V b hbi hb0 hXc hX hV Bd hBd S hS hSc hgap
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hη0 : 0 < ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (mul_pos hN0 hε) _
  have hnormi : IntervalIntegrable (fun s => ∑ j, ‖b j s‖) volume τ t₁ := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => (hbi j).norm) using 1
    ext s; simp
  have hI : 0 ≤ ∫ s in τ..t₁, ∑ j, ‖b j s‖ :=
    intervalIntegral.integral_nonneg ht (fun s _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
  have hBd0 : 0 < Bd := by linarith
  have hηBd : ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) ≤ Bd := by linarith
  have hCr : 0 ≤ 16 * |C| * (r : ℝ) ^ 2 := by positivity
  have hAK : 4 * (5 * Cm + 2) ≤ 4 * (5 * Cm + 2) + 16 * |C| * (r : ℝ) ^ 2 + 1 := by linarith
  have hAC : 16 * C * (r : ℝ) ^ 2 ≤ 4 * (5 * Cm + 2) + 16 * |C| * (r : ℝ) ^ 2 + 1 := by
    have : 16 * C * (r : ℝ) ^ 2 ≤ 16 * |C| * (r : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
    linarith
  obtain ⟨-, -, -, -, hVc⟩ := group_rebase hN hε hGm hGb ht ⟨le_rfl, ht⟩ hbi hXc hX hV
  set F : ℝ → ℝ := fun σ =>
    ∫ s in τ..σ, ∑ i ∈ S, ∑ j ∈ Sᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖ with hF
  have hres : ∀ σ ∈ Set.Icc τ t₁, F σ ≤ Bd →
      ∀ i, ∀ t ∈ Set.Icc τ σ, ‖V i t - V i τ‖ ≤ (5 * Cm + 2) * Bd := by
    intro σ hσ hFσ
    have hsub : Set.Icc τ σ ⊆ Set.Icc τ t₁ := Set.Icc_subset_Icc le_rfl hσ.2
    have hsubu : Set.uIcc τ σ ⊆ Set.uIcc τ t₁ := by
      rw [Set.uIcc_of_le hσ.1, Set.uIcc_of_le ht]; exact hsub
    have hb' : ∫ s in τ..σ, ∑ j, ‖b j s‖ ≤ Bd := by
      have := intervalIntegral.integral_mono_interval le_rfl hσ.1 hσ.2
        (Filter.Eventually.of_forall (fun s => Finset.sum_nonneg (fun j _ => norm_nonneg (b j s))))
        hnormi
      linarith
    exact group_gap_velocity hCm0 hCm hN hε hGm hGodd hGb hσ.1
      (fun i => (hbi i).mono_set hsubu) (fun i => (hXc i).mono hsub)
      (fun i t ht' => hX i t (hsub ht')) (fun i t ht' => hV i t (hsub ht')) hηBd hb' S hS hSc hFσ
  have hsmall : ∀ σ ∈ Set.Icc τ t₁, F σ ≤ Bd → F σ ≤ Bd / 4 := by
    intro σ hσ hFσ
    have hsub : Set.Icc τ σ ⊆ Set.Icc τ t₁ := Set.Icc_subset_Icc le_rfl hσ.2
    exact group_gap_cross_small hN hε hGm hGb hσ.1 (fun i => (hXc i).mono hsub)
      (fun i => (hVc i).mono hsub) (fun i t ht' => hX i t (hsub ht')) hBd0 hηBd
      (by positivity) hAK hAC S hgap (hres σ hσ hFσ)
  have hcrossI : IntervalIntegrable
      (fun s => ∑ i ∈ S, ∑ j ∈ Sᶜ, (N : ℝ)⁻¹ * ‖G (X i s - X j s)‖) volume τ t₁ := by
    have hint := group_pair_norm_intervalIntegrable hε hGm hGb ht hXc
    convert IntervalIntegrable.sum S (fun i _ =>
      IntervalIntegrable.sum Sᶜ (fun j _ => (hint i j).const_mul (N : ℝ)⁻¹)) using 1
    ext s; simp
  have hFc : ContinuousOn F (Set.Icc τ t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 hcrossI |>.mono_set
        (by rw [Set.uIcc_of_le ht]))
    rw [Set.uIcc_of_le ht] at h
    exact h
  have hF0 : F τ = 0 := intervalIntegral.integral_same
  have hall : ∀ σ ∈ Set.Icc τ t₁, F σ ≤ Bd / 2 := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    obtain ⟨σ', hσ', hFσ'⟩ := intermediate_value_Icc hσ.1
      (hFc.mono (Set.Icc_subset_Icc le_rfl hσ.2)) ⟨by rw [hF0]; linarith, hcon.le⟩
    have hσ'' : σ' ∈ Set.Icc τ t₁ := ⟨hσ'.1, hσ'.2.trans hσ.2⟩
    have := hsmall σ' hσ'' (by rw [hFσ']; linarith)
    rw [hFσ'] at this
    linarith
  exact hres t₁ ⟨ht, le_rfl⟩ ((hall t₁ ⟨ht, le_rfl⟩).trans (by linarith))

/-- **Bootstrap after the split** (rev3 L1556-1563): for `r ≥ 2`, given Lemma 13 for all sizes
`r' < r`, there are `A ≥ 0` and `K` such that if at time `τ` some velocity difference is
`≥ r A B_d`, `B_d ≥ η + ∫_τ^{t₁} ∑|b_i|`, then `|V_i(t) - V_i(τ)| ≤ K B_d` on `[τ, t₁]`.
Proof: `velocity_gap_split` (threshold `A B_d > 0`) and `group_split_bootstrap_of_gap`. -/
theorem group_split_bootstrap (C : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (IH : ∀ r', 1 ≤ r' → r' < r → ∃ Cr', GroupMotionAt C r' Cr') :
    ∃ A K : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
    ∀ G : Pos → Pos, Measurable G → (∀ y, G (-y) = -G y) →
    (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
    ∀ τ t₁ : ℝ, τ ≤ t₁ → ∀ X V b : Fin r → ℝ → Pos,
      (∀ i, IntervalIntegrable (b i) volume τ t₁) → (∀ s, ∑ j, b j s = 0) →
      (∀ i, ContinuousOn (X i) (Set.Icc τ t₁)) →
      (∀ i, ∀ t ∈ Set.Icc τ t₁, X i t = X i τ + ∫ s in τ..t, V i s) →
      (∀ i, ∀ t ∈ Set.Icc τ t₁, V i t = V i τ + ∫ s in τ..t,
          ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) →
      ∀ Bd : ℝ, ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + ∫ s in τ..t₁, ∑ j, ‖b j s‖ ≤ Bd →
      (∃ i j, (r : ℝ) * A * Bd ≤ ‖V i τ - V j τ‖) →
      ∀ i, ∀ t ∈ Set.Icc τ t₁, ‖V i t - V i τ‖ ≤ K * Bd := by
  obtain ⟨A, K, hA, hboot⟩ := group_split_bootstrap_of_gap C r hr IH
  refine ⟨A, K, hA.le, ?_⟩
  intro N hN ε hε G hGm hGodd hGb τ t₁ ht X V b hbi hb0 hXc hX hV Bd hBd hdiam
  obtain ⟨i₀, j₀, hij⟩ := hdiam
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hη : 0 < ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (mul_pos hN0 hε) _
  have hI : 0 ≤ ∫ s in τ..t₁, ∑ j, ‖b j s‖ :=
    intervalIntegral.integral_nonneg ht (fun s _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
  have hBd0 : 0 < Bd := by linarith
  obtain ⟨S, hi₀, hj₀, hgap⟩ := velocity_gap_split (fun k => V k τ) (mul_pos hA hBd0)
    (i₀ := i₀) (j₀ := j₀) (by rw [← mul_assoc]; exact hij)
  exact hboot N hN ε hε G hGm hGodd hGb τ t₁ ht X V b hbi hb0 hXc hX hV Bd hBd S ⟨i₀, hi₀⟩
    ⟨j₀, hj₀⟩ hgap

/-- **Induction step** (rev3 L1549-1563): Lemma 13 for all sizes `r' < r` gives the mean-zero case
for `r ≥ 2`.  With `B = η + ∫ ∑|b_i|` and `A, K` from `group_split_bootstrap`: if the velocity
diameter is `≥ r A B` at `t₀`, bootstrap from `t₀`; if it is `≤ r A B` at `t₀` and at `t`,
`group_diam_bound` gives `2 r A B`; otherwise bootstrap from the first time `τ` the diameter reaches
`r A B` (`group_first_hit`), adding `2 r A B` for `[t₀, τ]`.  `C_r = 2 r A + max K 0`. -/
theorem group_mean_zero_step (C : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (IH : ∀ r', 1 ≤ r' → r' < r → ∃ Cr', GroupMotionAt C r' Cr') :
    ∃ Cr, GroupMotionMeanZeroAt C r Cr := by
  obtain ⟨A, K, hA, hboot⟩ := group_split_bootstrap C r hr IH
  refine ⟨2 * r * A + max K 0, ?_⟩
  intro N hN ε hε G hGm hGodd hGb t₀ t₁ ht X V b hbi hb0 hXc hX hV i t ht'
  have hr1 : 1 ≤ r := by omega
  set B : ℝ := ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + ∫ s in t₀..t₁, ∑ j, ‖b j s‖ with hBdef
  have hnormi : IntervalIntegrable (fun s => ∑ j, ‖b j s‖) volume t₀ t₁ := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => (hbi j).norm) using 1
    ext s; simp
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ ∫ s in t₀..t₁, ∑ j, ‖b j s‖ :=
      intervalIntegral.integral_nonneg ht (fun s _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
    linarith
  have hK : K * B ≤ max K 0 * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
  have hK0 : 0 ≤ max K 0 * B := mul_nonneg (le_max_right _ _) hB0
  have hrA : 0 ≤ 2 * r * A * B := by positivity
  have hsum := group_sum_velocity_const hN hε hGm hGodd hGb ht hbi hb0 hXc hV
  obtain ⟨-, -, -, -, hVc⟩ := group_rebase hN hε hGm hGb ht ⟨le_rfl, ht⟩ hbi hXc hX hV
  have hgoal : 2 * r * A * B + K * B ≤ (2 * r * A + max K 0) * B := by nlinarith
  by_cases hA0 : ∃ i j, (r : ℝ) * A * B ≤ ‖V i t₀ - V j t₀‖
  · have := hboot N hN ε hε G hGm hGodd hGb t₀ t₁ ht X V b hbi hb0 hXc hX hV B le_rfl hA0 i t ht'
    nlinarith
  push Not at hA0
  have h0 : ∀ i j, ‖V i t₀ - V j t₀‖ ≤ r * A * B := fun i j => (hA0 i j).le
  by_cases hA1 : ∃ i j, (r : ℝ) * A * B ≤ ‖V i t - V j t‖
  · obtain ⟨τ, hτ, hτle, hτge⟩ := group_first_hit hr1 ht'.1
      (fun j => (hVc j).mono (Set.Icc_subset_Icc le_rfl ht'.2)) h0 hA1
    have hτ' : τ ∈ Set.Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht'.2⟩
    obtain ⟨hbi', hXc', hX', hV', -⟩ := group_rebase hN hε hGm hGb ht hτ' hbi hXc hX hV
    have hBτ : ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + ∫ s in τ..t₁, ∑ j, ‖b j s‖ ≤ B := by
      have : ∫ s in τ..t₁, ∑ j, ‖b j s‖ ≤ ∫ s in t₀..t₁, ∑ j, ‖b j s‖ :=
        intervalIntegral.integral_mono_interval hτ.1 hτ'.2 le_rfl
          (Filter.Eventually.of_forall (fun s => Finset.sum_nonneg (fun j _ => norm_nonneg _)))
          hnormi
      linarith
    have h2 := hboot N hN ε hε G hGm hGodd hGb τ t₁ hτ'.2 X V b hbi' hb0 hXc' hX' hV' B hBτ hτge
      i t ⟨hτ.2, ht'.2⟩
    have h3 := group_diam_bound hr1 ((hsum τ hτ').trans rfl) h0 hτle i
    have := norm_sub_le_norm_sub_add_norm_sub (V i t) (V i τ) (V i t₀)
    nlinarith
  · push Not at hA1
    have h3 := group_diam_bound hr1 (hsum t ht') h0 (fun i j => (hA1 i j).le) i
    nlinarith

/-- **Lemma 13, mean-zero case, for all `r`** (rev3 L1549-1563): strong induction on `r` from
`group_mean_zero_one`, `group_motion_at_of_mean_zero_at` and `group_mean_zero_step`. -/
theorem group_mean_zero_all (C : ℝ) : ∀ r : ℕ, 1 ≤ r → ∃ Cr, GroupMotionMeanZeroAt C r Cr := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rcases Nat.lt_or_ge r 2 with h | h
    · obtain rfl : r = 1 := by omega
      exact ⟨0, group_mean_zero_one C⟩
    · refine group_mean_zero_step C r h (fun r' hr' hlt => ?_)
      obtain ⟨Cr', hCr'⟩ := ih r' hlt hr'
      exact ⟨Cr', group_motion_at_of_mean_zero_at hr' hCr'⟩

end CoulombCutoff
