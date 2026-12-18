module

public import CoulombCutoff.Long.S5Paths.LowMid
public import CoulombCutoff.Long.S2Law.Forest

/-!
# rev3 §5.4: very slow partners at the global scales, ingredients (node B.5.9)

Decomposition of `slow_partners_global` (rev3 L1748-1750, L1752-1771): at a global scale
`(U, H, a, L_J) = (U, 1, 0, T)` the marks `Φ_0(Z₀) = Z₀` are i.i.d. `f_in dz`, the possible partners
of `i` are the `j` with `slowPoss (Z i) (Z j)` and a very slow encounter of `j` is
`slowRel (Z j) (Z k)` for some `k ≠ j`.  Three leaves:
* `slow_iid_count` (probabilistic, no flow): conditioning on `z_i` and Lemma `forest` (B.2.5);
  the partner `k = i` of `j` is handled by a binomial bound (`z_i` is fixed);
* `slow_global_data` (deterministic): `eq:pathtube` (`pathtube_bound`) at `t_0 = 0` gives the
  masses `A = C U min(U³,1) η²` of `slowPoss` and `π = C S⁴ η²` of `slowRel` for `μ = f_in dz`
  (`f_in ≤ (1 + C_g) g_0`), and the numerology of B.5.12 (`slow_Npi_std/ext`, `slow_pair_std/ext`)
  gives the hypotheses of Lemma `forest`;
* `slow_global_measurable`: the two relations are measurable (closed sets: continuity of the flow;
  proved).

Main declarations: `slowPoss`, `slowRel`, `slow_iid_count`, `slow_global_data`,
`slow_global_measurable`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- The possible-partner relation at the start `a = 0` and scale `(U, H, L_J)` (rev3 L1708-1712,
`eq:possible`, with `Φ_0 Z = Z`): `U/C_c ≤ d(z, z') ≤ C_c U` and `min_J |x_s(z) - x_s(z')| ≤ C_c H η`. -/
def slowPoss (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc U H LJ : ℝ) (z z' : Phase) : Prop :=
  U / Cc ≤ phaseDist z z' ∧ phaseDist z z' ≤ Cc * U ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * H * etaScale β N

/-- The very-slow-encounter relation at the start `a = 0` (rev3 L1752-1771): `d(z, z') ≤ C_c S`
and `min_J |x_s(z) - x_s(z')| ≤ C_c H η`.  Symmetric. -/
def slowRel (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc S H LJ : ℝ) (z z' : Phase) : Prop :=
  phaseDist z z' ≤ Cc * S ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * H * etaScale β N

/-- `slowRel` is symmetric. -/
theorem slowRel_symm (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc S H LJ : ℝ)
    (z z' : Phase) : slowRel φ β N Cc S H LJ z z' ↔ slowRel φ β N Cc S H LJ z' z := by
  have h1 : ∀ x y : Phase, phaseDist x y = phaseDist y x := fun x y => by
    unfold phaseDist; rw [norm_sub_rev x.1, norm_sub_rev x.2]
  have h2 : ∀ (s : ℝ) (x y : Phase), ‖refPos φ 0 s x - refPos φ 0 s y‖ =
      ‖refPos φ 0 s y - refPos φ 0 s x‖ := fun s x y => norm_sub_rev _ _
  unfold slowRel
  rw [h1 z z']
  simp only [h2 _ z z']

/-! ### Conditioning on `z_i` (leaf A) -/
theorem pi_cond {M : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (i : Fin (M + 1))
    (A : Set (Fin (M + 1) → Phase)) (hA : MeasurableSet A) (ε : ENNReal)
    (h : ∀ z : Phase, Measure.pi (fun _ : Fin M => μ) {Y | Fin.insertNth i z Y ∈ A} ≤ ε) :
    Measure.pi (fun _ : Fin (M + 1) => μ) A ≤ ε := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => μ) i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => Phase) i with he
  have hset : MeasurableSet (e.symm ⁻¹' A) := e.symm.measurable hA
  have e1 : Measure.pi (fun _ : Fin (M + 1) => μ) A =
      (μ.prod (Measure.pi fun _ : Fin M => μ)) (e.symm ⁻¹' A) := by
    rw [← hmp.symm.measure_preimage hA.nullMeasurableSet]
  rw [e1, Measure.prod_apply hset]
  calc ∫⁻ z, (Measure.pi fun _ : Fin M => μ) (Prod.mk z ⁻¹' (e.symm ⁻¹' A)) ∂μ
      ≤ ∫⁻ z, ε ∂μ := lintegral_mono fun z => by
        have : Prod.mk z ⁻¹' (e.symm ⁻¹' A) = {Y | Fin.insertNth i z Y ∈ A} := by
          ext Y; simp [he]
        rw [this]; exact h z
    _ = ε := by simp



open Classical in
theorem pi_count_ge {M : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (T : Set Phase) (m : ℕ) :
    Measure.pi (fun _ : Fin M => μ)
        {Y | m ≤ (Finset.univ.filter (fun a : Fin M => Y a ∈ T)).card} ≤
      (M.choose m : ENNReal) * (μ T) ^ m := by
  have hsub : {Y : Fin M → Phase | m ≤ (Finset.univ.filter (fun a : Fin M => Y a ∈ T)).card} ⊆
      ⋃ A ∈ Finset.powersetCard m (Finset.univ : Finset (Fin M)),
        Set.pi Set.univ (fun a => if a ∈ A then T else Set.univ) := by
    intro Y hY
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter (fun a : Fin M => Y a ∈ T))
      (n := m) hY
    refine Set.mem_biUnion (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hAc⟩) ?_
    intro a _
    by_cases ha : a ∈ A
    · simp only [ha, ite_true]; exact (Finset.mem_filter.1 (hA ha)).2
    · simp [ha]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ A ∈ Finset.powersetCard m (Finset.univ : Finset (Fin M)),
      Measure.pi (fun _ : Fin M => μ) (Set.pi Set.univ (fun a => if a ∈ A then T else Set.univ)) =
        (μ T) ^ m := by
    intro A hA
    rw [Measure.pi_pi]
    have hc := (Finset.mem_powersetCard.1 hA).2
    calc ∏ a, μ (if a ∈ A then T else Set.univ) = ∏ a, (if a ∈ A then μ T else 1) := by
          refine Finset.prod_congr rfl fun a _ => ?_
          by_cases ha : a ∈ A <;> simp [ha]
      _ = (μ T) ^ m := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

open Classical in
/-- measurability of the count event -/
theorem measurableSet_slow_count {n : ℕ} (Poss Rel : Phase → Phase → Prop)
    (hP : MeasurableSet {q : Phase × Phase | Poss q.1 q.2})
    (hR : MeasurableSet {q : Phase × Phase | Rel q.1 q.2}) (i : Fin n) (u : ℝ) :
    MeasurableSet {Z : Fin n → Phase | u < ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧
      Poss (Z i) (Z j) ∧ ∃ k, k ≠ j ∧ Rel (Z j) (Z k))).card : ℝ)} := by
  have hpair : ∀ j k : Fin n, Measurable (fun Z : Fin n → Phase => (Z j, Z k)) := fun j k =>
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  have hj : ∀ j : Fin n, MeasurableSet {Z : Fin n → Phase | j ≠ i ∧
      Poss (Z i) (Z j) ∧ ∃ k, k ≠ j ∧ Rel (Z j) (Z k)} := by
    intro j
    have h1 : MeasurableSet {Z : Fin n → Phase | Poss (Z i) (Z j)} := hpair i j hP
    have h2 : MeasurableSet {Z : Fin n → Phase | ∃ k, k ≠ j ∧ Rel (Z j) (Z k)} := by
      have : {Z : Fin n → Phase | ∃ k, k ≠ j ∧ Rel (Z j) (Z k)} =
          ⋃ k : Fin n, {Z | k ≠ j ∧ Rel (Z j) (Z k)} := by ext Z; simp
      rw [this]
      refine MeasurableSet.iUnion fun k => ?_
      by_cases hk : k ≠ j
      · have : {Z : Fin n → Phase | k ≠ j ∧ Rel (Z j) (Z k)} =
            {Z : Fin n → Phase | Rel (Z j) (Z k)} := by ext Z; simp [hk]
        rw [this]; exact hpair j k hR
      · have : {Z : Fin n → Phase | k ≠ j ∧ Rel (Z j) (Z k)} = ∅ := by ext Z; simp [hk]
        rw [this]; exact MeasurableSet.empty
    by_cases hji : j ≠ i
    · have : {Z : Fin n → Phase | j ≠ i ∧ Poss (Z i) (Z j) ∧ ∃ k, k ≠ j ∧ Rel (Z j) (Z k)} =
          {Z : Fin n → Phase | Poss (Z i) (Z j)} ∩
            {Z : Fin n → Phase | ∃ k, k ≠ j ∧ Rel (Z j) (Z k)} := by ext Z; simp [hji]
      rw [this]; exact h1.inter h2
    · have : {Z : Fin n → Phase | j ≠ i ∧ Poss (Z i) (Z j) ∧ ∃ k, k ≠ j ∧ Rel (Z j) (Z k)} =
          ∅ := by ext Z; simp [hji]
      rw [this]; exact MeasurableSet.empty
  have hm : Measurable (fun Z : Fin n → Phase => ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧
      Poss (Z i) (Z j) ∧ ∃ k, k ≠ j ∧ Rel (Z j) (Z k))).card : ℝ)) := by
    simp_rw [Finset.card_filter]
    push_cast
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hj j) measurable_const measurable_const
  exact measurableSet_lt measurable_const hm



open Classical in
theorem slow_section_sub {M : ℕ} (Poss Rel : Phase → Phase → Prop) (i : Fin (M + 1)) (z : Phase)
    (T S : Set Phase) (hT : ∀ z', z' ∈ T ↔ Poss z z' ∧ Rel z' z) (hS : ∀ z', z' ∈ S ↔ Poss z z')
    (Y : Fin M → Phase) (u : ℝ)
    (h : u < ((Finset.univ.filter (fun j : Fin (M + 1) => j ≠ i ∧
      Poss ((Fin.insertNth i z Y : Fin (M + 1) → Phase) i) ((Fin.insertNth i z Y : Fin (M + 1) → Phase) j) ∧
      ∃ k, k ≠ j ∧ Rel ((Fin.insertNth i z Y : Fin (M + 1) → Phase) j)
        ((Fin.insertNth i z Y : Fin (M + 1) → Phase) k))).card : ℝ)) :
    u / 2 < ((Finset.univ.filter (fun a : Fin M => Y a ∈ T)).card : ℝ) ∨
    u / 2 < ((Finset.univ.filter (fun a : Fin M => Y a ∈ S ∧
      ∃ b, b ≠ a ∧ Rel (Y a) (Y b))).card : ℝ) := by
  set F₁ := Finset.univ.filter (fun a : Fin M => Y a ∈ T) with hF₁
  set F₂ := Finset.univ.filter (fun a : Fin M => Y a ∈ S ∧
      ∃ b, b ≠ a ∧ Rel (Y a) (Y b)) with hF₂
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine absurd h (not_lt.2 ?_)
  have hsub : Finset.univ.filter (fun j : Fin (M + 1) => j ≠ i ∧
      Poss ((Fin.insertNth i z Y : Fin (M + 1) → Phase) i) ((Fin.insertNth i z Y : Fin (M + 1) → Phase) j) ∧
      ∃ k, k ≠ j ∧ Rel ((Fin.insertNth i z Y : Fin (M + 1) → Phase) j)
        ((Fin.insertNth i z Y : Fin (M + 1) → Phase) k)) ⊆ (F₁ ∪ F₂).image i.succAbove := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hji, hP, k, hkj, hR⟩ := hj
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hji
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hP
    rw [Finset.mem_image]
    refine ⟨a, ?_, rfl⟩
    rw [Finset.mem_union]
    by_cases hki : k = i
    · subst hki
      left
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hR
      simp only [hF₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hT _).2 ⟨hP, hR⟩
    · right
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hki
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hR
      simp only [hF₂, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hS _).2 hP, b, fun hba => hkj (by rw [hba]), hR⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_union_le F₁ F₂))
  have hc' : ((Finset.univ.filter (fun j : Fin (M + 1) => j ≠ i ∧
      Poss ((Fin.insertNth i z Y : Fin (M + 1) → Phase) i) ((Fin.insertNth i z Y : Fin (M + 1) → Phase) j) ∧
      ∃ k, k ≠ j ∧ Rel ((Fin.insertNth i z Y : Fin (M + 1) → Phase) j)
        ((Fin.insertNth i z Y : Fin (M + 1) → Phase) k))).card : ℝ) ≤ F₁.card + F₂.card := by
    exact_mod_cast hc
  linarith


open Classical in
/-- The `i`-partner part: at least `⌈u/2⌉` of the `M` other marks lie in `T` (a set of mass `≤ π`,
with `M π ≤ N^{-c₁}`) with probability `≤ exp(-α u log N)`. -/
theorem slow_part_pairs {M : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (T : Set Phase)
    {π c₁ α u Nr : ℝ} (hπ : 0 ≤ π) (hT : μ T ≤ ENNReal.ofReal π) (hu : 0 ≤ u) (hc₁ : 0 < c₁)
    (hαc : α ≤ c₁ / 2) (hN0 : 0 < Nr) (hN1 : 1 ≤ Nr) (h2 : (M : ℝ) * π ≤ Nr ^ (-c₁)) :
    Measure.pi (fun _ : Fin M => μ)
        {Y | ⌈u / 2⌉₊ ≤ (Finset.univ.filter (fun a : Fin M => Y a ∈ T)).card} ≤
      ENNReal.ofReal (Real.exp (-(α * u * Real.log Nr))) := by
  have hlogN : 0 ≤ Real.log Nr := Real.log_nonneg hN1
  refine (pi_count_ge μ T ⌈u / 2⌉₊).trans ?_
  have hchoose : ((M.choose ⌈u / 2⌉₊ : ℕ) : ENNReal) ≤ ((M ^ ⌈u / 2⌉₊ : ℕ) : ENNReal) := by
    exact_mod_cast Nat.choose_le_pow M ⌈u / 2⌉₊
  refine (mul_le_mul' hchoose (pow_le_pow_left hT _)).trans ?_
  rw [← ENNReal.ofReal_pow hπ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h1 : (M : ℝ) ^ ⌈u / 2⌉₊ * π ^ ⌈u / 2⌉₊ = ((M : ℝ) * π) ^ ⌈u / 2⌉₊ := (mul_pow _ _ _).symm
  rw [h1]
  have h3 : ((M : ℝ) * π) ^ ⌈u / 2⌉₊ ≤ (Nr ^ (-c₁)) ^ ⌈u / 2⌉₊ :=
    pow_le_pow_left₀ (by positivity) h2 _
  refine h3.trans ?_
  rw [Real.rpow_def_of_pos hN0, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  have hm : u / 2 ≤ (⌈u / 2⌉₊ : ℝ) := Nat.le_ceil _
  have : α * u ≤ c₁ * (u / 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hlogN, mul_le_mul_of_nonneg_left hm
    (mul_nonneg hc₁.le hlogN)]

/-- Numerics for the forest hypotheses (with `N → M = N - 1`, `c₂ → c₂/2`, `u → u/2`). -/
theorem slow_forest_numerics {M : ℕ} {c₁ c₂ b π u Nr : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hb : 0 ≤ b) (hπ : 0 ≤ π) (hu : 2 ≤ u) (hM0 : 0 < (M : ℝ)) (hNM : Nr = (M : ℝ) + 1)
    (hNc2 : 2 ≤ Nr ^ (c₂ / 2)) (hNπ : Nr * π ≤ Nr ^ (-c₁))
    (hNbπ : Nr ^ 2 * b * π ≤ Nr ^ (-c₂) * u) :
    (M : ℝ) * π ≤ (M : ℝ) ^ (-c₁) ∧ (M : ℝ) ^ 2 * b * π ≤ (M : ℝ) ^ (-(c₂ / 2)) * (u / 2) := by
  have hN0 : 0 < Nr := by rw [hNM]; linarith
  have hMN' : (M : ℝ) ≤ Nr := by rw [hNM]; linarith
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (y := Nr) hM0 hMN'
      (by linarith : -c₁ ≤ 0))
    refine le_trans ?_ hNπ
    rw [hNM]; nlinarith
  · have hx : Nr ^ (-(c₂ / 2)) * Nr ^ (c₂ / 2) = 1 := by
      rw [← Real.rpow_add hN0]; simp
    have hxx : Nr ^ (-c₂) = Nr ^ (-(c₂ / 2)) * Nr ^ (-(c₂ / 2)) := by
      rw [← Real.rpow_add hN0]; ring_nf
    have hx0 : 0 < Nr ^ (-(c₂ / 2)) := Real.rpow_pos_of_pos hN0 _
    have hxM : Nr ^ (-(c₂ / 2)) ≤ (M : ℝ) ^ (-(c₂ / 2)) :=
      Real.rpow_le_rpow_of_nonpos (y := Nr) hM0 hMN' (by linarith [half_pos hc₂])
    have h1 : (M : ℝ) ^ 2 * b * π ≤ Nr ^ 2 * b * π := by
      rw [hNM]
      have : 0 ≤ b * π := mul_nonneg hb hπ
      nlinarith
    have h2 : Nr ^ (-c₂) * u ≤ Nr ^ (-(c₂ / 2)) * (u / 2) := by
      rw [hxx]
      have : 2 * Nr ^ (-(c₂ / 2)) ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ u)]
    have h3 : Nr ^ (-(c₂ / 2)) * (u / 2) ≤ (M : ℝ) ^ (-(c₂ / 2)) * (u / 2) :=
      mul_le_mul_of_nonneg_right hxM (by linarith)
    linarith

/-- Final combination of the two exponentials. -/
theorem slow_exp_combine {α u L e : ℝ} (hα0 : 0 < α) (hu : 2 ≤ u) (hL : 0 ≤ L)
    (hN : 2 ≤ Real.exp (α * L)) (he : e = Real.exp (-(α * u * L))) :
    e + e ≤ Real.exp (-(α / 2 * u * L)) := by
  have h1 : (2 : ℝ) ≤ Real.exp ((α / 2) * u * L) := by
    calc (2 : ℝ) ≤ Real.exp (α * L) := hN
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hα0.le hL])
  have h2 : Real.exp (-(α / 2 * u * L)) * Real.exp ((α / 2) * u * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : e = Real.exp (-(α / 2 * u * L)) * Real.exp (-(α / 2 * u * L)) := by
    rw [he, ← Real.exp_add]; congr 1; ring
  have hp := Real.exp_pos (-(α / 2 * u * L))
  rw [h3]
  generalize Real.exp (-(α / 2 * u * L)) = x at *
  generalize Real.exp ((α / 2) * u * L) = y at *
  have : 2 * x ≤ 1 := by nlinarith
  nlinarith

/-- **Leaf A (risk M): conditioning on `z_i` and Lemma `forest`** (rev3 L1752-1771; B.2.5).
For i.i.d. marks `Z_1, …, Z_N ∼ μ` and a fixed label `i`: the number of `j ≠ i` with
`Poss (Z i) (Z j)` (the possible partners of `i`) that have a very slow encounter, i.e.
`Rel (Z j) (Z k)` for some `k ≠ j` (`k = i` allowed), exceeds `u ≥ 2` with probability
`≤ exp(-c u log N)`, provided `μ {Poss z ·} ≤ b`, `μ {Rel z ·} ≤ π`, `N π ≤ N^{-c₁}`,
`N² b π ≤ N^{-c₂} u`.

Informal proof: condition on `Z i = z` (Fubini for `Measure.pi`, reindex the other `N - 1` marks by
`Fin (N - 1)`).  The count is at most `c₁' + c₂'` where `c₂'` counts the `j` with
`Z j ∈ S = {Poss z ·}` and a partner `k ∉ {i, j}`: `forest_lemma_general` with the set `S`
(`μ S ≤ b`), the relation `Rel` (`μ {Rel z' ·} ≤ π`), `N - 1` marks and the threshold `u/2` (the
hypotheses `N π ≤ N^{-c₁}`, `N² b π ≤ N^{-c₂} u` degrade by constants absorbed in `c₁, c₂`) gives
`e^{-c' (u/2) log N}`; and `c₁'` counts the `j` with `Z j ∈ S ∩ {Rel · z}` (a set of mass `≤ π`):
`P(c₁' ≥ m) ≤ C(N, m) π^m ≤ (N π)^m ≤ N^{-c₁ m}`, `m = ⌈u/2⌉`.  Add the two bounds
(`N` large). -/
theorem slow_iid_count {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (Poss Rel : Phase → Phase → Prop), MeasurableSet {q : Phase × Phase | Poss q.1 q.2} →
      MeasurableSet {q : Phase × Phase | Rel q.1 q.2} → (∀ z z', Rel z z' ↔ Rel z' z) →
      ∀ b π u : ℝ, 0 ≤ b → 0 ≤ π → 2 ≤ u → (∀ z, μ {z' | Poss z z'} ≤ ENNReal.ofReal b) →
      (∀ z, μ {z' | Rel z z'} ≤ ENNReal.ofReal π) →
      (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) → (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * u →
      ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ)
          {Z | u < ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ Poss (Z i) (Z j) ∧
              ∃ k, k ≠ j ∧ Rel (Z j) (Z k))).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(c * u * Real.log N))) := by
  obtain ⟨c', hc', N', hF⟩ := forest_lemma_general hc₁ (half_pos hc₂)
  set α : ℝ := min (c₁ / 2) (c' / 4) with hα
  have hα0 : 0 < α := lt_min (by positivity) (by positivity)
  have hαc₁ : α ≤ c₁ / 2 := min_le_left _ _
  have hαc' : α ≤ c' / 4 := min_le_right _ _
  refine ⟨α / 2, by positivity, max (N' + 1) (max 4 (max ⌈(2 : ℝ) ^ (1 / α)⌉₊ ⌈(2 : ℝ) ^ (2 / c₂)⌉₊)),
    ?_⟩
  intro N hN μ _ Poss Rel hPm hRm hsym b π u hb hπ hu hμP hμR hNπ hNbπ i
  have hN'1 : N' + 1 ≤ N := (le_max_left _ _).trans hN
  have hN4 : 4 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNa : ⌈(2 : ℝ) ^ (1 / α)⌉₊ ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hNc : ⌈(2 : ℝ) ^ (2 / c₂)⌉₊ ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hNr4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN0 : (0 : ℝ) < N := by linarith
  have hNα : (2 : ℝ) ≤ (N : ℝ) ^ α := by
    have h1 : (2 : ℝ) ^ (1 / α) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNa)
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp; simp
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
  have hNc2 : (2 : ℝ) ≤ (N : ℝ) ^ (c₂ / 2) := by
    have h1 : (2 : ℝ) ^ (2 / c₂) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
    calc (2 : ℝ) = ((2 : ℝ) ^ (2 / c₂)) ^ (c₂ / 2) := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp; simp
      _ ≤ (N : ℝ) ^ (c₂ / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hNM : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
  have hM3 : (3 : ℝ) ≤ M := by
    have : 3 ≤ M := by omega
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := by linarith
  set Nr : ℝ := ((M + 1 : ℕ) : ℝ) with hNr
  have hlogN : 0 ≤ Real.log Nr := Real.log_nonneg (by linarith)
  have hlogM : Real.log Nr ≤ 2 * Real.log (M : ℝ) := by
    rw [← Real.log_rpow hM0]
    refine Real.log_le_log hN0 ?_
    rw [hNM, show ((M : ℝ) ^ (2 : ℝ)) = (M : ℝ) ^ 2 by norm_cast]; nlinarith
  -- the common exponential bound
  set e : ℝ := Real.exp (-(α * u * Real.log Nr)) with he
  have hA := measurableSet_slow_count Poss Rel hPm hRm i u
  have hMπN : (M : ℝ) * π ≤ Nr ^ (-c₁) := le_trans (by rw [hNM]; nlinarith) hNπ
  obtain ⟨hMNπ, hMNb⟩ := slow_forest_numerics (M := M) hc₁ hc₂ hb hπ hu hM0 hNM hNc2 hNπ hNbπ
  refine (pi_cond μ i _ hA (ENNReal.ofReal e + ENNReal.ofReal e) ?_).trans ?_
  · intro z
    obtain ⟨T, hT⟩ : ∃ T : Set Phase, ∀ z', z' ∈ T ↔ Poss z z' ∧ Rel z' z :=
      ⟨{z' | Poss z z' ∧ Rel z' z}, fun _ => Iff.rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : Set Phase, ∀ z', z' ∈ S ↔ Poss z z' := ⟨{z' | Poss z z'}, fun _ => Iff.rfl⟩
    have hSeq : S = {z' | Poss z z'} := Set.ext hS
    have hsub : {Y : Fin M → Phase | Fin.insertNth i z Y ∈
        {Z : Fin (M + 1) → Phase | u < ((Finset.univ.filter (fun j : Fin (M + 1) => j ≠ i ∧
          Poss (Z i) (Z j) ∧ ∃ k, k ≠ j ∧ Rel (Z j) (Z k))).card : ℝ)}} ⊆
        {Y | ⌈u / 2⌉₊ ≤ (Finset.univ.filter (fun a : Fin M => Y a ∈ T)).card} ∪
        {Y | u / 2 ≤ ((Finset.univ.filter (fun a : Fin M => Y a ∈ S ∧
          ∃ b, b ≠ a ∧ Rel (Y a) (Y b))).card : ℝ)} := by
      intro Y hY
      have := slow_section_sub Poss Rel i z T S hT hS Y u hY
      rcases this with h1 | h2
      · left
        exact Nat.ceil_le.2 (by exact_mod_cast h1.le)
      · right
        exact h2.le
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · have hμT : μ T ≤ ENNReal.ofReal π := by
        refine (measure_mono ?_).trans (hμR z)
        intro z' hz'
        exact (hsym z z').2 ((hT z').1 hz').2
      have hu0 : 0 ≤ u := by linarith
      have hNr1 : 1 ≤ Nr := by linarith
      exact slow_part_pairs (M := M) (u := u) (Nr := Nr) μ T hπ hμT hu0 hc₁ hαc₁ hN0 hNr1 hMπN
    · have hSm : MeasurableSet S := by rw [hSeq]; exact measurable_prodMk_left hPm
      have hu2 : 1 ≤ u / 2 := by linarith
      have hMN : N' ≤ M := by omega
      have := hF M hMN μ S Rel hSm hRm hsym b π (u / 2) hb hπ hu2 (by rw [hSeq]; exact hμP z) hμR hMNπ hMNb
      refine this.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have hlM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
      have h1 : α * u * Real.log Nr ≤ (c' / 4) * u * (2 * Real.log (M : ℝ)) := by
        have := mul_le_mul hαc' hlogM hlogN (by positivity : (0 : ℝ) ≤ c' / 4)
        nlinarith
      linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine slow_exp_combine hα0 hu hlogN ?_ he
    calc (2 : ℝ) ≤ Nr ^ α := hNα
      _ = Real.exp (α * Real.log Nr) := by rw [Real.rpow_def_of_pos hN0]; ring_nf

/-! ### The masses and the numerology (leaf B) -/

/-- The `f_in dz`-mass of the phase ball of radius `C_c W₀` around `z` in which the reference path
comes within `C_c η` of that of `z` during `[0, T]` is `≤ K W₀⁴ η²` (`eq:pathtube` at `t₀ = 0`,
`H = 1`, `L_J = T`, `e = 0`; `W₀ ≥ η`; `f_in ≤ (1 + C_g) g_0`). -/
theorem slow_ball_mass {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ}
    {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) {Cc : ℝ} (hCc : 1 ≤ Cc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → ∀ (z : Phase) (W₀ : ℝ), etaScale β N ≤ W₀ →
        initialMeasure fin {z' | phaseDist z z' ≤ Cc * W₀ ∧ ∃ s ∈ Set.Icc (0 : ℝ) T,
            ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * 1 * etaScale β N} ≤
          ENNReal.ofReal (K * (W₀ ^ 4 * etaScale β N ^ 2)) := by
  have hT := hP.T_pos
  set Cp : ℝ := max Cc (max T 1) with hCp
  have hCp1 : 1 ≤ Cp := hCc.trans (le_max_left _ _)
  have hCcp : Cc ≤ Cp := le_max_left _ _
  have hTp : T ≤ Cp := (le_max_left T 1).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := pathtube_bound ω T β c C₀ κ χ W n fin ϕ Cg hP Cp hCp1
  have hCg := hP.moll_const.1
  refine ⟨(1 + Cg) * max C 0 * Cc ^ 2, by positivity, fun f φ N Kε hsol z W₀ hW₀ => ?_⟩
  have hN1 : 1 ≤ N := by have := hsol.two_le; omega
  have hη0 : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    exact Real.rpow_pos_of_pos (by positivity) _
  have hW0 : 0 < W₀ := lt_of_lt_of_le hη0 hW₀
  refine (midAux_initial_le hP.datum hP.moll_const hN1 hsol.char _).trans ?_
  have hsub : {z' | phaseDist z z' ≤ Cc * W₀ ∧ ∃ s ∈ Set.Icc (0 : ℝ) T,
        ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * 1 * etaScale β N} ⊆
      {z' | phaseDist z z' ≤ Cp * W₀ ∧ ∃ s ∈ Set.Icc (0 : ℝ) T,
        ‖refPos φ 0 s z + (fun _ => (0 : Pos)) s - refPos φ 0 s z'‖ ≤ Cc * 1 * etaScale β N} := by
    rintro z' ⟨h1, s, hs, h⟩
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hCcp hW0.le), s, hs, ?_⟩
    simpa using h
  have hmeas := hC f φ N Kε hsol 0 ⟨le_refl _, hT.le⟩ 1 T W₀ (Cc * 1 * etaScale β N) one_pos le_rfl
    hT.le (by linarith [mul_one Cp]) (by simp) hW₀ (by positivity)
    (by
      calc Cc * 1 * etaScale β N ≤ Cp * W₀ := by
            rw [mul_one]; exact mul_le_mul hCcp hW₀ hη0.le (by linarith)
        _ = Cp * 1 * W₀ := by ring) z (fun _ => 0) rfl (fun s s' => by simp; positivity)
  refine (mul_le_mul_right (measure_mono hsub |>.trans hmeas) _).trans ?_
  rw [← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm : min (W₀ ^ 3) 1 ≤ W₀ ^ 3 := min_le_left _ _
  have hC0 : C ≤ max C 0 := le_max_left _ _
  have hC00 : 0 ≤ max C 0 := le_max_right _ _
  have hq : 0 ≤ W₀ * (Cc * 1 * etaScale β N) ^ 2 := by positivity
  have hmin0 : 0 ≤ min (W₀ ^ 3) 1 := le_min (by positivity) zero_le_one
  have inner : C * 1 * W₀ * min (W₀ ^ 3) 1 * (Cc * 1 * etaScale β N) ^ 2 ≤
      max C 0 * (W₀ * W₀ ^ 3 * (Cc * 1 * etaScale β N) ^ 2) := by
    have e1 : C * 1 * W₀ * min (W₀ ^ 3) 1 * (Cc * 1 * etaScale β N) ^ 2 =
        C * (min (W₀ ^ 3) 1 * (W₀ * (Cc * 1 * etaScale β N) ^ 2)) := by ring
    have e2 : max C 0 * (W₀ * W₀ ^ 3 * (Cc * 1 * etaScale β N) ^ 2) =
        max C 0 * (W₀ ^ 3 * (W₀ * (Cc * 1 * etaScale β N) ^ 2)) := by ring
    rw [e1, e2]
    calc C * (min (W₀ ^ 3) 1 * (W₀ * (Cc * 1 * etaScale β N) ^ 2))
        ≤ max C 0 * (min (W₀ ^ 3) 1 * (W₀ * (Cc * 1 * etaScale β N) ^ 2)) :=
          mul_le_mul_of_nonneg_right hC0 (mul_nonneg hmin0 hq)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hq) hC00
  calc (1 + Cg) * (C * 1 * W₀ * min (W₀ ^ 3) 1 * (Cc * 1 * etaScale β N) ^ 2)
      ≤ (1 + Cg) * (max C 0 * (W₀ * W₀ ^ 3 * (Cc * 1 * etaScale β N) ^ 2)) :=
        mul_le_mul_of_nonneg_left inner (by linarith)
    _ = _ := by ring



theorem slow_global_exp {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {k : ℕ} {U : ℝ} (hU : U = lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k)
    (hUR : U ≤ (rangeOf β).Rsc N) :
    0 < etaScale β N ∧ 0 < U ∧ etaScale β N ≤ U ∧
      etaScale β N ≤ (rangeOf β).Sslow β N 1 U ∧ 0 < (rangeOf β).Sslow β N 1 U ∧
      (N : ℝ) * ((rangeOf β).Sslow β N 1 U ^ 4 * etaScale β N ^ 2) ≤ lScale N ^ (-7 : ℝ) ∧
      (N : ℝ) ^ 2 * (U ^ 4 * etaScale β N ^ 2) * ((rangeOf β).Sslow β N 1 U ^ 4 * etaScale β N ^ 2) ≤
        lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N 1 U := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨-, hU0, -, -, z0, z1, -, hrel⟩ := scale_exponents (T := 1) (Δ := 1) (a := 0) (LJ := 1) hr hN
    (Or.inl ⟨rfl, rfl, rfl, ⟨k, hU⟩, hUR⟩ : IsPathScale (rangeOf β) N 1 1 U 1 0 1)
  have hR1 : (rangeOf β).Rsc N ≤ 1 := by
    unfold PathRange.Rsc
    refine Real.rpow_le_one_of_one_le_of_nonpos hL.le ?_
    rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
  have hU1 : U ≤ 1 := hUR.trans hR1
  have hmin : min U 1 = U := min_eq_left hU1
  have hh : hExpo N 1 = 0 := by simp [hExpo]
  set z := (rangeOf β).zStar N 1 U with hz
  have hUz : U = lScale N ^ (-(z + (rangeOf β).zOff)) := by
    rw [hh, hmin] at hrel
    have : Real.logb (lScale N) U = -(z + (rangeOf β).zOff) := by linarith
    rw [← this, Real.rpow_logb hL0 hL.ne' hU0]
  have hη : etaScale β N = lScale N ^ (-QExp β) := etaScale_eq β (by omega)
  have hθ : (rangeOf β).theta N 1 U = (rangeOf β).thetaE 0 z := by
    rw [PathRange.theta_eq, hh]
  have hS : (rangeOf β).Sslow β N 1 U = lScale N ^ (-QExp β + (rangeOf β).thetaE 0 z + deltaPath) := by
    unfold PathRange.Sslow
    rw [hη, hθ, ← Real.rpow_add hL0]; congr 1; ring
  have hM : (rangeOf β).Mcal N 1 U = lScale N ^ ((rangeOf β).eP - z) := by
    unfold PathRange.Mcal PathRange.Pcal
    rw [max_eq_right hU1, mul_one, ← Real.rpow_add hL0]; congr 1
  -- the exponent inequalities
  have key : 42 - 2 * QExp β + 4 * (-QExp β + (rangeOf β).thetaE 0 z + deltaPath) ≤ -7 ∧
      84 + 4 * (-(z + (rangeOf β).zOff)) - 2 * QExp β +
        (-2 * QExp β + 4 * (-QExp β + (rangeOf β).thetaE 0 z + deltaPath)) -
        ((rangeOf β).eP - z) ≤ -6 ∧
      (rangeOf β).eSlow ≤ QExp β ∧ 0 ≤ (rangeOf β).thetaE 0 z + deltaPath := by
    rcases hr with hr | hr
    · have hβ' : β ≤ 67 / 120 := by
        by_contra hb
        have he : rangeOf β = extRange := by simp [rangeOf, hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_std hβ.1 hβ'
      rw [hr] at z1 hz ⊢
      have z1' : z ≤ 0.47 := by norm_num [stdRange] at z1; linarith
      have hs : StdExp (QExp β) 0 z := ⟨q0, q1, le_refl _, by norm_num, z0, z1'⟩
      have e1 := slow_Npi_std hs
      have e2 := slow_pair_std hs (u := -(z + stdRange.zOff))
        (by rw [min_eq_left (by norm_num [stdRange]; linarith)]; ring)
      rw [min_eq_left (by norm_num [stdRange]; linarith), max_eq_right (by norm_num [stdRange]; linarith)] at e2
      simp only [PathRange.thetaE, stdRange, deltaPath] at e1 e2 ⊢
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hβ' : 67 / 120 < β := by
        by_contra hb
        have he : rangeOf β = stdRange := by simp [rangeOf, not_lt.mp hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_ext hβ' hβ.2
      rw [hr] at z1 hz ⊢
      have z1' : z ≤ 0.75 := by norm_num [extRange] at z1; linarith
      have hs : ExtExp (QExp β) 0 z := ⟨q0, q1, le_refl _, by norm_num, z0, z1'⟩
      have e1 := slow_Npi_ext hs
      have e2 := slow_pair_ext hs (u := -(z + extRange.zOff))
        (by rw [min_eq_left (by norm_num [extRange]; linarith)]; ring)
      rw [min_eq_left (by norm_num [extRange]; linarith), max_eq_right (by norm_num [extRange]; linarith)] at e2
      simp only [PathRange.thetaE, extRange, deltaPath] at e1 e2 ⊢
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hp : ∀ (a : ℝ) (n : ℕ), (lScale N ^ a) ^ n = lScale N ^ (a * n) := fun a n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul hN0.le]; norm_num
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hpos : ∀ x : ℝ, 0 < lScale N ^ x := fun x => Real.rpow_pos_of_pos hL0 x
  set s : ℝ := -QExp β + (rangeOf β).thetaE 0 z + deltaPath with hs
  refine ⟨by rw [hη]; exact hpos _, hU0, ?_, ?_, by rw [hS]; exact hpos _, ?_, ?_⟩
  · have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc etaScale β N = lScale N ^ (-QExp β) := hη
      _ ≤ lScale N ^ (-(rangeOf β).eSlow) := mono _ _ (by linarith)
      _ ≤ U := by
        rw [hU]; exact le_mul_of_one_le_right (hpos _).le h2k
  · rw [hS, hη]; exact mono _ _ (by linarith)
  · calc (N : ℝ) * ((rangeOf β).Sslow β N 1 U ^ 4 * etaScale β N ^ 2)
        = lScale N ^ (42 + (s * (4 : ℕ) + (-QExp β) * (2 : ℕ))) := by
          rw [hS, hη, hp, hp, ← Real.rpow_add hL0, hNL, ← Real.rpow_add hL0]
      _ ≤ lScale N ^ (-7 : ℝ) := mono _ _ (by push_cast; linarith)
  · calc (N : ℝ) ^ 2 * (U ^ 4 * etaScale β N ^ 2) * ((rangeOf β).Sslow β N 1 U ^ 4 * etaScale β N ^ 2)
        = lScale N ^ (84 + ((-(z + (rangeOf β).zOff)) * (4 : ℕ) + (-QExp β) * (2 : ℕ) +
            (s * (4 : ℕ) + (-QExp β) * (2 : ℕ)))) := by
          rw [hS, hη, hUz, hNL]
          simp only [hp, ← Real.rpow_add hL0]
          congr 1; push_cast; ring
      _ ≤ lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N 1 U := by
          rw [hM, ← Real.rpow_add hL0]
          exact mono _ _ (by push_cast; linarith)

/-- **Leaf B (risk M): the masses `A, π` and the numerology** (rev3 L1752-1774; B.5.9, B.5.12).
For the datum there are exponents `c₁, c₂ > 0` and `N₁` such that for every global scale
`(U, 1, 0, T)` the `f_in dz`-masses of the relations `slowPoss` and `slowRel` (with `S = Sslow`)
are `≤ b`, `≤ π` with `N π ≤ N^{-c₁}` and `N² b π ≤ N^{-c₂} C_c ℳ`.

Informal proof: `f_in ≤ (1 + C_g) g_0` (`referenceDensity_bounds`, `g_0 ≥ f_in/(1 + C_g/N)`), so by
`pathtube_bound` at `t_0 = 0`, `H = 1`, `L_J = T`, `e = 0`, with `C_p = max(C_c, T, 1)`:
`W = U`, `l = C_c η` gives `b = C U min(U³,1) η²` (`η ≤ U` as `U ≥ L^{-eSlow}`, `Q > eSlow`) and
`W = S`, `l = C_c η` gives `π = C S⁴ η²` (`S = η L^{θ+δ} ≤ U < 1`).  With `N = L^{42}`,
`η = L^{-Q}`: `N π ≲ L^{-7}` (`slow_Npi_std/ext` at `h = 0`) and
`N² b π/ℳ ≲ L^{-ε}` (`slow_pair_std/ext`, `Pcount_exponent`), and `N^{-7/42}`, `N^{-ε/42}` give
`c₁, c₂` for `N ≥ N₁` (constants absorbed). -/
theorem slow_global_data {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc : ℝ} (hCc : 1 ≤ Cc) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₁ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → ∀ U : ℝ,
      (∃ k : ℕ, U = lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) → U ≤ (rangeOf β).Rsc N →
        ∃ b π : ℝ, 0 ≤ b ∧ 0 ≤ π ∧
          (∀ z, initialMeasure fin {z' | slowPoss φ β N Cc U 1 T z z'} ≤ ENNReal.ofReal b) ∧
          (∀ z, initialMeasure fin
            {z' | slowRel φ β N Cc ((rangeOf β).Sslow β N 1 U) 1 T z z'} ≤ ENNReal.ofReal π) ∧
          (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) ∧
          (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * (Cc * (rangeOf β).Mcal N 1 U) := by
  obtain ⟨K, hK0, hK⟩ := slow_ball_mass hP hCc
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → K ^ 2 + K + 1 ≤ lScale N ^ (3 : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (3 / 42 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (K ^ 2 + K + 1)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h2
    refine ⟨N₁, fun N hN => ?_⟩
    have := hN₁ N hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : lScale N ^ (3 : ℝ) = (N : ℝ) ^ (3 / 42 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0]; norm_num
    rw [e]; exact this
  refine ⟨1 / 12, 1 / 14, by norm_num, by norm_num, N₁, ?_⟩
  intro f φ N Kε hS hN U hU hUR
  obtain ⟨k, hk⟩ := hU
  have hN2 := hS.two_le
  obtain ⟨hη0, hU0, hηU, hηS, hS0, hNπ, hpair⟩ := slow_global_exp hP.β_mem hN2 hk hUR
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hKL := hN₁ N hN
  have hpos : ∀ x : ℝ, 0 < lScale N ^ x := fun x => Real.rpow_pos_of_pos hL0 x
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hNc : ∀ a : ℝ, (N : ℝ) ^ a = lScale N ^ (42 * a) := fun a => by
    unfold lScale; rw [← Real.rpow_mul hN0.le]; congr 1; ring
  set η := etaScale β N with hη
  set S := (rangeOf β).Sslow β N 1 U with hSdef
  have hMpos : 0 ≤ (rangeOf β).Mcal N 1 U := by
    unfold PathRange.Mcal PathRange.Pcal
    have : 0 < lScale N ^ (rangeOf β).eP := hpos _
    positivity
  have hK3 : K ≤ lScale N ^ (3 : ℝ) := by nlinarith [sq_nonneg K]
  have hK23 : K ^ 2 ≤ lScale N ^ (3 : ℝ) := by nlinarith
  refine ⟨K * (U ^ 4 * η ^ 2), K * (S ^ 4 * η ^ 2), by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro z
    have hsub : {z' | slowPoss φ β N Cc U 1 T z z'} ⊆ {z' | phaseDist z z' ≤ Cc * U ∧
        ∃ s ∈ Set.Icc (0 : ℝ) T, ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * 1 * etaScale β N} :=
      fun z' hz' => ⟨hz'.2.1, hz'.2.2⟩
    exact (measure_mono hsub).trans (hK f φ N Kε hS z U hηU)
  · intro z
    have hsub : {z' | slowRel φ β N Cc S 1 T z z'} ⊆ {z' | phaseDist z z' ≤ Cc * S ∧
        ∃ s ∈ Set.Icc (0 : ℝ) T, ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * 1 * etaScale β N} :=
      fun z' hz' => ⟨hz'.1, hz'.2⟩
    exact (measure_mono hsub).trans (hK f φ N Kε hS z S hηS)
  · have e : (N : ℝ) ^ (-(1 / 12 : ℝ)) = lScale N ^ (-(7 / 2 : ℝ)) := by
      rw [hNc]; congr 1; norm_num
    rw [e]
    calc (N : ℝ) * (K * (S ^ 4 * η ^ 2)) = K * ((N : ℝ) * (S ^ 4 * η ^ 2)) := by ring
      _ ≤ lScale N ^ (3 : ℝ) * lScale N ^ (-7 : ℝ) :=
          mul_le_mul hK3 hNπ (by positivity) (hpos _).le
      _ = lScale N ^ (-4 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
      _ ≤ _ := mono _ _ (by norm_num)
  · have e : (N : ℝ) ^ (-(1 / 14 : ℝ)) = lScale N ^ (-(3 : ℝ)) := by
      rw [hNc]; congr 1; norm_num
    rw [e]
    have h1 : (N : ℝ) ^ 2 * (K * (U ^ 4 * η ^ 2)) * (K * (S ^ 4 * η ^ 2)) =
        K ^ 2 * ((N : ℝ) ^ 2 * (U ^ 4 * η ^ 2) * (S ^ 4 * η ^ 2)) := by ring
    rw [h1]
    calc K ^ 2 * ((N : ℝ) ^ 2 * (U ^ 4 * η ^ 2) * (S ^ 4 * η ^ 2))
        ≤ K ^ 2 * (lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N 1 U) :=
          mul_le_mul_of_nonneg_left hpair (by positivity)
      _ ≤ lScale N ^ (3 : ℝ) * (lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N 1 U) :=
          mul_le_mul_of_nonneg_right hK23 (mul_nonneg (hpos _).le hMpos)
      _ = lScale N ^ (-(3 : ℝ)) * (rangeOf β).Mcal N 1 U := by
          rw [← mul_assoc, ← Real.rpow_add hL0]; norm_num
      _ ≤ lScale N ^ (-(3 : ℝ)) * (Cc * (rangeOf β).Mcal N 1 U) := by
          refine mul_le_mul_of_nonneg_left ?_ (hpos _).le
          nlinarith

/-- The set of `(z, z')` with `min_{s ∈ [0, LJ]} |x_s(z) - x_s(z')| ≤ c` is closed (continuity of
the flow, compactness of the time range). -/
theorem isClosed_exists_refPos_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (LJ c : ℝ) :
    IsClosed {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos φ 0 s q.1 - refPos φ 0 s q.2‖ ≤ c} := by
  have hc := IsVlasovCharacteristic.continuous hω hf hφ
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
      ‖refPos φ 0 p.1 p.2.1 - refPos φ 0 p.1 p.2.2‖) := by
    unfold refPos
    have h1 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (0 + (p.1 : ℝ)) 0 p.2.1) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (0 + (p.1 : ℝ), (0 : ℝ), p.2.1))
    have h2 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (0 + (p.1 : ℝ)) 0 p.2.2) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (0 + (p.1 : ℝ), (0 : ℝ), p.2.2))
    exact ((continuous_fst.comp h1).sub (continuous_fst.comp h2)).norm
  have hcl : IsClosed {p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) |
      ‖refPos φ 0 p.1 p.2.1 - refPos φ 0 p.1 p.2.2‖ ≤ c} :=
    isClosed_le hcont continuous_const
  have := (isClosedMap_snd_of_compactSpace (X := Set.Icc (0 : ℝ) LJ) (Y := Phase × Phase)) _ hcl
  convert this using 1
  ext q
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨(⟨s, hs⟩, q), h, rfl⟩
  · rintro ⟨⟨⟨s, hs⟩, q'⟩, h, rfl⟩
    exact ⟨s, hs, h⟩

/-- **Leaf C: measurability of the relations** (the sets are closed: the flow is jointly
continuous, `IsVlasovCharacteristic.continuous`, and the time range `[0, L_J]` is compact). -/
theorem slow_global_measurable {ω T β c C₀ : ℝ} {fin : Phase → ℝ}
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (hω : ω = 1 ∨ ω = -1) (Cc U S H LJ : ℝ) :
    MeasurableSet {q : Phase × Phase | slowPoss φ β N Cc U H LJ q.1 q.2} ∧
      MeasurableSet {q : Phase × Phase | slowRel φ β N Cc S H LJ q.1 q.2} := by
  have hex := isClosed_exists_refPos_le hω hS.sol hS.char LJ (Cc * H * etaScale β N)
  have hd : Continuous (fun q : Phase × Phase => phaseDist q.1 q.2) := by
    unfold phaseDist; fun_prop
  constructor
  · have : {q : Phase × Phase | slowPoss φ β N Cc U H LJ q.1 q.2} =
        {q | U / Cc ≤ phaseDist q.1 q.2} ∩ ({q | phaseDist q.1 q.2 ≤ Cc * U} ∩
          {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ 0 s q.1 - refPos φ 0 s q.2‖ ≤ Cc * H * etaScale β N}) := by
      ext q; simp only [slowPoss, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact ((isClosed_le continuous_const hd).measurableSet).inter
      (((isClosed_le hd continuous_const).measurableSet).inter hex.measurableSet)
  · have : {q : Phase × Phase | slowRel φ β N Cc S H LJ q.1 q.2} =
        {q | phaseDist q.1 q.2 ≤ Cc * S} ∩
          {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ 0 s q.1 - refPos φ 0 s q.2‖ ≤ Cc * H * etaScale β N} := by
      ext q; simp only [slowRel, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact ((isClosed_le hd continuous_const).measurableSet).inter hex.measurableSet

end CoulombCutoff
