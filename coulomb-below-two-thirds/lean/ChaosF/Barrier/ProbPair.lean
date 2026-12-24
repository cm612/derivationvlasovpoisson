module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ProbBall
public import ChaosF.Barrier.ProbExterior
public import ChaosF.Barrier.ProbCluster

/-! # Section 13, B4: the pair event (two labels at distance between r and 2r). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace ChaosF.BarrierProofs

/-- The exterior event is jointly measurable in its centre and the configuration. -/
lemma pp_ext_joint_meas {N : ℕ} (X : Finset (Fin N)) (n R Rh w C₁ : ℝ) :
    MeasurableSet {p : Pos × Config N | ExteriorStart X n p.1 R Rh w C₁ p.2} := by
  have hset : {p : Pos × Config N | ExteriorStart X n p.1 R Rh w C₁ p.2} =
      {p | ∀ i ∈ X, ‖(p.2 i).2‖ ≤ w} ∩ {p | ∀ i ∈ X, 4 * Rh ≤ ‖(p.2 i).1 - p.1‖} ∩
      {p | ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 4 * R ≤ ‖(p.2 i).1 - (p.2 j).1‖} ∩
      {p | ∑ i ∈ X, (‖(p.2 i).1 - p.1‖ ^ 2)⁻¹ ≤ C₁ * n} ∩
      {p | ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(p.2 i).1 - (p.2 j).1‖ ^ 2)⁻¹ ≤ C₁ * n ^ 2} := by
    ext p
    constructor
    · intro h
      exact ⟨⟨⟨⟨fun i hi => h.speed i hi, fun i hi => h.hole i hi⟩,
        fun i hi j hj hij => h.spacing i hi j hj hij⟩, h.sum_one⟩, h.sum_two⟩
    · intro h
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have m1 : MeasurableSet {p : Pos × Config N | ∀ i ∈ X, ‖(p.2 i).2‖ ≤ w} := by
    have e : {p : Pos × Config N | ∀ i ∈ X, ‖(p.2 i).2‖ ≤ w} = ⋂ i ∈ X, {p | ‖(p.2 i).2‖ ≤ w} := by
      ext p; simp
    rw [e]
    exact MeasurableSet.biInter X.countable_toSet fun i _ =>
      measurableSet_le (by fun_prop) measurable_const
  have m2 : MeasurableSet {p : Pos × Config N | ∀ i ∈ X, 4 * Rh ≤ ‖(p.2 i).1 - p.1‖} := by
    have e : {p : Pos × Config N | ∀ i ∈ X, 4 * Rh ≤ ‖(p.2 i).1 - p.1‖} =
        ⋂ i ∈ X, {p | 4 * Rh ≤ ‖(p.2 i).1 - p.1‖} := by
      ext p; simp
    rw [e]
    exact MeasurableSet.biInter X.countable_toSet fun i _ =>
      measurableSet_le measurable_const (by fun_prop)
  have m3 : MeasurableSet
      {p : Pos × Config N | ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 4 * R ≤ ‖(p.2 i).1 - (p.2 j).1‖} := by
    have e : {p : Pos × Config N | ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 4 * R ≤ ‖(p.2 i).1 - (p.2 j).1‖} =
        ⋂ i ∈ X, ⋂ j ∈ X, ⋂ (_ : i ≠ j), {p | 4 * R ≤ ‖(p.2 i).1 - (p.2 j).1‖} := by
      ext p; simp
    rw [e]
    refine MeasurableSet.biInter X.countable_toSet fun i _ => ?_
    refine MeasurableSet.biInter X.countable_toSet fun j _ => ?_
    exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop)
  have m4 : MeasurableSet {p : Pos × Config N | ∑ i ∈ X, (‖(p.2 i).1 - p.1‖ ^ 2)⁻¹ ≤ C₁ * n} := by
    refine measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum X fun i _ =>
      ((by fun_prop : Measurable fun p : Pos × Config N => ‖(p.2 i).1 - p.1‖ ^ 2)).inv
  have m5 : MeasurableSet
      {p : Pos × Config N | ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(p.2 i).1 - (p.2 j).1‖ ^ 2)⁻¹ ≤ C₁ * n ^ 2} := by
    refine measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum X fun i _ => Finset.measurable_sum (X.erase i) fun j _ =>
      ((by fun_prop : Measurable fun p : Pos × Config N => ‖(p.2 i).1 - (p.2 j).1‖ ^ 2)).inv
  rw [hset]
  exact (((m1.inter m2).inter m3).inter m4).inter m5

/-- Geometry of the pair window: a point of the ball of radius `r/4` around `a + (3r/2)e` is
at distance between `r` and `2r` from `a`. -/
lemma pp_window_dist {a b e : Pos} {r : ℝ} (hr : 0 < r) (he : ‖e‖ = 1)
    (hb : ‖b - (a + (3 * r / 2) • e)‖ ≤ r / 4) : r ≤ ‖a - b‖ ∧ ‖a - b‖ ≤ 2 * r := by
  have hc : ‖(3 * r / 2) • e‖ = 3 * r / 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have e1 : b - a = (b - (a + (3 * r / 2) • e)) + (3 * r / 2) • e := by abel
  have e2 : (3 * r / 2) • e - (b - (a + (3 * r / 2) • e) + (3 * r / 2) • e) =
      -(b - (a + (3 * r / 2) • e)) := by abel
  have hlow := norm_sub_norm_le ((3 * r / 2) • e) (b - (a + (3 * r / 2) • e) + (3 * r / 2) • e)
  rw [e2, norm_neg] at hlow
  have hup := norm_add_le (b - (a + (3 * r / 2) • e)) ((3 * r / 2) • e)
  rw [← e1] at hup
  rw [← e1] at hlow
  have hdist : ‖a - b‖ = ‖b - a‖ := norm_sub_rev _ _
  rw [hdist]
  constructor <;> linarith

/-- Distinct unordered pairs give disjoint pair events (for `r < R ≤ Rh`). -/
lemma pp_pair_disjoint {N : ℕ} {i j k l : Fin N} (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l))
    {r R Rh w C₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hRRh : R ≤ Rh) (Z : Config N)
    (h1 : PairStart i j r R Rh w C₁ Z) (h2 : PairStart k l r R Rh w C₁ Z) : False := by
  unfold PairStart at h1 h2
  obtain ⟨-, -, -, -, hp2, hE1⟩ := h1
  obtain ⟨-, -, -, -, hq2, -⟩ := h2
  have hji : ‖(Z j).1 - (Z i).1‖ ≤ 2 * r := by rw [norm_sub_rev]; exact hp2
  have claim : ∀ m q : Fin N, m ≠ i → m ≠ j → (q = i ∨ q = j) →
      ‖(Z m).1 - (Z q).1‖ ≤ 2 * r → False := by
    intro m q hmi hmj hq hmq
    have hole : 4 * Rh ≤ ‖(Z m).1 - (Z i).1‖ := hE1.hole m (by simp [hmi, hmj])
    have tri : ‖(Z m).1 - (Z i).1‖ ≤ 4 * r := by
      rcases hq with rfl | rfl
      · linarith
      · have h := norm_add_le ((Z m).1 - (Z q).1) ((Z q).1 - (Z i).1)
        have e : (Z m).1 - (Z q).1 + ((Z q).1 - (Z i).1) = (Z m).1 - (Z i).1 := by abel
        rw [e] at h
        linarith
    linarith
  by_cases hk : k = i ∨ k = j <;> by_cases hl : l = i ∨ l = j
  · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    all_goals first
      | exact hne rfl
      | exact lt_irrefl _ hkl
      | exact absurd (hij.trans hkl) (lt_irrefl _)
  · exact claim l k (fun h => hl (Or.inl h)) (fun h => hl (Or.inr h)) hk
      (by rw [norm_sub_rev]; exact hq2)
  · exact claim k l (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h)) hl hq2
  · have hk' : k ∈ ({i, j} : Finset (Fin N))ᶜ := by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]; exact hk
    have hl' : l ∈ ({i, j} : Finset (Fin N))ᶜ := by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]; exact hl
    have hsp := hE1.spacing k hk' l hl' hkl.ne
    linarith

/-- The ordered pairs `i < j` number at least `N^2 / 4` when `N ≥ 2`. -/
lemma pp_pair_count (N : ℕ) (hN : 2 ≤ N) :
    ((N : ℝ) ^ 2) / 4 ≤ ((univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card : ℝ) := by
  set D1 := univ.filter (fun p : Fin N × Fin N => p.1 < p.2) with hD1
  set D2 := univ.filter (fun p : Fin N × Fin N => p.2 < p.1) with hD2
  set Dg : Finset (Fin N × Fin N) := (univ : Finset (Fin N)).image (fun a => (a, a)) with hDg
  have hsw : D1.card = D2.card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [hD1, hD2, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and,
        Prod.swap] at hp ⊢
      exact hp
    · intro p hp
      simp only [hD1, hD2, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and,
        Prod.swap] at hp ⊢
      exact hp
    · intro p _; simp
    · intro p _; simp
  have hcover : (univ : Finset (Fin N × Fin N)) ⊆ (D1 ∪ D2) ∪ Dg := by
    intro p _
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hD1, h]))
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, ?_⟩)
      exact Prod.ext rfl h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hD2, h]))
  have hcard_univ : (univ : Finset (Fin N × Fin N)).card = N * N := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hDg_card : Dg.card ≤ N := by
    have := Finset.card_image_le (s := (univ : Finset (Fin N))) (f := fun a => (a, a))
    simpa [hDg] using this
  have hu : N * N ≤ (D1 ∪ D2 ∪ Dg).card := by
    rw [← hcard_univ]; exact Finset.card_le_card hcover
  have hu2 := Finset.card_union_le (D1 ∪ D2) Dg
  have hu3 := Finset.card_union_le D1 D2
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnat : N * N ≤ 2 * D1.card + N := by omega
  have hreal : (N : ℝ) * N ≤ 2 * (D1.card : ℝ) + N := by exact_mod_cast hnat
  nlinarith

/-- Lower bound for one pair event, uniform in the position of the first label. -/
lemma pp_pair_lower (g : Phase → ℝ) (hg : LaunchDensity g) (cb : ℝ) (hcb : 0 < cb)
    (hball : ∀ (y : Pos) (ρ : ℝ), ‖y‖ ≤ 6 → 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal (cb * ρ ^ 3) ≤ launchLaw g {z | ‖z.1 - y‖ ≤ ρ ∧ ‖z.2‖ ≤ 1})
    (C₁ C c : ℝ) (hC : 0 < C)
    (hsub : ∀ (N : ℕ) (X : Finset (Fin N)) (n : ℝ) (x₀ : Pos) (R Rh w : ℝ),
      (X.card : ℝ) ≤ n → 0 < n → 0 < R → R ≤ Rh → 0 ≤ w →
      C * (Rh ^ 3 + n * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 →
      MeasurableSet {Y : Config N | ExteriorStart X n x₀ R Rh w C₁ Y} ∧
      ENNReal.ofReal (1 / 2 * Real.exp (-(2 * (X.card : ℝ) * (C * (Rh ^ 3 + n * R ^ 3 + Real.exp (-c * w)))))) ≤
        (Measure.pi fun _ : Fin N => launchLaw g) {Y : Config N | ExteriorStart X n x₀ R Rh w C₁ Y})
    (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i < j) (e : Pos) (he : ‖e‖ = 1)
    (r R Rh w : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hrR : r < R) (hRRh : R ≤ Rh) (hw : 0 ≤ w)
    (hη : C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2)
    (hNexp : 2 * (N : ℝ) * (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))) ≤ 6 * C) :
    ENNReal.ofReal (cb ^ 2 * Real.exp (-(6 * C)) / 128 * r ^ 3) ≤
      (Measure.pi fun _ : Fin N => launchLaw g) {Z : Config N | PairStart i j r R Rh w C₁ Z} := by
  classical
  have hPr : IsProbabilityMeasure (launchLaw g) := pb_launch_prob g hg
  have hne : i ≠ j := ne_of_lt hij
  have hRpos : 0 < R := by linarith
  have hRh0 : 0 ≤ Rh := by linarith
  have hηnn : 0 ≤ C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w)) :=
    mul_nonneg hC.le (add_nonneg (add_nonneg (pow_nonneg hRh0 3)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hRpos.le 3))) (Real.exp_pos _).le)
  have hr4 : 0 ≤ r / 4 := by positivity
  set X : Finset (Fin N) := ({i, j} : Finset (Fin N))ᶜ with hX
  have hiX : i ∉ X := by simp [hX]
  have hjX : j ∉ X := by simp [hX]
  have hcardX : (X.card : ℝ) ≤ N := by
    have h1 := Finset.card_le_univ X
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  set Box : Set Phase := {a | ‖a.1‖ ≤ 1 ∧ ‖a.2‖ ≤ 1} with hBox
  have hBoxm : MeasurableSet Box :=
    (measurableSet_le (f := fun a : Phase => ‖a.1‖) (g := fun _ => (1 : ℝ)) (by fun_prop) measurable_const).inter
      (measurableSet_le (f := fun a : Phase => ‖a.2‖) (g := fun _ => (1 : ℝ)) (by fun_prop) measurable_const)
  set c3 : Pos := (3 * r / 2) • e with hc3
  have hc3n : ‖c3‖ = 3 * r / 2 := by
    rw [hc3, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  set S : Set (Config N) := {Y | Y i ∈ Box ∧ ExteriorStart X (N : ℝ) (Y i).1 R Rh w C₁ Y} with hS
  set W : Set (Config N) := {Y | ‖(Y j).1 - ((Y i).1 + c3)‖ ≤ r / 4 ∧ ‖(Y j).2‖ ≤ 1} with hW
  set Q : Set (Config N) := S ∩ W with hQ
  set κb : ℝ≥0∞ := ENNReal.ofReal (cb * (r / 4) ^ 3) with hκb
  set κe : ℝ≥0∞ := ENNReal.ofReal (1 / 2 * Real.exp (-(2 * (N : ℝ) *
    (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w)))))) with hκe
  have hφ : Measurable (fun q : Config N × Phase => (q.2.1, q.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  set U : Set (Config N × Phase) := {q | q.2 ∈ Box ∧ ExteriorStart X (N : ℝ) q.2.1 R Rh w C₁ q.1} with hU
  have hUm : MeasurableSet U :=
    (hBoxm.preimage measurable_snd).inter ((pp_ext_joint_meas X (N : ℝ) R Rh w C₁).preimage hφ)
  have hψ : Measurable (fun Y : Config N => (Y, Y i)) :=
    measurable_id.prodMk (measurable_pi_apply i)
  have hSeq : S = (fun Y : Config N => (Y, Y i)) ⁻¹' U := by
    ext Y
    simp only [hS, hU, Set.mem_setOf_eq, Set.mem_preimage]
  have hSm : MeasurableSet S := by
    rw [hSeq]
    exact hUm.preimage hψ
  have hWm : MeasurableSet W :=
    (measurableSet_le (f := fun Y : Config N => ‖(Y j).1 - ((Y i).1 + c3)‖) (g := fun _ => r / 4)
      (by fun_prop) measurable_const).inter
      (measurableSet_le (f := fun Y : Config N => ‖(Y j).2‖) (g := fun _ => (1 : ℝ))
      (by fun_prop) measurable_const)
  have hQm : MeasurableSet Q := hSm.inter hWm
  have hBallPos : ∀ Y : Config N, Y ∈ S → ‖(Y i).1 + c3‖ ≤ 6 := by
    intro Y hY
    have h1 : ‖(Y i).1‖ ≤ 1 := hY.1.1
    have h2 := norm_add_le (Y i).1 c3
    rw [hc3n] at h2
    linarith
  have hBallPos : ∀ Y : Config N, Y ∈ S → ‖(Y i).1 + c3‖ ≤ 6 := by
    intro Y hY
    have h1 : ‖(Y i).1‖ ≤ 1 := hY.1.1
    have h2 := norm_add_le (Y i).1 c3
    rw [hc3n] at h2
    linarith
  -- the ball mass in the label `j`
  have hinner : ∀ Y : Config N, S.indicator (fun _ => κb) Y ≤
      ∫⁻ b, Q.indicator (1 : Config N → ℝ≥0∞) (Function.update Y j b) ∂(launchLaw g) := by
    intro Y
    by_cases hY : Y ∈ S
    · rw [Set.indicator_of_mem hY]
      show κb ≤ _
      have hBallm : MeasurableSet {z : Phase | ‖z.1 - ((Y i).1 + c3)‖ ≤ r / 4 ∧ ‖z.2‖ ≤ 1} :=
        (measurableSet_le (f := fun z : Phase => ‖z.1 - ((Y i).1 + c3)‖) (g := fun _ => r / 4)
          (by fun_prop) measurable_const).inter
          (measurableSet_le (f := fun z : Phase => ‖z.2‖) (g := fun _ => (1 : ℝ)) (by fun_prop) measurable_const)
      have hiff : ∀ b : Phase, Function.update Y j b ∈ Q ↔
          b ∈ {z : Phase | ‖z.1 - ((Y i).1 + c3)‖ ≤ r / 4 ∧ ‖z.2‖ ≤ 1} := by
        intro b
        have hi' : Function.update Y j b i = Y i := Function.update_of_ne hne _ _
        have hj' : Function.update Y j b j = b := by simp
        have hext' := pbES_update (n := (N : ℝ)) (x₀ := (Y i).1) (R := R) (Rh := Rh) (w := w) (C₁ := C₁) hjX Y b
        simp only [hQ, hS, hW, Set.mem_inter_iff, Set.mem_setOf_eq, hi', hj']
        rw [hext']
        constructor
        · intro h
          exact h.2
        · intro h
          exact ⟨⟨hY.1, hY.2⟩, h⟩
      have hfun : ∀ b : Phase, Q.indicator (1 : Config N → ℝ≥0∞) (Function.update Y j b) =
          {z : Phase | ‖z.1 - ((Y i).1 + c3)‖ ≤ r / 4 ∧ ‖z.2‖ ≤ 1}.indicator (1 : Phase → ℝ≥0∞) b := by
        intro b
        simp only [Set.indicator_apply, hiff b, Pi.one_apply]
      rw [lintegral_congr hfun, lintegral_indicator_one hBallm]
      exact hball ((Y i).1 + c3) (r / 4) (hBallPos Y hY) (by positivity) (by linarith)
    · rw [Set.indicator_of_notMem hY]
      exact zero_le
  -- fibre in the label `j`
  have hPQS : ENNReal.ofReal (cb * (r / 4) ^ 3) * (Measure.pi fun _ : Fin N => launchLaw g) S ≤
      (Measure.pi fun _ : Fin N => launchLaw g) Q := by
    have h1 : (Measure.pi fun _ : Fin N => launchLaw g) Q =
        ∫⁻ Y, Q.indicator (1 : Config N → ℝ≥0∞) Y ∂(Measure.pi fun _ : Fin N => launchLaw g) :=
      (lintegral_indicator_one hQm).symm
    have hfib := pb_fibre (launchLaw g) j (Q.indicator (1 : Config N → ℝ≥0∞))
      (measurable_one.indicator hQm)
    have h2 : ∫⁻ Y, S.indicator (fun _ => κb) Y ∂(Measure.pi fun _ : Fin N => launchLaw g) =
        κb * (Measure.pi fun _ : Fin N => launchLaw g) S := lintegral_indicator_const hSm κb
    rw [h1, hfib, ← h2]
    exact lintegral_mono hinner
  -- fibre in the label `i`, then exchange the order of integration
  have hψ : Measurable (fun Y : Config N => (Y, Y i)) :=
    measurable_id.prodMk (measurable_pi_apply i)
  have hiffS : ∀ (Y : Config N) (a : Phase), Function.update Y i a ∈ S ↔ (Y, a) ∈ U := by
    intro Y a
    have hx := pbES_update (n := (N : ℝ)) (x₀ := a.1) (R := R) (Rh := Rh) (w := w) (C₁ := C₁) hiX Y a
    simp only [hS, hU, Set.mem_setOf_eq, Function.update_self]
    rw [hx]
  have hPS_eq : (Measure.pi fun _ : Fin N => launchLaw g) S =
      ∫⁻ Y, (∫⁻ a, U.indicator (1 : Config N × Phase → ℝ≥0∞) (Y, a) ∂(launchLaw g))
        ∂(Measure.pi fun _ : Fin N => launchLaw g) := by
    rw [← lintegral_indicator_one hSm, pb_fibre (launchLaw g) i (S.indicator (1 : Config N → ℝ≥0∞))
      (measurable_one.indicator hSm)]
    refine lintegral_congr fun Y => lintegral_congr fun a => ?_
    simp only [Set.indicator_apply, hiffS Y a, Pi.one_apply]
  have hswap : ∫⁻ Y, (∫⁻ a, U.indicator (1 : Config N × Phase → ℝ≥0∞) (Y, a) ∂(launchLaw g))
        ∂(Measure.pi fun _ : Fin N => launchLaw g) =
      ∫⁻ a, (∫⁻ Y, U.indicator (1 : Config N × Phase → ℝ≥0∞) (Y, a)
        ∂(Measure.pi fun _ : Fin N => launchLaw g)) ∂(launchLaw g) := by
    apply lintegral_lintegral_swap
    exact (measurable_one.indicator hUm).aemeasurable
  -- for each centre, the exterior event has probability at least `κe`
  have hκe0 : 0 ≤ 1 / 2 * Real.exp (-(2 * (N : ℝ) *
      (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) := by positivity
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hA : ∀ a : Phase, Box.indicator (fun _ => κe) a ≤
      ∫⁻ Y, U.indicator (1 : Config N × Phase → ℝ≥0∞) (Y, a) ∂(Measure.pi fun _ : Fin N => launchLaw g) := by
    intro a
    by_cases ha : a ∈ Box
    · rw [Set.indicator_of_mem ha]
      have hfun : (fun Y : Config N => U.indicator (1 : Config N × Phase → ℝ≥0∞) (Y, a)) =
          {Y : Config N | ExteriorStart X (N : ℝ) a.1 R Rh w C₁ Y}.indicator (1 : Config N → ℝ≥0∞) := by
        funext Y
        by_cases hE : ExteriorStart X (N : ℝ) a.1 R Rh w C₁ Y
        · simp [Set.indicator_apply, hU, ha, hE]
        · simp [Set.indicator_apply, hU, ha, hE]
      obtain ⟨hmeas, hbd⟩ := hsub N X (N : ℝ) a.1 R Rh w hcardX hNpos hRpos hRRh hw hη
      rw [lintegral_congr (fun Y => congrFun hfun Y), lintegral_indicator_one hmeas]
      refine le_trans ?_ hbd
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hcardX hηnn]
    · rw [Set.indicator_of_notMem ha]
      exact zero_le
  have hPSlow : κe * launchLaw g Box ≤ (Measure.pi fun _ : Fin N => launchLaw g) S := by
    rw [hPS_eq, hswap]
    calc κe * launchLaw g Box = ∫⁻ a, Box.indicator (fun _ => κe) a ∂(launchLaw g) :=
          (lintegral_indicator_const hBoxm κe).symm
      _ ≤ _ := lintegral_mono hA
  have hboxm : ENNReal.ofReal (cb * 1 ^ 3) ≤ launchLaw g Box := by
    have h := hball 0 1 (by simp) one_pos le_rfl
    simpa [hBox] using h
  -- the constants
  have hA0 : 0 ≤ cb * (r / 4) ^ 3 := mul_nonneg hcb.le (pow_nonneg hr4 3)
  have hB0 : 0 ≤ 1 / 2 * Real.exp (-(2 * (N : ℝ) *
      (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) := hκe0
  have hkey : κb * (κe * ENNReal.ofReal (cb * 1 ^ 3)) =
      ENNReal.ofReal (cb * (r / 4) ^ 3 * (1 / 2 * Real.exp (-(2 * (N : ℝ) *
        (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) * (cb * 1 ^ 3))) := by
    rw [hκb, hκe, ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hB0]
  have hexp6 : Real.exp (-(6 * C)) ≤ Real.exp (-(2 * (N : ℝ) *
      (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hreal : cb ^ 2 * Real.exp (-(6 * C)) / 128 * r ^ 3 ≤
      cb * (r / 4) ^ 3 * (1 / 2 * Real.exp (-(2 * (N : ℝ) *
        (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) * (cb * 1 ^ 3)) := by
    have h1 : cb ^ 2 * r ^ 3 / 128 * Real.exp (-(6 * C)) ≤
        cb ^ 2 * r ^ 3 / 128 * Real.exp (-(2 * (N : ℝ) *
          (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) :=
      mul_le_mul_of_nonneg_left hexp6 (div_nonneg (mul_nonneg (sq_nonneg cb) (pow_nonneg hr.le 3)) (by norm_num))
    have e1 : cb * (r / 4) ^ 3 * (1 / 2 * Real.exp (-(2 * (N : ℝ) *
        (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) * (cb * 1 ^ 3)) =
        cb ^ 2 * r ^ 3 / 128 * Real.exp (-(2 * (N : ℝ) *
          (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) := by ring
    have e2 : cb ^ 2 * Real.exp (-(6 * C)) / 128 * r ^ 3 =
        cb ^ 2 * r ^ 3 / 128 * Real.exp (-(6 * C)) := by ring
    rw [e1, e2]
    exact h1
  -- the event `Q` lies in the pair event
  have hQsub : Q ⊆ {Z : Config N | PairStart i j r R Rh w C₁ Z} := by
    intro Y hY
    obtain ⟨hYS, hYW⟩ := hY
    have hbox : Y i ∈ Box := hYS.1
    have hext : ExteriorStart X (N : ℝ) (Y i).1 R Rh w C₁ Y := hYS.2
    have hw1 : ‖(Y j).1 - ((Y i).1 + c3)‖ ≤ r / 4 := hYW.1
    have hw2 : ‖(Y j).2‖ ≤ 1 := hYW.2
    have hgeo := pp_window_dist (a := (Y i).1) (b := (Y j).1) (e := e) hr he hw1
    show PairStart i j r R Rh w C₁ Y
    unfold PairStart
    exact ⟨hbox.1, hbox.2, hw2, hgeo.1, hgeo.2, hext⟩
  calc ENNReal.ofReal (cb ^ 2 * Real.exp (-(6 * C)) / 128 * r ^ 3)
      ≤ ENNReal.ofReal (cb * (r / 4) ^ 3 * (1 / 2 * Real.exp (-(2 * (N : ℝ) *
          (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))))) * (cb * 1 ^ 3))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = κb * (κe * ENNReal.ofReal (cb * 1 ^ 3)) := hkey.symm
    _ ≤ κb * (κe * launchLaw g Box) := by gcongr
    _ ≤ κb * (Measure.pi fun _ : Fin N => launchLaw g) S := by gcongr
    _ ≤ (Measure.pi fun _ : Fin N => launchLaw g) Q := hPQS
    _ ≤ (Measure.pi fun _ : Fin N => launchLaw g) {Z : Config N | PairStart i j r R Rh w C₁ Z} :=
        measure_mono hQsub

/-- The pair event for fixed labels is measurable. -/
lemma pp_pair_meas {N : ℕ} (i j : Fin N) (r R Rh w C₁ : ℝ) :
    MeasurableSet {Z : Config N | PairStart i j r R Rh w C₁ Z} := by
  have hφ : Measurable (fun Z : Config N => ((Z i).1, Z)) :=
    (measurable_fst.comp (measurable_pi_apply i)).prodMk measurable_id
  have hE : MeasurableSet {Z : Config N | ExteriorStart ({i, j} : Finset (Fin N))ᶜ (N : ℝ) (Z i).1 R Rh w C₁ Z} :=
    (pp_ext_joint_meas (({i, j} : Finset (Fin N))ᶜ) (N : ℝ) R Rh w C₁).preimage hφ
  have hset : {Z : Config N | PairStart i j r R Rh w C₁ Z} =
      ({Z : Config N | ‖(Z i).1‖ ≤ 1} ∩ {Z | ‖(Z i).2‖ ≤ 1} ∩ {Z | ‖(Z j).2‖ ≤ 1} ∩
        {Z | r ≤ ‖(Z i).1 - (Z j).1‖} ∩ {Z | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r}) ∩
        {Z : Config N | ExteriorStart ({i, j} : Finset (Fin N))ᶜ (N : ℝ) (Z i).1 R Rh w C₁ Z} := by
    ext Z
    simp only [PairStart, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
  rw [hset]
  refine MeasurableSet.inter ?_ hE
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_) ?_) ?_
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_le (by fun_prop) measurable_const

/-- Pair event probability: the `N^2 r^3` bound with a union over unordered pairs. -/
theorem pair_event_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ C₁ c w₀ : ℝ, 1 ≤ C₁ ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (r R Rh w : ℝ), N₀ ≤ N → 2 ≤ N → 0 < r → r < R → R ≤ Rh →
      N ^ 2 * R ^ 3 ≤ 1 → N * Rh ^ 3 ≤ 1 → w₀ * Real.log N ≤ w →
      MeasurableSet {Z : Config N | ∃ i j, i < j ∧ PairStart i j r R Rh w C₁ Z} ∧
      ENNReal.ofReal (c * N ^ 2 * r ^ 3) ≤
        (Measure.pi fun _ : Fin N => launchLaw g) {Z | ∃ i j, i < j ∧ PairStart i j r R Rh w C₁ Z} := by
  obtain ⟨C₁, C, c, hC₁, hC, hc, hsub⟩ := pb_exterior_subset g hg
  obtain ⟨cb, hcb, hball⟩ := ball_probability g hg
  refine ⟨C₁, cb ^ 2 * Real.exp (-(6 * C)) / 512, 1 / c, hC₁,
    div_pos (mul_pos (pow_pos hcb 2) (Real.exp_pos _)) (by norm_num), ⌈6 * C⌉₊, ?_⟩
  intro N r R Rh w hN0 hN2 hr hrR hRRh hNR hNRh hwlog
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hRpos : 0 < R := by linarith
  have hRh0 : 0 ≤ Rh := by linarith
  have hN1 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
  have hR3 : R ^ 3 ≤ 1 := by
    have := pow_nonneg hRpos.le 3
    nlinarith
  have hr1 : r ≤ 1 := by
    have hR1 : R ≤ 1 := by
      by_contra h
      push_neg at h
      nlinarith [mul_pos (sub_pos.2 h) (by nlinarith [sq_nonneg (R + 1 / 2)] : (0 : ℝ) < R ^ 2 + R + 1)]
    linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hw0 : 0 ≤ w := by
    have := mul_nonneg (one_div_pos.2 hc).le hlog0
    linarith
  have hlogw : Real.log N ≤ c * w := by
    have h := mul_le_mul_of_nonneg_left hwlog hc.le
    rw [show c * (1 / c * Real.log N) = Real.log N by field_simp] at h
    exact h
  have hexpw : Real.exp (-c * w) ≤ 1 / N := by
    have h1 : Real.exp (-c * w) ≤ Real.exp (-Real.log N) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log hNpos] at h1
    rw [one_div]
    exact h1
  have hN6 : 6 * C ≤ (N : ℝ) := by
    have h1 : (6 * C) ≤ (⌈6 * C⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈6 * C⌉₊ : ℝ) ≤ N := by exact_mod_cast hN0
    linarith
  have hsum : Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w) ≤ 3 * (1 / N) := by
    have h1 : Rh ^ 3 ≤ 1 / N := by
      rw [le_div_iff₀ hNpos]; linarith [mul_comm (N : ℝ) (Rh ^ 3)]
    have h2 : (N : ℝ) * R ^ 3 ≤ 1 / N := by
      rw [le_div_iff₀ hNpos]
      calc (N : ℝ) * R ^ 3 * N = (N : ℝ) ^ 2 * R ^ 3 := by ring
        _ ≤ 1 := hNR
    linarith
  have hη : C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 := by
    have h3 : C * (3 * (1 / N)) ≤ 1 / 2 := by
      rw [show C * (3 * (1 / (N : ℝ))) = (3 * C) / N by ring, div_le_iff₀ hNpos]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hsum hC.le) h3
  have hNe : (N : ℝ) * Real.exp (-c * w) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hexpw hNpos.le
    rwa [mul_one_div_cancel hNpos.ne'] at h
  have hNexp : 2 * (N : ℝ) * (C * (Rh ^ 3 + (N : ℝ) * R ^ 3 + Real.exp (-c * w))) ≤ 6 * C := by
    have key : (N : ℝ) * Rh ^ 3 + (N : ℝ) ^ 2 * R ^ 3 + (N : ℝ) * Real.exp (-c * w) ≤ 3 := by
      have : (N : ℝ) * Rh ^ 3 ≤ 1 := by linarith [mul_comm (N : ℝ) (Rh ^ 3)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hC.le]
  have he : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Pos)‖ = 1 := by
    simp
  set e : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he_def
  set D1 : Finset (Fin N × Fin N) := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2) with hD1
  set κ0 : ℝ := cb ^ 2 * Real.exp (-(6 * C)) / 128 with hκ0
  have hκ0nn : 0 ≤ κ0 := div_nonneg (mul_nonneg (sq_nonneg cb) (Real.exp_pos _).le) (by norm_num)
  have hset : {Z : Config N | ∃ i j, i < j ∧ PairStart i j r R Rh w C₁ Z} =
      ⋃ p ∈ D1, {Z : Config N | PairStart p.1 p.2 r R Rh w C₁ Z} := by
    ext Z
    simp [hD1, Set.mem_iUnion]
  have hmeas : MeasurableSet {Z : Config N | ∃ i j, i < j ∧ PairStart i j r R Rh w C₁ Z} := by
    rw [hset]
    exact Finset.measurableSet_biUnion D1 fun p _ => pp_pair_meas p.1 p.2 r R Rh w C₁
  refine ⟨hmeas, ?_⟩
  have hlow : ∀ p ∈ D1, ENNReal.ofReal (κ0 * r ^ 3) ≤
      (Measure.pi fun _ : Fin N => launchLaw g) {Z : Config N | PairStart p.1 p.2 r R Rh w C₁ Z} := by
    intro p hp
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    exact pp_pair_lower g hg cb hcb hball C₁ C c hC hsub N hN2 p.1 p.2 hp' e he
      r R Rh w hr hr1 hrR hRRh hw0 hη hNexp
  rw [hset, measure_biUnion_finset]
  · have hc' : cb ^ 2 * Real.exp (-(6 * C)) / 512 = κ0 / 4 := by rw [hκ0]; ring
    calc ENNReal.ofReal (cb ^ 2 * Real.exp (-(6 * C)) / 512 * N ^ 2 * r ^ 3)
        = ENNReal.ofReal ((N : ℝ) ^ 2 / 4 * (κ0 * r ^ 3)) := by
          congr 1; rw [hc']; ring
      _ ≤ ENNReal.ofReal ((D1.card : ℝ) * (κ0 * r ^ 3)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pp_pair_count N hN2)
            (mul_nonneg hκ0nn (pow_nonneg hr.le 3)))
      _ = (D1.card : ℝ≥0∞) * ENNReal.ofReal (κ0 * r ^ 3) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          simp
      _ = ∑ p ∈ D1, ENNReal.ofReal (κ0 * r ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ D1, (Measure.pi fun _ : Fin N => launchLaw g)
            {Z : Config N | PairStart p.1 p.2 r R Rh w C₁ Z} := Finset.sum_le_sum hlow
  · intro p hp q hq hpq
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    have hne : (p.1, p.2) ≠ (q.1, q.2) := by
      rw [Prod.mk.eta, Prod.mk.eta]; exact hpq
    rw [Function.onFun, Set.disjoint_left]
    intro Z h1 h2
    exact pp_pair_disjoint hp' hq' hne hr hrR hRRh Z h1 h2
  · intro p _
    exact pp_pair_meas p.1 p.2 r R Rh w C₁

end ChaosF.BarrierProofs
