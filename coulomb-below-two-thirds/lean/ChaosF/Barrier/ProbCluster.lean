module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ProbBall
public import ChaosF.Barrier.ProbExterior

/-! # Section 13, B4: the cluster event (independent designated labels). -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Finset
open scoped ENNReal

/-- Adding one label whose invariance holds for `F` multiplies the probability by `ν B`. -/
lemma pb_indep_step {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (i : Fin N)
    (F : Set (Config N)) (hF : MeasurableSet F)
    (hFi : ∀ (Y : Config N) (z : Phase), Function.update Y i z ∈ F ↔ Y ∈ F)
    (B : Set Phase) (hB : MeasurableSet B) :
    Measure.pi (fun _ : Fin N => ν) (F ∩ {Z : Config N | Z i ∈ B}) =
      Measure.pi (fun _ : Fin N => ν) F * ν B := by
  have hS : MeasurableSet (F ∩ {Z : Config N | Z i ∈ B}) :=
    hF.inter (measurable_pi_apply i hB)
  have hpt : ∀ (Y : Config N) (z : Phase),
      (F ∩ {Z : Config N | Z i ∈ B}).indicator (1 : Config N → ℝ≥0∞) (Function.update Y i z) =
        F.indicator (1 : Config N → ℝ≥0∞) Y * B.indicator (1 : Phase → ℝ≥0∞) z := by
    intro Y z
    by_cases hY : Y ∈ F <;> by_cases hz : z ∈ B
    · simp [Set.indicator, hY, hz, hFi]
    · simp [Set.indicator, hY, hz, hFi]
    · simp [Set.indicator, hY, hz, hFi]
    · simp [Set.indicator, hY, hz, hFi]
  calc Measure.pi (fun _ : Fin N => ν) (F ∩ {Z : Config N | Z i ∈ B})
      = ∫⁻ Y, (F ∩ {Z : Config N | Z i ∈ B}).indicator (1 : Config N → ℝ≥0∞) Y
          ∂(Measure.pi fun _ : Fin N => ν) := (lintegral_indicator_one hS).symm
    _ = ∫⁻ Y, (∫⁻ z, (F ∩ {Z : Config N | Z i ∈ B}).indicator (1 : Config N → ℝ≥0∞) (Function.update Y i z)
          ∂ν) ∂(Measure.pi fun _ : Fin N => ν) :=
        pb_fibre ν i _ (measurable_one.indicator hS)
    _ = ∫⁻ Y, (∫⁻ z, F.indicator (1 : Config N → ℝ≥0∞) Y * B.indicator (1 : Phase → ℝ≥0∞) z ∂ν)
          ∂(Measure.pi fun _ : Fin N => ν) :=
        lintegral_congr fun Y => lintegral_congr fun z => hpt Y z
    _ = ∫⁻ Y, F.indicator (1 : Config N → ℝ≥0∞) Y * ν B ∂(Measure.pi fun _ : Fin N => ν) :=
        lintegral_congr fun Y => by
          rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
    _ = (∫⁻ Y, F.indicator (1 : Config N → ℝ≥0∞) Y ∂(Measure.pi fun _ : Fin N => ν)) * ν B :=
        lintegral_mul_const _ (measurable_one.indicator hF)
    _ = Measure.pi (fun _ : Fin N => ν) F * ν B := by rw [lintegral_indicator_one hF]

/-- Measurability of "all labels of `D` lie in their sets". -/
lemma pb_forall_meas {N : ℕ} (D : Finset (Fin N)) (B : Fin N → Set Phase) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet {Z : Config N | ∀ j ∈ D, Z j ∈ B j} := by
  have h : {Z : Config N | ∀ j ∈ D, Z j ∈ B j} = ⋂ j ∈ D, (fun Z : Config N => Z j) ⁻¹' B j := by
    ext Z; simp
  rw [h]
  exact MeasurableSet.biInter D.countable_toSet fun j _ => measurable_pi_apply j (hB j)

/-- Product bound: `b^{#D} P(E) ≤ P(E ∩ {∀ i ∈ D, Z i ∈ B i})` when each `ν (B i) ≥ b` and
`E` is invariant under the updates of the labels of `D`. -/
lemma pb_prod_bound {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (E : Set (Config N))
    (hE : MeasurableSet E) (B : Fin N → Set Phase) (hB : ∀ i, MeasurableSet (B i)) (b : ℝ≥0∞)
    (D : Finset (Fin N)) :
    (∀ i ∈ D, ∀ (Y : Config N) (z : Phase), Function.update Y i z ∈ E ↔ Y ∈ E) →
    (∀ i ∈ D, b ≤ ν (B i)) →
    b ^ D.card * Measure.pi (fun _ : Fin N => ν) E ≤
      Measure.pi (fun _ : Fin N => ν) (E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) := by
  induction D using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | insert i D hi ih =>
    intro hEi hb
    have hsetEq : E ∩ {Z : Config N | ∀ j ∈ insert i D, Z j ∈ B j} =
        (E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) ∩ {Z : Config N | Z i ∈ B i} := by
      ext Z
      simp only [Finset.forall_mem_insert, mem_inter_iff, mem_setOf_eq]
      tauto
    have hF : MeasurableSet (E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) :=
      hE.inter (pb_forall_meas D B hB)
    have hFi : ∀ (Y : Config N) (z : Phase),
        Function.update Y i z ∈ (E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) ↔
          Y ∈ (E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) := by
      intro Y z
      have hEi' := hEi i (Finset.mem_insert_self i D) Y z
      have hD : ∀ j ∈ D, Function.update Y i z j = Y j := fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hi hj) _ _
      simp only [mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hEi'.mp h1, fun j hj => by simpa [hD j hj] using h2 j hj⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hEi'.mpr h1, fun j hj => by simpa [hD j hj] using h2 j hj⟩
    rw [hsetEq, Finset.card_insert_of_notMem hi, pow_succ]
    have hih := ih (fun j hj => hEi j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    calc b ^ D.card * b * Measure.pi (fun _ : Fin N => ν) E
        = b * (b ^ D.card * Measure.pi (fun _ : Fin N => ν) E) := by ring
      _ ≤ b * Measure.pi (fun _ : Fin N => ν) (E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) := by gcongr
      _ ≤ ν (B i) * Measure.pi (fun _ : Fin N => ν) (E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) := by
          gcongr; exact hb i (Finset.mem_insert_self i D)
      _ = Measure.pi (fun _ : Fin N => ν) ((E ∩ {Z : Config N | ∀ j ∈ D, Z j ∈ B j}) ∩
            {Z : Config N | Z i ∈ B i}) := by
          rw [pb_indep_step ν i _ hF hFi (B i) (hB i), mul_comm]

/-- The exterior event of `X` ignores the labels outside `X`. -/
lemma pbES_update {N : ℕ} {X : Finset (Fin N)} {n : ℝ} {x₀ : Pos} {R Rh w C₁ : ℝ} {i : Fin N}
    (hi : i ∉ X) (Y : Config N) (z : Phase) :
    ExteriorStart X n x₀ R Rh w C₁ (Function.update Y i z) ↔ ExteriorStart X n x₀ R Rh w C₁ Y := by
  have hne : ∀ k ∈ X, k ≠ i := fun k hk h => hi (h ▸ hk)
  have hS1 : ∑ k ∈ X, (‖(Function.update Y i z k).1 - x₀‖ ^ 2)⁻¹ = ∑ k ∈ X, (‖(Y k).1 - x₀‖ ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (hne k hk)]
  have hS2 : ∑ k ∈ X, ∑ j ∈ X.erase k, (‖(Function.update Y i z k).1 - (Function.update Y i z j).1‖ ^ 2)⁻¹ =
      ∑ k ∈ X, ∑ j ∈ X.erase k, (‖(Y k).1 - (Y j).1‖ ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (hne k hk), Function.update_of_ne (hne j (Finset.mem_of_mem_erase hj))]
  constructor
  · intro h
    exact ⟨fun k hk => by simpa [Function.update_of_ne (hne k hk)] using h.speed k hk,
      fun k hk => by simpa [Function.update_of_ne (hne k hk)] using h.hole k hk,
      fun a ha b hb hab => by
        simpa [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] using h.spacing a ha b hb hab,
      by rw [← hS1]; exact h.sum_one, by rw [← hS2]; exact h.sum_two⟩
  · intro h
    exact ⟨fun k hk => by simpa [Function.update_of_ne (hne k hk)] using h.speed k hk,
      fun k hk => by simpa [Function.update_of_ne (hne k hk)] using h.hole k hk,
      fun a ha b hb hab => by
        simpa [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] using h.spacing a ha b hb hab,
      by rw [hS1]; exact h.sum_one, by rw [hS2]; exact h.sum_two⟩

lemma pb_box_meas (y : Pos) (r : ℝ) :
    MeasurableSet {z : Phase | ‖z.1 - y‖ ≤ r ∧ ‖z.2‖ ≤ 1} :=
  (measurableSet_le (f := fun z : Phase => ‖z.1 - y‖) (g := fun _ => r) (by fun_prop) measurable_const).inter
    (measurableSet_le (f := fun z : Phase => ‖z.2‖) (g := fun _ => (1 : ℝ)) (by fun_prop) measurable_const)

/-- The cluster event: `2k` designated labels in the two boxes, the others exterior. -/
theorem cluster_event_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ C₁ C c : ℝ, 1 ≤ C₁ ∧ 0 < C ∧ 0 < c ∧ ∀ (N k : ℕ) (e : Pos) (ℓ δ R Rh w : ℝ), 2 * k ≤ N → ‖e‖ = 1 →
      0 < ℓ → ℓ ≤ 1 → 0 < δ → δ ≤ 1 → 0 < R → R ≤ Rh → 0 ≤ w →
      C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 →
      ∃ P M : Finset (Fin N), P.card = k ∧ M.card = k ∧ Disjoint P M ∧
        MeasurableSet {Z : Config N | ClusterStart P M 0 e ℓ δ Z ∧ ExteriorStart (P ∪ M)ᶜ N 0 R Rh w C₁ Z} ∧
        ENNReal.ofReal ((c * (δ * ℓ) ^ 3) ^ (2 * k) *
            (1 / 2 * Real.exp (-(2 * N * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w))))))) ≤
          (Measure.pi fun _ : Fin N => launchLaw g)
            {Z : Config N | ClusterStart P M 0 e ℓ δ Z ∧ ExteriorStart (P ∪ M)ᶜ N 0 R Rh w C₁ Z} := by
  obtain ⟨C₁, C, c₁, hC₁, hC, hc₁, hsub⟩ := pb_exterior_subset g hg
  obtain ⟨cb, hcb, hball⟩ := ball_probability g hg
  haveI := pb_launch_prob g hg
  refine ⟨C₁, C, min cb c₁, hC₁, hC, lt_min hcb hc₁, ?_⟩
  intro N k e ℓ δ R Rh w hN he hℓ0 hℓ1 hδ0 hδ1 hR hRh hw hη
  set c := min cb c₁ with hcdef
  have hcc₁ : c ≤ c₁ := min_le_right _ _
  have hccb : c ≤ cb := min_le_left _ _
  have hcpos : 0 < c := lt_min hcb hc₁
  have he0 : 0 ≤ Real.exp (-c₁ * w) := (Real.exp_pos _).le
  have hexp : Real.exp (-c₁ * w) ≤ Real.exp (-c * w) := Real.exp_le_exp.mpr (by nlinarith)
  have hη₁ : C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c₁ * w)) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hC.le) hη
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · -- no labels: the event is the whole space
    have hk : k = 0 := by omega
    subst hk
    have hall : ∀ Z : Config 0, ClusterStart (∅ : Finset (Fin 0)) (∅ : Finset (Fin 0)) 0 e ℓ δ Z ∧
        ExteriorStart (∅ ∪ ∅)ᶜ ((0 : ℕ) : ℝ) 0 R Rh w C₁ Z := fun Z =>
      ⟨⟨fun i hi => (Finset.notMem_empty i hi).elim, fun i hi => (Finset.notMem_empty i hi).elim⟩,
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun i _ => i.elim0,
          by rw [Finset.sum_eq_zero fun i _ => i.elim0]; simp,
          by rw [Finset.sum_eq_zero fun i _ => i.elim0]; simp⟩⟩
    have hset : {Z : Config 0 | ClusterStart (∅ : Finset (Fin 0)) (∅ : Finset (Fin 0)) 0 e ℓ δ Z ∧
        ExteriorStart (∅ ∪ ∅)ᶜ ((0 : ℕ) : ℝ) 0 R Rh w C₁ Z} = Set.univ :=
      Set.eq_univ_of_forall hall
    refine ⟨∅, ∅, rfl, rfl, Finset.disjoint_empty_right _, ?_, ?_⟩
    · rw [hset]; exact MeasurableSet.univ
    · rw [hset, measure_univ]
      norm_num
  · have hRh0 : 0 ≤ Rh := by linarith
    have hη₁nn : 0 ≤ C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c₁ * w)) :=
      mul_nonneg hC.le (add_nonneg (add_nonneg (pow_nonneg hRh0 3)
        (mul_nonneg (by positivity) (pow_nonneg hR.le 3))) he0)
    have hη1le : C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c₁ * w)) ≤ C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin N))) (n := k) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hcompl : (Finset.univ \ P).card = N - k := by
      rw [Finset.card_univ_diff, Fintype.card_fin, hPcard]
    obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ \ P) (n := k) (by rw [hcompl]; omega)
    have hdisj : Disjoint P M := Finset.disjoint_of_subset_right hMsub Finset.disjoint_sdiff
    have hcardU : (P ∪ M).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hdisj, hPcard, hMcard]; ring
    have hcardX : (((P ∪ M)ᶜ).card : ℝ) ≤ N := by
      have h1 := Finset.card_le_univ ((P ∪ M)ᶜ)
      rw [Fintype.card_fin] at h1
      exact_mod_cast h1
    obtain ⟨hEmeas, hEbound⟩ := hsub N (P ∪ M)ᶜ (N : ℝ) 0 R Rh w hcardX (by exact_mod_cast hNpos) hR hRh hw hη₁
    refine ⟨P, M, hPcard, hMcard, hdisj, ?_⟩
    obtain ⟨B, hB⟩ : ∃ B : Fin N → Set Phase, ∀ i, B i = if i ∈ P then
        {z : Phase | ‖z.1 - ((0 : Pos) + (3 * ℓ / 2) • e)‖ ≤ δ * ℓ ∧ ‖z.2‖ ≤ 1}
      else {z : Phase | ‖z.1 - ((0 : Pos) - (3 * ℓ / 2) • e)‖ ≤ δ * ℓ ∧ ‖z.2‖ ≤ 1} :=
      ⟨_, fun i => rfl⟩
    have hBm : ∀ i, MeasurableSet (B i) := by
      intro i
      rw [hB i]
      split_ifs
      · exact pb_box_meas _ _
      · exact pb_box_meas _ _
    have hnorm₁ : ‖(0 : Pos) + (3 * ℓ / 2) • e‖ ≤ 6 := by
      rw [zero_add, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hnorm₂ : ‖(0 : Pos) - (3 * ℓ / 2) • e‖ ≤ 6 := by
      rw [zero_sub, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hρ0 : 0 < δ * ℓ := mul_pos hδ0 hℓ0
    have hρ1 : δ * ℓ ≤ 1 := by nlinarith
    have hBbound : ∀ i ∈ P ∪ M, ENNReal.ofReal (c * (δ * ℓ) ^ 3) ≤ launchLaw g (B i) := by
      intro i _
      rw [hB i]
      have hmono : ENNReal.ofReal (c * (δ * ℓ) ^ 3) ≤ ENNReal.ofReal (cb * (δ * ℓ) ^ 3) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hccb (pow_nonneg hρ0.le 3))
      split_ifs with hiP
      · exact hmono.trans (hball _ _ hnorm₁ hρ0 hρ1)
      · exact hmono.trans (hball _ _ hnorm₂ hρ0 hρ1)
    set E : Set (Config N) := {Z : Config N | ExteriorStart (P ∪ M)ᶜ (N : ℝ) 0 R Rh w C₁ Z} with hEdef
    have hHset : {Z : Config N | ClusterStart P M 0 e ℓ δ Z ∧ ExteriorStart (P ∪ M)ᶜ (N : ℝ) 0 R Rh w C₁ Z} =
        E ∩ {Z : Config N | ∀ j ∈ P ∪ M, Z j ∈ B j} := by
      ext Z
      constructor
      · rintro ⟨hc, hE⟩
        refine ⟨hE, fun j hj => ?_⟩
        rw [hB j]
        rcases Finset.mem_union.1 hj with hjP | hjM
        · rw [if_pos hjP]; exact hc.plus j hjP
        · have hjP' : j ∉ P := fun h => Finset.disjoint_left.mp hdisj h hjM
          rw [if_neg hjP']; exact hc.minus j hjM
      · rintro ⟨hE, hall⟩
        refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hE⟩
        · have h := hall i (Finset.mem_union_left _ hi)
          rw [hB i, if_pos hi] at h
          exact h
        · have hiP' : i ∉ P := fun h => Finset.disjoint_left.mp hdisj h hi
          have h := hall i (Finset.mem_union_right _ hi)
          rw [hB i, if_neg hiP'] at h
          exact h
    have hinv : ∀ i ∈ P ∪ M, ∀ (Y : Config N) (z : Phase), Function.update Y i z ∈ E ↔ Y ∈ E :=
      fun i hi Y z => pbES_update (fun h => (Finset.mem_compl.1 h) hi) Y z
    have hprod := pb_prod_bound (launchLaw g) E hEmeas B hBm (ENNReal.ofReal (c * (δ * ℓ) ^ 3))
      (P ∪ M) hinv hBbound
    rw [hcardU] at hprod
    have hlow : ENNReal.ofReal (1 / 2 * Real.exp (-(2 * (N : ℝ) * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)))))) ≤
        Measure.pi (fun _ : Fin N => launchLaw g) E := by
      have hN0 : (0 : ℝ) ≤ N := by positivity
      have hcard0 : (0 : ℝ) ≤ (((P ∪ M)ᶜ).card : ℝ) := by positivity
      have hk : 2 * (((P ∪ M)ᶜ).card : ℝ) * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c₁ * w))) ≤
          2 * (N : ℝ) * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w))) := by
        have := mul_le_mul hcardX hη1le hη₁nn hN0
        nlinarith
      have hexp : Real.exp (-(2 * (N : ℝ) * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w))))) ≤
          Real.exp (-(2 * (((P ∪ M)ᶜ).card : ℝ) * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c₁ * w))))) :=
        Real.exp_le_exp.mpr (by linarith)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hEbound
      exact mul_le_mul_of_nonneg_left hexp (by norm_num)
    rw [hHset]
    refine ⟨hEmeas.inter (pb_forall_meas _ B hBm), ?_⟩
    calc ENNReal.ofReal ((c * (δ * ℓ) ^ 3) ^ (2 * k) *
            (1 / 2 * Real.exp (-(2 * N * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)))))))
        = ENNReal.ofReal (c * (δ * ℓ) ^ 3) ^ (2 * k) *
            ENNReal.ofReal (1 / 2 * Real.exp (-(2 * (N : ℝ) * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)))))) := by
          rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hcpos.le (pow_nonneg (mul_nonneg hδ0.le hℓ0.le) 3)) _),
            ENNReal.ofReal_pow (mul_nonneg hcpos.le (pow_nonneg (mul_nonneg hδ0.le hℓ0.le) 3))]
      _ ≤ ENNReal.ofReal (c * (δ * ℓ) ^ 3) ^ (2 * k) * Measure.pi (fun _ : Fin N => launchLaw g) E := by
          gcongr
      _ ≤ Measure.pi (fun _ : Fin N => launchLaw g) (E ∩ {Z : Config N | ∀ j ∈ P ∪ M, Z j ∈ B j}) := hprod

end ChaosF.BarrierProofs
