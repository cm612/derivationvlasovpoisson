module
public import ChaosF.Section2.LikelihoodDefs
public import ChaosF.Setting.Basic
public import RepulsiveChaos.Infra.Product

/-! # `triple_sum_test`, the centred part: conditional concentration (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Resampling the coordinates of `B` preserves a product measure. -/
theorem trp_resample {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (B : Finset (Fin N)) :
    MeasurePreserving (fun x : (Fin N → Phase) × (Fin N → Phase) => B.piecewise x.2 x.1)
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) (Measure.pi fun _ : Fin N => μ) := by
  have hm : Measurable (fun x : (Fin N → Phase) × (Fin N → Phase) => B.piecewise x.2 x.1) := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i ∈ B
    · simp only [Finset.piecewise_eq_of_mem B _ _ hi]; fun_prop
    · simp only [Finset.piecewise_eq_of_notMem B _ _ hi]; fun_prop
  refine ⟨hm, Eq.symm (Measure.pi_eq fun s hs => ?_)⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun x : (Fin N → Phase) × (Fin N → Phase) => B.piecewise x.2 x.1) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i => if i ∈ B then Set.univ else s i) ×ˢ
        (Set.univ.pi fun i => if i ∈ B then s i else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro i <;> by_cases hi : i ∈ B <;> simp only [hi, if_true, if_false, Set.mem_univ]
      · simpa only [Finset.piecewise_eq_of_notMem B _ _ hi] using h i
      · simpa only [Finset.piecewise_eq_of_mem B _ _ hi] using h i
    · intro h i
      by_cases hi : i ∈ B
      · simpa only [Finset.piecewise_eq_of_mem B _ _ hi, hi, if_true] using h.2 i
      · simpa only [Finset.piecewise_eq_of_notMem B _ _ hi, hi, if_false] using h.1 i
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B <;> simp [hi]

theorem trp_fubini_le {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (B : Finset (Fin N))
    (S : Set (Fin N → Phase)) (hS : MeasurableSet S) (c : ℝ≥0∞)
    (h : ∀ Z₀, (Measure.pi fun _ : Fin N => μ) {w | B.piecewise w Z₀ ∈ S} ≤ c) :
    (Measure.pi fun _ : Fin N => μ) S ≤ c := by
  have hp := trp_resample μ B
  rw [← hp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hS.preimage hp.measurable)]
  refine (lintegral_mono (g := fun _ => c) fun Z₀ => h Z₀).trans ?_
  simp

variable {N : ℕ}

noncomputable def trpD (μ : Measure Phase) (M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)) (t : ℝ) (z : Phase) : Pos →L[ℝ] ℝ :=
  ∫ w, M t z w ∂μ

noncomputable def trpX (μ : Measure Phase) (ν : Measure ℝ) (M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ))
    (P : (Fin N → Phase) → ℝ → Fin N → Pos) (h : ℝ) (A : Finset (Fin N)) (Z : Fin N → Phase) (j : Fin N) : ℝ :=
  h * ∑ i ∈ A, ∫ t, (M t (Z i) (Z j) - trpD μ M t (Z i)) (P Z t i) ∂ν

noncomputable def trpVar (μ : Measure Phase) (ν : Measure ℝ) (M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ))
    (P : (Fin N → Phase) → ℝ → Fin N → Pos) (h : ℝ) (A B : Finset (Fin N)) (Z : Fin N → Phase) : ℝ :=
  ∑ j ∈ B, ∫ w, (trpX μ ν M P h A (Function.update Z j w) j) ^ 2 ∂μ

/-- The data of the centred estimate. -/
structure TrpCenData (μ : Measure Phase) (M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ))
    (P : (Fin N → Phase) → ℝ → Fin N → Pos) (C A B : Finset (Fin N)) (MB PB : ℝ) : Prop where
  M_meas : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2
  M_bound : ∀ t z w, ‖M t z w‖ ≤ MB
  P_meas : ∀ i, Measurable fun x : (Fin N → Phase) × ℝ => P x.1 x.2 i
  P_bound : ∀ Z t i, ‖P Z t i‖ ≤ PB
  P_dep : ∀ Z Z' : Fin N → Phase, (∀ k ∈ C, Z k = Z' k) → ∀ t, ∀ i ∈ A, P Z t i = P Z' t i
  sub : A ⊆ C
  disj : Disjoint C B

theorem trpD_meas {μ : Measure Phase} [IsProbabilityMeasure μ] {M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)}
    (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2) :
    Measurable fun x : ℝ × Phase => trpD μ M x.1 x.2 := by
  have : Measurable fun y : (ℝ × Phase) × Phase => M y.1.1 y.1.2 y.2 :=
    hM.comp (show Measurable fun y : (ℝ × Phase) × Phase => (y.1.1, y.1.2, y.2) by fun_prop)
  exact (this.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem trpD_bound {μ : Measure Phase} [IsProbabilityMeasure μ] {M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)}
    {MB : ℝ} (hM : ∀ t z w, ‖M t z w‖ ≤ MB) (t : ℝ) (z : Phase) : ‖trpD μ M t z‖ ≤ MB := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := M t z) (C := MB) (ae_of_all _ (hM t z))
  simpa [trpD] using this

theorem trpX_meas {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)} {P : (Fin N → Phase) → ℝ → Fin N → Pos} {C A B : Finset (Fin N)}
    {MB PB : ℝ} (h : ℝ) (H : TrpCenData μ M P C A B MB PB) (j : Fin N) :
    Measurable fun Z => trpX μ ν M P h A Z j := by
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  have h1 : Measurable fun y : (Fin N → Phase) × ℝ => M y.2 (y.1 i) (y.1 j) :=
    H.M_meas.comp (show Measurable fun y : (Fin N → Phase) × ℝ => (y.2, y.1 i, y.1 j) by fun_prop)
  have h2 : Measurable fun y : (Fin N → Phase) × ℝ => trpD μ M y.2 (y.1 i) :=
    (trpD_meas H.M_meas).comp (show Measurable fun y : (Fin N → Phase) × ℝ => (y.2, y.1 i) by fun_prop)
  have h3 : Measurable fun y : (Fin N → Phase) × ℝ =>
      (M y.2 (y.1 i) (y.1 j) - trpD μ M y.2 (y.1 i)) (P y.1 y.2 i) :=
    (isBoundedBilinearMap_apply.continuous.measurable2 (h1.sub h2) (H.P_meas i))
  exact (h3.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- **The centred part**: given the conditioned marks, the columns are independent and centred. -/
theorem trp_cen (a γ θ : ℝ) (ha : 0 < a) (hγ : 0 < γ) (hθ : 0 < θ) : ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν]
      (M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)) (P : (Fin N → Phase) → ℝ → Fin N → Pos) (h : ℝ)
      (C A B : Finset (Fin N)) (MB PB b : ℝ), TrpCenData μ M P C A B MB PB → 0 < b →
    ∃ Bad : Set (Fin N → Phase), MeasurableSet Bad ∧
      (Measure.pi fun _ : Fin N => μ) Bad ≤ ENNReal.ofReal (Real.exp (-a * (N : ℝ) ^ (θ + η))) ∧
      ∀ Z ∉ Bad, (∀ j ∈ B, |trpX μ ν M P h A Z j| ≤ b * (N : ℝ) ^ (-γ)) →
        trpVar μ ν M P h A B Z ≤ (N : ℝ) ^ (θ - γ) * b ^ 2 →
        |∑ j ∈ B, trpX μ ν M P h A Z j| < b * (N : ℝ) ^ (θ - η) := by
  obtain ⟨η, hη, N₀, hcs⟩ := RepulsiveChaos.conditional_signed_test a γ θ hγ hθ ha
  refine ⟨η, hη, N₀, fun N hN μ _ ν _ M P h C A B MB PB b H hb => ?_⟩
  set Bad : Set (Fin N → Phase) := {Z | (∀ j ∈ B, |trpX μ ν M P h A Z j| ≤ b * (N : ℝ) ^ (-γ)) ∧
    trpVar μ ν M P h A B Z ≤ (N : ℝ) ^ (θ - γ) * b ^ 2 ∧
    b * (N : ℝ) ^ (θ - η) ≤ |∑ j ∈ B, trpX μ ν M P h A Z j|} with hBad
  have hXm := trpX_meas (ν := ν) h H
  have hVm : Measurable (trpVar μ ν M P h A B) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have : Measurable fun y : (Fin N → Phase) × Phase => trpX μ ν M P h A (Function.update y.1 j y.2) j :=
      (hXm j).comp (show Measurable fun y : (Fin N → Phase) × Phase => Function.update y.1 j y.2 from
        measurable_update' (a := j) |>.comp measurable_id)
    exact ((this.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hBm : MeasurableSet Bad := by
    rw [hBad, Set.setOf_and, Set.setOf_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · have : {Z : Fin N → Phase | ∀ j ∈ B, |trpX μ ν M P h A Z j| ≤ b * (N : ℝ) ^ (-γ)} =
          ⋂ j ∈ B, {Z | |trpX μ ν M P h A Z j| ≤ b * (N : ℝ) ^ (-γ)} := by ext; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hXm j).abs measurable_const
    · exact measurableSet_le hVm measurable_const
    · exact measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => hXm j).abs
  refine ⟨Bad, hBm, ?_, fun Z hZ h1 h2 => ?_⟩
  swap
  · by_contra hcon
    exact hZ ⟨h1, h2, not_lt.1 hcon⟩
  refine trp_fubini_le μ B Bad hBm _ fun Z₀ => ?_
  -- the columns as functions of one mark
  set Y : Fin N → Phase → ℝ := fun j x => if j ∈ B then trpX μ ν M P h A (Function.update Z₀ j x) j else 0 with hY
  have hAB : ∀ i ∈ A, i ∉ B := fun i hi hiB => disjoint_left.1 H.disj (H.sub hi) hiB
  have hPZ : ∀ w : Fin N → Phase, ∀ t, ∀ i ∈ A, P (B.piecewise w Z₀) t i = P Z₀ t i := fun w t i hi =>
    H.P_dep _ _ (fun k hk => Finset.piecewise_eq_of_notMem B _ _ (disjoint_left.1 H.disj hk)) t i hi
  have hPu : ∀ j ∈ B, ∀ x, ∀ t, ∀ i ∈ A, P (Function.update Z₀ j x) t i = P Z₀ t i := fun j hj x t i hi =>
    H.P_dep _ _ (fun k hk => Function.update_of_ne (fun e : k = j => disjoint_left.1 H.disj hk (e ▸ hj)) _ _) t i hi
  have hform : ∀ j ∈ B, ∀ x, trpX μ ν M P h A (Function.update Z₀ j x) j =
      h * ∑ i ∈ A, ∫ t, (M t (Z₀ i) x - trpD μ M t (Z₀ i)) (P Z₀ t i) ∂ν := by
    intro j hj x
    unfold trpX
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := fun e => hAB i hi (e ▸ hj)
    congr 1
    funext t
    rw [hPu j hj x t i hi, Function.update_of_ne hij, Function.update_self]
  have hmerge : ∀ w : Fin N → Phase, ∀ j ∈ B, trpX μ ν M P h A (B.piecewise w Z₀) j = Y j (w j) := by
    intro w j hj
    rw [hY]; simp only [if_pos hj]
    rw [hform j hj]
    unfold trpX
    congr 1
    refine sum_congr rfl fun i hi => ?_
    congr 1
    funext t
    rw [hPZ w t i hi, Finset.piecewise_eq_of_notMem B _ _ (hAB i hi), Finset.piecewise_eq_of_mem B _ _ hj]
  have hVar : ∀ w : Fin N → Phase, trpVar μ ν M P h A B (B.piecewise w Z₀) = ∑ j, ∫ x, (Y j x) ^ 2 ∂μ := by
    intro w
    have h0 : ∑ j, ∫ x, (Y j x) ^ 2 ∂μ = ∑ j ∈ B, ∫ x, (Y j x) ^ 2 ∂μ :=
      (sum_subset (subset_univ B) fun j _ hj => by simp [hY, hj]).symm
    rw [h0]
    refine sum_congr rfl fun j hj => ?_
    congr 1
    funext x
    rw [hY]; simp only [if_pos hj]
    rw [hform j hj]
    unfold trpX
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := fun e => hAB i hi (e ▸ hj)
    congr 1
    funext t
    rw [Function.update_of_ne hij, Function.update_self, Finset.piecewise_eq_of_notMem B _ _ (hAB i hi)]
    congr 1
    exact (H.P_dep _ _ (fun k hk => by
      rw [Function.update_of_ne (fun e : k = j => disjoint_left.1 H.disj hk (e ▸ hj)),
        Finset.piecewise_eq_of_notMem B _ _ (disjoint_left.1 H.disj hk)]) t i hi)
  by_cases hV : ∑ j, ∫ x, (Y j x) ^ 2 ∂μ ≤ (N : ℝ) ^ (θ - γ) * b ^ 2
  swap
  · have : {w : Fin N → Phase | B.piecewise w Z₀ ∈ Bad} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => hV ?_
      rw [← hVar w]; exact hw.2.1
    rw [this]; simp
  have hMB : 0 ≤ MB := (norm_nonneg _).trans (H.M_bound 0 0 0)
  -- properties of the columns
  have hYm : ∀ j, Measurable (Y j) := by
    intro j
    by_cases hj : j ∈ B
    · rw [hY]; simp only [if_pos hj]
      exact (hXm j).comp (measurable_update Z₀)
    · rw [hY]; simp only [if_neg hj]; exact measurable_const
  have hPm : ∀ i, Measurable fun t => P Z₀ t i := fun i => (H.P_meas i).comp measurable_prodMk_left
  have hGm : ∀ i, Measurable fun y : Phase × ℝ => (M y.2 (Z₀ i) y.1 - trpD μ M y.2 (Z₀ i)) (P Z₀ y.2 i) := by
    intro i
    have h1 : Measurable fun y : Phase × ℝ => M y.2 (Z₀ i) y.1 :=
      H.M_meas.comp (show Measurable fun y : Phase × ℝ => (y.2, Z₀ i, y.1) by fun_prop)
    have h2 : Measurable fun y : Phase × ℝ => trpD μ M y.2 (Z₀ i) :=
      (trpD_meas H.M_meas).comp (show Measurable fun y : Phase × ℝ => (y.2, Z₀ i) by fun_prop)
    exact isBoundedBilinearMap_apply.continuous.measurable2 (h1.sub h2) ((hPm i).comp measurable_snd)
  have hGb : ∀ i x t, ‖(M t (Z₀ i) x - trpD μ M t (Z₀ i)) (P Z₀ t i)‖ ≤ (2 * MB) * PB := by
    intro i x t
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (H.P_bound _ _ _) (norm_nonneg _) (by positivity))
    refine (norm_sub_le _ _).trans ?_
    linarith [H.M_bound t (Z₀ i) x, trpD_bound (μ := μ) H.M_bound t (Z₀ i)]
  have hGi : ∀ i, Integrable (Function.uncurry fun (x : Phase) (t : ℝ) =>
      (M t (Z₀ i) x - trpD μ M t (Z₀ i)) (P Z₀ t i)) (μ.prod ν) := fun i =>
    Integrable.of_bound (hGm i).aestronglyMeasurable _ (ae_of_all _ fun y => hGb i y.1 y.2)
  have hIi : ∀ i, Integrable (fun x => ∫ t, (M t (Z₀ i) x - trpD μ M t (Z₀ i)) (P Z₀ t i) ∂ν) μ := fun i =>
    (hGi i).integral_prod_left
  have hYc : ∀ j, ∫ x, Y j x ∂μ = 0 := by
    intro j
    by_cases hj : j ∈ B
    swap
    · simp [hY, hj]
    have e : (fun x => Y j x) = fun x => h * ∑ i ∈ A, ∫ t, (M t (Z₀ i) x - trpD μ M t (Z₀ i)) (P Z₀ t i) ∂ν := by
      funext x; rw [hY]; simp only [if_pos hj]; exact hform j hj x
    rw [e, integral_const_mul, integral_finsetSum _ fun i _ => hIi i]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)
    rw [integral_integral_swap (hGi i)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    change ∫ x, (M t (Z₀ i) x - trpD μ M t (Z₀ i)) (P Z₀ t i) ∂μ = 0
    have hMi : Integrable (M t (Z₀ i)) μ :=
      Integrable.of_bound (H.M_meas.comp (show Measurable fun x : Phase => (t, Z₀ i, x) by fun_prop)).aestronglyMeasurable
        MB (ae_of_all _ fun x => H.M_bound _ _ _)
    have hs : Integrable (fun x => M t (Z₀ i) x - trpD μ M t (Z₀ i)) μ := hMi.sub (integrable_const _)
    have h0 : ∫ x, (M t (Z₀ i) x - trpD μ M t (Z₀ i)) ∂μ = 0 := by
      rw [integral_sub hMi (integrable_const _)]; simp [trpD]
    rw [← ContinuousLinearMap.integral_apply hs (P Z₀ t i), h0]; rfl
  have hYb : ∀ j x, |Y j x| ≤ |h| * ∑ _i ∈ A, (2 * MB) * PB * ν.real Set.univ := by
    intro j x
    by_cases hj : j ∈ B
    swap
    · simp only [hY, if_neg hj, abs_zero]
      have : 0 ≤ PB := (norm_nonneg _).trans (H.P_bound Z₀ 0 j)
      exact mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => by positivity)
    have e : Y j x = h * ∑ i ∈ A, ∫ t, (M t (Z₀ i) x - trpD μ M t (Z₀ i)) (P Z₀ t i) ∂ν := by
      rw [hY]; simp only [if_pos hj]; exact hform j hj x
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ (hGb i x))
  have hYi : ∀ j, Integrable (Y j) μ := fun j =>
    Integrable.of_bound (hYm j).aestronglyMeasurable _ (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hYb j x)
  have hY2 : ∀ j, Integrable (fun x => (Y j x) ^ 2) μ := fun j =>
    Integrable.of_bound ((hYm j).pow_const 2).aestronglyMeasurable
      ((|h| * ∑ _i ∈ A, (2 * MB) * PB * ν.real Set.univ) ^ 2) (ae_of_all _ fun x => by
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hYb j x) 2)
  have key := hcs N hN Phase (fun _ => μ) Y b hb (fun j => ⟨hYm j, hYi j, hY2 j, hYc j⟩) hV
  refine (measure_mono fun w hw => ?_).trans key
  obtain ⟨h1, _, h3⟩ := hw
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j ∈ B
    · rw [← hmerge w j hj]; exact h1 j hj
    · simp only [hY, if_neg hj, abs_zero]; positivity
  · have e : ∑ j, Y j (w j) = ∑ j ∈ B, trpX μ ν M P h A (B.piecewise w Z₀) j := by
      rw [sum_congr rfl (hmerge w)]
      exact (sum_subset (subset_univ B) fun j _ hj => by simp [hY, hj]).symm
    rw [e]; exact h3

/-- The two conditions of `trp_cen` from the pointwise data: sup of the impulses, their squares, and the rows of `V` and of its Gram kernel. -/
theorem trp_cen_det {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)} {P : (Fin N → Phase) → ℝ → Fin N → Pos} {C A B : Finset (Fin N)}
    {MB PB : ℝ} (h : ℝ) (hh : 0 ≤ h) (H : TrpCenData μ M P C A B MB PB) (V : Phase → Phase → ℝ)
    (hV : ∀ z w, V z w = h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν) (Z : Fin N → Phase) (s : Fin N → ℝ)
    (hs : ∀ i ∈ A, ∀ t, ‖P Z t i‖ ≤ s i) :
    (∀ j, |trpX μ ν M P h A Z j| ≤ ∑ i ∈ A, V (Z i) (Z j) * s i) ∧
    trpVar μ ν M P h A B Z ≤ ∑ j ∈ B, ∫ w, (∑ i ∈ A, V (Z i) w * s i) ^ 2 ∂μ := by
  have hMB : 0 ≤ MB := (norm_nonneg _).trans (H.M_bound 0 0 0)
  have hnm : ∀ z, Measurable fun y : Phase × ℝ => ‖M y.2 z y.1 - trpD μ M y.2 z‖ := by
    intro z
    have h1 : Measurable fun y : Phase × ℝ => M y.2 z y.1 :=
      H.M_meas.comp (show Measurable fun y : Phase × ℝ => (y.2, z, y.1) by fun_prop)
    have h2 : Measurable fun y : Phase × ℝ => trpD μ M y.2 z :=
      (trpD_meas H.M_meas).comp (show Measurable fun y : Phase × ℝ => (y.2, z) by fun_prop)
    exact (h1.sub h2).norm
  have hnb : ∀ z w t, ‖M t z w - trpD μ M t z‖ ≤ 2 * MB := fun z w t =>
    (norm_sub_le _ _).trans (by linarith [H.M_bound t z w, trpD_bound (μ := μ) H.M_bound t z])
  have hni : ∀ z w, Integrable (fun t => ‖M t z w - trpD μ M t z‖) ν := fun z w =>
    Integrable.of_bound ((hnm z).comp measurable_prodMk_left).aestronglyMeasurable (2 * MB)
      (ae_of_all _ fun t => by rw [norm_norm]; exact hnb z w t)
  have hcol : ∀ (Z' : Fin N → Phase) (j : Fin N), (∀ i ∈ A, ∀ t, ‖P Z' t i‖ ≤ s i) →
      |trpX μ ν M P h A Z' j| ≤ ∑ i ∈ A, V (Z' i) (Z' j) * s i := by
    intro Z' j hs'
    unfold trpX
    rw [abs_mul, abs_of_nonneg hh]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hh).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [hV, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh
    rw [← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hni _ _).mul_const _) (ae_of_all _ fun t => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hs' i hi t) (norm_nonneg _))
  refine ⟨fun j => hcol Z j hs, sum_le_sum fun j hj => ?_⟩
  have hVm : ∀ z, Measurable (V z) := by
    intro z
    have : V z = fun w => h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν := funext (hV z)
    rw [this]
    exact measurable_const.mul ((hnm z).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hVb : ∀ z w, |V z w| ≤ h * (2 * MB * ν.real Set.univ) := by
    intro z w
    rw [hV, abs_mul, abs_of_nonneg hh, ← Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (ae_of_all _ fun t => ?_)) hh
    rw [norm_norm]; exact hnb z w t
  have hsum_m : Measurable fun w => ∑ i ∈ A, V (Z i) w * s i :=
    Finset.measurable_sum _ fun i _ => (hVm _).mul_const _
  have hsum_i : Integrable (fun w => (∑ i ∈ A, V (Z i) w * s i) ^ 2) μ := by
    refine Integrable.of_bound (hsum_m.pow_const 2).aestronglyMeasurable
      ((∑ i ∈ A, h * (2 * MB * ν.real Set.univ) * |s i|) ^ 2) (ae_of_all _ fun w => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) 2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hVb _ _) (abs_nonneg _)
  have hAB : ∀ i ∈ A, i ≠ j := fun i hi e => disjoint_left.1 H.disj (H.sub hi) (e ▸ hj)
  refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hsum_i (ae_of_all _ fun w => ?_)
  have hPw : ∀ i ∈ A, ∀ t, ‖P (Function.update Z j w) t i‖ ≤ s i := by
    intro i hi t
    rw [H.P_dep (Function.update Z j w) Z
      (fun k hk => Function.update_of_ne (fun e : k = j => disjoint_left.1 H.disj hk (e ▸ hj)) _ _) t i hi]
    exact hs i hi t
  have h1 := hcol (Function.update Z j w) j hPw
  have e : ∑ i ∈ A, V (Function.update Z j w i) (Function.update Z j w j) * s i = ∑ i ∈ A, V (Z i) w * s i :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (hAB i hi), Function.update_self]
  rw [e] at h1
  change (trpX μ ν M P h A (Function.update Z j w) j) ^ 2 ≤ (∑ i ∈ A, V (Z i) w * s i) ^ 2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

end ChaosF.Proofs
