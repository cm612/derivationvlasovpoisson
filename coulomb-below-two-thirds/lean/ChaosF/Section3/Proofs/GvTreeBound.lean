module

public import ChaosF.Section3.Proofs.GvTreeMap

/-! # Part F, Section 3: the measure bound for the tree set (step (C) of `group_visit_mean`)

For the product law `ν = (markLaw f t₀)^{⊗(n+1)}` (density `≤ Cf` in each factor) and a cover of the linked pairs by
boxes `B k = closedBall 0 (ρ₁ k) ×ˢ closedBall 0 (ρ₂ k)`, the set of linked tree configurations inside a set `Hset`
has `ν`-measure at most `(ofReal Cf)^(n+1) · (C₁ · ofReal σ)^n · M`, where `M` bounds the volume of every
root section of the preimage of `Hset`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The product of lintegrals over `Measure.pi` (Fubini for the product of one-variable integrands). -/
lemma gv_lint_pi : ∀ (m : ℕ) (h : Fin m → Phase → ℝ≥0∞), (∀ i, Measurable (h i)) →
    ∫⁻ x, ∏ i, h i (x i) ∂(Measure.pi fun _ : Fin m => (volume : Measure Phase)) =
      ∏ i, ∫⁻ z, h i z ∂volume := by
  intro m
  induction m with
  | zero => intro h _; simp
  | succ m ih =>
    intro h hm
    have hsplit : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase) (Fin.last m))
        volume (volume.prod volume) := gm_split_mp m
    let G : Phase × (Fin m → Phase) → ℝ≥0∞ :=
      fun p => h (Fin.last m) p.1 * ∏ j : Fin m, h (Fin.castSucc j) (p.2 j)
    have hGm : Measurable G := by
      refine ((hm _).comp measurable_fst).mul ?_
      exact Finset.measurable_prod _ (fun j _ => (hm _).comp ((measurable_pi_apply j).comp measurable_snd))
    have hG : ∀ x : Fin (m + 1) → Phase, ∏ i, h i (x i) =
        G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase) (Fin.last m) x) := by
      intro x
      rw [Fin.prod_univ_castSucc]
      simp [G, MeasurableEquiv.piFinSuccAbove_apply, mul_comm, Fin.init]
    have hm1 : Measurable (fun z : Phase => h (Fin.last m) z) := hm _
    have hm2 : Measurable (fun y : Fin m → Phase => ∏ j : Fin m, h (Fin.castSucc j) (y j)) :=
      Finset.measurable_prod _ (fun j _ => (hm _).comp (measurable_pi_apply j))
    calc ∫⁻ x, ∏ i, h i (x i) ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure Phase))
        = ∫⁻ x, G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase) (Fin.last m) x)
            ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure Phase)) :=
          lintegral_congr fun x => hG x
      _ = ∫⁻ p, G p ∂(volume.prod volume) := hsplit.lintegral_comp hGm
      _ = (∫⁻ z, h (Fin.last m) z ∂volume) *
            ∫⁻ y, ∏ j : Fin m, h (Fin.castSucc j) (y j) ∂(Measure.pi fun _ : Fin m => (volume : Measure Phase)) :=
          lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
      _ = (∫⁻ z, h (Fin.last m) z ∂volume) * ∏ j : Fin m, ∫⁻ z, h (Fin.castSucc j) z ∂volume := by
          rw [ih (fun j => h (Fin.castSucc j)) (fun j => hm _)]
      _ = ∏ i, ∫⁻ z, h i z ∂volume := by
          rw [Fin.prod_univ_castSucc]; ring

/-- A continuous-in-`z` density: `f t` is continuous on the padded window. -/
lemma gv_cont_slice (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f) (t : ℝ)
    (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h1 : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have h2 : ContinuousOn (fun z : Phase => f t z) univ := by
    refine h1.comp (continuous_const.prodMk continuous_id : Continuous fun z : Phase => (t, z)).continuousOn ?_
    intro z _
    exact ⟨ht, trivial⟩
  exact continuousOn_univ.mp h2

/-- **Product density bound.** A product of measures with densities `≤ Cg` has `Measure.pi`-mass at most `Cg^m` times the volume. -/
lemma gv_pi_density (m : ℕ) (g : Phase → ℝ) (Cg : ℝ) (hgm : Measurable g) (hg : ∀ z, 0 < g z ∧ g z ≤ Cg)
    (S : Set (Fin m → Phase)) (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin m => CoulombCutoff.initialMeasure g) S ≤ ENNReal.ofReal Cg ^ m * volume S := by
  have hdm : Measurable (fun z => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hgm
  haveI hSF : SigmaFinite (CoulombCutoff.initialMeasure g) := by
    show SigmaFinite ((volume : Measure Phase).withDensity (fun z => ((g z).toNNReal : ℝ≥0∞)))
    exact SigmaFinite.withDensity (fun z => (g z).toNNReal)
  have heq : Measure.pi (fun _ : Fin m => CoulombCutoff.initialMeasure g) =
      (volume : Measure (Fin m → Phase)).withDensity (fun x => ∏ i, ENNReal.ofReal (g (x i))) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : ∀ x : Fin m → Phase, (Set.pi univ s).indicator (fun x => ∏ i, ENNReal.ofReal (g (x i))) x =
        ∏ i, (s i).indicator (fun z => ENNReal.ofReal (g z)) (x i) := by
      intro x
      by_cases hx : ∀ i, x i ∈ s i
      · have hx' : x ∈ Set.pi univ s := fun i _ => hx i
        rw [indicator_of_mem hx']
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i) (fun z => ENNReal.ofReal (g z))).symm
      · have hx' : x ∉ Set.pi univ s := fun h => hx fun i => h i (mem_univ i)
        rw [indicator_of_notMem hx']
        push Not at hx
        obtain ⟨i, hi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    simp_rw [hind]
    rw [volume_pi, gv_lint_pi m (fun i z => (s i).indicator (fun z => ENNReal.ofReal (g z)) z)
      (fun i => hdm.indicator (hs i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), CoulombCutoff.initialMeasure, withDensity_apply _ (hs i)]
  rw [heq, withDensity_apply _ hS]
  calc ∫⁻ x in S, ∏ i, ENNReal.ofReal (g (x i))
      ≤ ∫⁻ _ in S, ENNReal.ofReal Cg ^ m := by
        refine lintegral_mono fun x => ?_
        calc ∏ i, ENNReal.ofReal (g (x i)) ≤ ∏ _i : Fin m, ENNReal.ofReal Cg :=
              Finset.prod_le_prod' fun i _ => ENNReal.ofReal_le_ofReal (hg _).2
          _ = ENNReal.ofReal Cg ^ m := by simp
    _ = ENNReal.ofReal Cg ^ m * volume S := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- The box `closedBall 0 ρ₁ ×ˢ closedBall 0 ρ₂` in phase space. -/
noncomputable def gvBox (ρ₁ ρ₂ : ℝ) : Set Phase := Metric.closedBall (0 : Pos) ρ₁ ×ˢ Metric.closedBall (0 : Pos) ρ₂

lemma gvBox_meas (ρ₁ ρ₂ : ℝ) : MeasurableSet (gvBox ρ₁ ρ₂) :=
  measurableSet_closedBall.prod measurableSet_closedBall

lemma gvBox_neg (ρ₁ ρ₂ : ℝ) (p : Phase) (hp : p ∈ gvBox ρ₁ ρ₂) : -p ∈ gvBox ρ₁ ρ₂ := by
  simp only [gvBox, Set.mem_prod, mem_closedBall_zero_iff, Prod.fst_neg, Prod.snd_neg, norm_neg] at hp ⊢
  exact hp

/-- The volume of a box: `(C₀ ρ₁³)(C₀ ρ₂³) = C₀² ρ₁³ρ₂³`. -/
lemma gv_box_vol (ρ₁ ρ₂ : ℝ) (h1 : 0 ≤ ρ₁) (h2 : 0 ≤ ρ₂) :
    volume (gvBox ρ₁ ρ₂) = ENNReal.ofReal (sp_C0 ^ 2 * (ρ₁ ^ 3 * ρ₂ ^ 3)) := by
  have hv := sp_vol_box 0 ρ₁ ρ₂ h1 h2
  simp only [Prod.fst_zero, Prod.snd_zero] at hv
  unfold gvBox
  rw [hv, ← ENNReal.ofReal_mul (mul_nonneg sp_C0_nonneg (pow_nonneg h1 3))]
  congr 1
  ring

/-- The set of vertex configurations, whose increments lie in the boxes `B u`, and whose vertex set lies in `Hset`. -/
def gvT {n : ℕ} (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1))
    (Hset : Set (Fin (n + 1) → Phase)) (B : Fin n → Set Phase) : Set (Fin (n + 1) → Phase) :=
  {y | y ∈ Hset ∧ ∀ u : Fin n, (gmInv n Fl parent y).2 u ∈ B u}

lemma gvT_meas (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1))
    (Hset : Set (Fin (n + 1) → Phase)) (hH : MeasurableSet Hset) (B : Fin n → Set Phase)
    (hB : ∀ u, MeasurableSet (B u)) : MeasurableSet (gvT Fl parent Hset B) := by
  have hinv := gm_inv_measurable n Fl parent
  have heq : gvT Fl parent Hset B =
      Hset ∩ ⋂ u : Fin n, (fun y => (gmInv n Fl parent y).2 u) ⁻¹' B u := by
    ext y
    simp [gvT]
  rw [heq]
  refine hH.inter (MeasurableSet.iInter fun u => ?_)
  exact ((measurable_pi_apply u).comp (measurable_snd.comp hinv)) (hB u)

/-- **Fubini bound for one cover choice.** The volume of the preimage of the boxed set is at most `M` times the volume
of the product of the boxes. -/
lemma gv_fubini (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (hFl : ∀ u, MeasurePreserving (Fl u) volume volume)
    (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1)
    (Hset : Set (Fin (n + 1) → Phase)) (hH : MeasurableSet Hset) (B : Fin n → Set Phase) (hB : ∀ u, MeasurableSet (B u))
    (M : ℝ≥0∞) (hM : ∀ w : Fin n → Phase, volume {z : Phase | gmTree n Fl parent (z, w) ∈ Hset} ≤ M) :
    volume (gmTree n Fl parent ⁻¹' gvT Fl parent Hset B) ≤ M * ∏ u, volume (B u) := by
  set P : Set (Phase × (Fin n → Phase)) := gmTree n Fl parent ⁻¹' Hset ∩ (Prod.snd ⁻¹' Set.pi univ B) with hPdef
  have hpre : gmTree n Fl parent ⁻¹' gvT Fl parent Hset B = P := by
    ext p
    simp [hPdef, gvT, gm_inv_tree n Fl parent hpar]
  have hPm : MeasurableSet P :=
    ((gm_measurePreserving n Fl hFl parent hpar).measurable hH).inter
      (measurable_snd (MeasurableSet.univ_pi hB))
  rw [hpre, Measure.volume_eq_prod, Measure.prod_apply_symm hPm]
  calc ∫⁻ w, volume ((fun z => (z, w)) ⁻¹' P) ∂volume
      ≤ ∫⁻ w, (Set.pi univ B).indicator (fun _ => M) w ∂volume := by
        refine lintegral_mono fun w => ?_
        by_cases hw : ∀ u, w u ∈ B u
        · have hw' : w ∈ Set.pi univ B := fun u _ => hw u
          rw [indicator_of_mem hw']
          have hs : (fun z => (z, w)) ⁻¹' P = {z : Phase | gmTree n Fl parent (z, w) ∈ Hset} := by
            ext z
            simp only [hPdef, mem_preimage, mem_inter_iff, mem_setOf_eq, Set.mem_pi, mem_univ, true_implies]
            exact ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩
          rw [hs]
          exact hM w
        · have hw' : w ∉ Set.pi univ B := fun h => hw fun u => h u (mem_univ u)
          rw [indicator_of_notMem hw']
          have hs : (fun z => (z, w)) ⁻¹' P = ∅ := by
            ext z
            simp only [hPdef, mem_preimage, mem_inter_iff, Set.mem_pi, mem_univ, true_implies, mem_empty_iff_false,
              iff_false, not_and]
            exact fun _ h => hw h
          rw [hs, measure_empty]
    _ = M * volume (Set.pi univ B) := lintegral_indicator_const (MeasurableSet.univ_pi hB) M
    _ = M * ∏ u, volume (B u) := by rw [volume_pi_pi]

/-- **The measure bound for the tree set.** Let `ν = (markLaw f t₀)^{⊗(n+1)}` on the vertex configurations. Assume that
the linked pairs are covered by boxes `B k` with `∑ ρ₁³ρ₂³ ≤ σ`, that the edge flows `E k` realise the reference flow at
the times `s k`, and that every root section of the preimage of `Hset` has volume at most `M`. Then the linked tree
configurations inside `Hset` have `ν`-measure at most `(ofReal Cf)^(n+1) · (C₁ · ofReal σ)^n · M` with `C₁ = C₀²`. -/
theorem gm_tree_bound (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N n : ℕ) (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1)
    (ι : Type) [Fintype ι] (s ρ₁ ρ₂ : ι → ℝ)
    (hρ₁ : ∀ k, 0 ≤ ρ₁ k) (hρ₂ : ∀ k, 0 ≤ ρ₂ k)
    (hcov : ∀ z z' : Phase, Linked φ N t₀ z z' →
      ∃ k, ref φ t₀ (s k) z - ref φ t₀ (s k) z' ∈ gvBox (ρ₁ k) (ρ₂ k))
    (σ : ℝ) (hσ : ∑ k, ρ₁ k ^ 3 * ρ₂ k ^ 3 ≤ σ)
    (E : ι → (Phase ≃ᵐ Phase)) (hE : ∀ k, ⇑(E k) = ref φ t₀ (s k))
    (hEm : ∀ k, MeasurePreserving (E k) volume volume)
    (Hset : Set (Fin (n + 1) → Phase)) (hH : MeasurableSet Hset) (M : ℝ≥0∞)
    (hM : ∀ κ : Fin n → ι, ∀ w : Fin n → Phase,
      volume {z : Phase | gmTree n (fun u => E (κ u)) parent (z, w) ∈ Hset} ≤ M) :
    Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        {y | (∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)) ∧ y ∈ Hset}
      ≤ ENNReal.ofReal Cf ^ (n + 1) * (M * (ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ) ^ n) := by
  have hpadW : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1, hf.pad_pos], by linarith [ht₀.2, hf.pad_pos]⟩
  have hg : ∀ z, 0 < f t₀ z ∧ f t₀ z ≤ Cf := fun z => sp_density_le T pad Cf cf f hf t₀ hpadW z
  have hgm : Measurable (f t₀) := (gv_cont_slice T pad Cf cf f hf t₀ hpadW).measurable
  have hmk : RepulsiveChaos.markLaw f t₀ = CoulombCutoff.initialMeasure (f t₀) := rfl
  rw [hmk]
  let B : (Fin n → ι) → Fin n → Set Phase := fun κ u => gvBox (ρ₁ (κ u)) (ρ₂ (κ u))
  have hBm : ∀ κ u, MeasurableSet (B κ u) := fun κ u => gvBox_meas _ _
  let Tk : (Fin n → ι) → Set (Fin (n + 1) → Phase) := fun κ => gvT (fun u => E (κ u)) parent Hset (B κ)
  have hsub : {y | (∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)) ∧ y ∈ Hset} ⊆ ⋃ κ, Tk κ := by
    rintro y ⟨hy, hyH⟩
    have hex : ∀ u : Fin n, ∃ k, (E k) (y u.succ) - (E k) (y (parent u)) ∈ gvBox (ρ₁ k) (ρ₂ k) := by
      intro u
      obtain ⟨k, hk⟩ := hcov _ _ (hy u)
      refine ⟨k, ?_⟩
      have h1 : (E k) (y u.succ) - (E k) (y (parent u)) =
          -(ref φ t₀ (s k) (y (parent u)) - ref φ t₀ (s k) (y u.succ)) := by
        rw [← hE k, neg_sub]
      rw [h1]
      exact gvBox_neg _ _ _ hk
    choose κ hκ using hex
    exact Set.mem_iUnion.2 ⟨κ, hyH, fun u => hκ u⟩
  have hsumle : ∑ κ : Fin n → ι, ∏ u, volume (B κ u) ≤ (ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ) ^ n := by
    have key : ∑ κ : Fin n → ι, ∏ u, volume (B κ u) = ∏ _u : Fin n, ∑ k : ι, volume (gvBox (ρ₁ k) (ρ₂ k)) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    have hXc : ∑ k : ι, volume (gvBox (ρ₁ k) (ρ₂ k)) ≤ ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ := by
      rw [Finset.sum_congr rfl fun k _ => gv_box_vol (ρ₁ k) (ρ₂ k) (hρ₁ k) (hρ₂ k)]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun k _ => mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hρ₁ k) 3) (pow_nonneg (hρ₂ k) 3)))]
      rw [← Finset.mul_sum, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hσ (sq_nonneg _))
    rw [key]
    calc ∏ _u : Fin n, ∑ k : ι, volume (gvBox (ρ₁ k) (ρ₂ k))
        ≤ ∏ _u : Fin n, (ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ) :=
          Finset.prod_le_prod' fun u _ => hXc
      _ = (ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ) ^ n := by simp
  have hfub : ∀ κ, volume (Tk κ) ≤ M * ∏ u, volume (B κ u) := by
    intro κ
    have hpre := gm_preimage n (fun u => E (κ u)) (fun u => hEm (κ u)) parent hpar (Tk κ)
    rw [← hpre]
    exact gv_fubini n (fun u => E (κ u)) (fun u => hEm (κ u)) parent hpar Hset hH (B κ) (hBm κ) M (hM κ)
  calc Measure.pi (fun _ : Fin (n + 1) => CoulombCutoff.initialMeasure (f t₀))
        {y | (∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)) ∧ y ∈ Hset}
      ≤ Measure.pi (fun _ : Fin (n + 1) => CoulombCutoff.initialMeasure (f t₀)) (⋃ κ, Tk κ) :=
        measure_mono hsub
    _ ≤ ∑ κ, Measure.pi (fun _ : Fin (n + 1) => CoulombCutoff.initialMeasure (f t₀)) (Tk κ) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ κ, ENNReal.ofReal Cf ^ (n + 1) * (M * ∏ u, volume (B κ u)) := by
        refine Finset.sum_le_sum fun κ _ => ?_
        calc Measure.pi (fun _ : Fin (n + 1) => CoulombCutoff.initialMeasure (f t₀)) (Tk κ)
            ≤ ENNReal.ofReal Cf ^ (n + 1) * volume (Tk κ) :=
              gv_pi_density (n + 1) (f t₀) Cf hgm hg (Tk κ)
                (gvT_meas n (fun u => E (κ u)) parent Hset hH (B κ) (hBm κ))
          _ ≤ ENNReal.ofReal Cf ^ (n + 1) * (M * ∏ u, volume (B κ u)) :=
              mul_le_mul' le_rfl (hfub κ)
    _ = ENNReal.ofReal Cf ^ (n + 1) * (M * ∑ κ, ∏ u, volume (B κ u)) := by
        simp only [Finset.mul_sum]
    _ ≤ ENNReal.ofReal Cf ^ (n + 1) * (M * (ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ) ^ n) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hsumle)

end ChaosF.Proofs
