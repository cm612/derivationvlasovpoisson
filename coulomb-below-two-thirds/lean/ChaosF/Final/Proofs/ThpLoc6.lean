module

public import ChaosF.Final.Proofs.ThpLoc5

/-! # Job T2d, part 3: uniform limits of the class (Part A `IsLEClass.of_tendstoUniformly`)

The limit of maps `ψₙ τ` (with inverses `χₙ τ`, both uniformly convergent) is a class member
`fin ∘ Ψ`, and `Ψ τ`, `X τ` are measure preserving, mutually inverse (`measurePreserving_of_tendsto`).
This replaces the log-Hölder/mass comparison of Part A by the change of variables: the mass is
`∫ fin ∘ Ψ = ∫ fin = 1`. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- Composition of a uniformly convergent sequence with a convergent sequence of points. -/
theorem thpT_tendsto_comp {F : ℕ → Phase → Phase} {f : Phase → Phase} {g : ℕ → Phase}
    {x : Phase} (hF : TendstoUniformly F f atTop) (hf : Continuous f)
    (hg : Tendsto g atTop (𝓝 x)) : Tendsto (fun n => F n (g n)) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ', hδ', hfc⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformly_iff.1 hF (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hg δ' hδ'] with n h1 h2
  calc dist (F n (g n)) (f x) ≤ dist (F n (g n)) (f (g n)) + dist (f (g n)) (f x) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ (hfc h2)
        rw [dist_comm]; exact h1 (g n)
    _ = ε := add_halves ε

/-- Uniform limit of the partial sums of a telescoping series with summable bounds (Part A). -/
theorem thpT_unif_limit {ψ : ℕ → ℝ → Phase → Phase} {u : ℕ → ℝ} (hsum : Summable u)
    (hdu : ∀ n (p : ℝ × Phase), ‖ψ (n + 1) p.1 p.2 - ψ n p.1 p.2‖ ≤ u n) :
    TendstoUniformly (fun n (p : ℝ × Phase) => ψ n p.1 p.2)
      (fun p => ψ 0 p.1 p.2 + ∑' n, (ψ (n + 1) p.1 p.2 - ψ n p.1 p.2)) atTop := by
  have h := tendstoUniformly_tsum_nat hsum hdu
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with N hN p
  have e : ψ N p.1 p.2 = ψ 0 p.1 p.2 +
      ∑ n ∈ Finset.range N, (ψ (n + 1) p.1 p.2 - ψ n p.1 p.2) := by
    rw [Finset.sum_range_sub (fun n => ψ n p.1 p.2) N]; abel
  rw [e]
  rw [dist_add_left]
  exact hN p

/-- Uniform limit of a class sequence with mutually inverse maps (Part A `IsLEClass.of_tendstoUniformly`
with `MeasurePreserving` in place of the log comparison). -/
theorem IsLEClass'.of_tendstoUniformly' {A c δ H₀ α : ℝ} {fin : Phase → ℝ}
    (hfin : IsLocalDatum' A c fin) {ψ χ : ℕ → ℝ → Phase → Phase} {Ψ X : ℝ → Phase → Phase}
    (hcl : ∀ n, IsLEClass' δ A c H₀ α (fun t z => fin (ψ n (clampLE δ t) z)))
    (hψc : ∀ n, Continuous (fun p : ℝ × Phase => ψ n p.1 p.2))
    (hχc : ∀ n, Continuous (fun p : ℝ × Phase => χ n p.1 p.2))
    (hinv : ∀ n τ z, χ n τ (ψ n τ z) = z ∧ ψ n τ (χ n τ z) = z)
    (hmp : ∀ n τ, MeasurePreserving (ψ n τ) volume volume ∧
      MeasurePreserving (χ n τ) volume volume)
    (hdisp : ∀ n τ z, ‖(ψ n τ z).2 - z.2‖ ≤ 1)
    (hlim : TendstoUniformly (fun n (p : ℝ × Phase) => ψ n p.1 p.2) (fun p => Ψ p.1 p.2) atTop)
    (hlim' : TendstoUniformly (fun n (p : ℝ × Phase) => χ n p.1 p.2) (fun p => X p.1 p.2) atTop) :
    IsLEClass' δ A c H₀ α (fun t z => fin (Ψ (clampLE δ t) z)) ∧
      ∀ τ, MeasurePreserving (Ψ τ) volume volume ∧ MeasurePreserving (X τ) volume volume ∧
        (∀ z, X τ (Ψ τ z) = z) ∧ (∀ y, Ψ τ (X τ y) = y) ∧ (∀ z, ‖(Ψ τ z).2 - z.2‖ ≤ 1) := by
  have hfc : Continuous fin := hfin.contDiff.continuous
  have hΨc : Continuous fun p : ℝ × Phase => Ψ p.1 p.2 :=
    hlim.continuous (Frequently.of_forall hψc)
  have hXc : Continuous fun p : ℝ × Phase => X p.1 p.2 :=
    hlim'.continuous (Frequently.of_forall hχc)
  have hpt : ∀ τ z, Tendsto (fun n => ψ n τ z) atTop (𝓝 (Ψ τ z)) :=
    fun τ z => hlim.tendsto_at (τ, z)
  have hptχ : ∀ τ z, Tendsto (fun n => χ n τ z) atTop (𝓝 (X τ z)) :=
    fun τ z => hlim'.tendsto_at (τ, z)
  have hΨτ : ∀ τ, Continuous (Ψ τ) := fun τ => hΨc.comp (continuous_const.prodMk continuous_id)
  have hXτ : ∀ τ, Continuous (X τ) := fun τ => hXc.comp (continuous_const.prodMk continuous_id)
  have hlimψ : ∀ τ, TendstoUniformly (fun n z => ψ n τ z) (fun z => Ψ τ z) atTop :=
    fun τ => hlim.comp (fun z => (τ, z))
  have hlimχ : ∀ τ, TendstoUniformly (fun n z => χ n τ z) (fun z => X τ z) atTop :=
    fun τ => hlim'.comp (fun z => (τ, z))
  -- the limits are mutually inverse (limits of the identities `χₙ ∘ ψₙ = id`)
  have hXΨ : ∀ τ z, X τ (Ψ τ z) = z := by
    intro τ z
    have h1 := thpT_tendsto_comp (hlimχ τ) (hXτ τ) (hpt τ z)
    have h2 : Tendsto (fun n => χ n τ (ψ n τ z)) atTop (𝓝 z) := by
      have e : (fun n => χ n τ (ψ n τ z)) = fun _ => z := funext fun n => (hinv n τ z).1
      rw [e]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hΨX : ∀ τ y, Ψ τ (X τ y) = y := by
    intro τ y
    have h1 := thpT_tendsto_comp (hlimψ τ) (hΨτ τ) (hptχ τ y)
    have h2 : Tendsto (fun n => ψ n τ (χ n τ y)) atTop (𝓝 y) := by
      have e : (fun n => ψ n τ (χ n τ y)) = fun _ => y := funext fun n => (hinv n τ y).2
      rw [e]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  -- measure preservation of the limits (Liouville, `measurePreserving_of_tendsto`)
  have hH : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure Pos).prod (volume : Measure Pos)).IsAddHaarMeasure)
  have hMP : ∀ τ, MeasurePreserving (Ψ τ) volume volume ∧
      MeasurePreserving (X τ) volume volume := fun τ =>
    ⟨measurePreserving_of_tendsto volume (fun n => ψ n τ) (fun n => χ n τ) (Ψ τ) (X τ)
      (fun n => (hmp n τ).1) (fun n z => hinv n τ z) (hΨτ τ) (hXτ τ)
      (fun z => ⟨hXΨ τ z, hΨX τ z⟩) (fun z => hpt τ z) (fun z => hptχ τ z),
     measurePreserving_of_tendsto volume (fun n => χ n τ) (fun n => ψ n τ) (X τ) (Ψ τ)
      (fun n => (hmp n τ).2) (fun n z => ⟨(hinv n τ z).2, (hinv n τ z).1⟩) (hXτ τ) (hΨτ τ)
      (fun z => ⟨hΨX τ z, hXΨ τ z⟩) (fun z => hptχ τ z) (fun z => hpt τ z)⟩
  have hdispΨ : ∀ τ z, ‖(Ψ τ z).2 - z.2‖ ≤ 1 := fun τ z => by
    have hc1 : Continuous fun w : Phase => ‖w.2 - z.2‖ := by fun_prop
    exact le_of_tendsto' ((hc1.tendsto _).comp (hpt τ z)) fun n => hdisp n τ z
  have hmass : ∀ τ, ∫ z, fin (Ψ τ z) = 1 := fun τ => by
    have hm := (hMP τ).1.map_eq
    have := integral_map (μ := volume) (hMP τ).1.measurable.aemeasurable (f := fin)
      (by rw [hm]; exact hfc.aestronglyMeasurable)
    rw [hm] at this
    rw [← this]; exact hfin.integral_eq_one
  refine ⟨⟨fun t => ?_, ?_, fun t z => hfin.pos _, fun t z => ?_, fun t => ?_,
    fun t => hmass (clampLE δ t), (hcl 0).H₀_nonneg, fun t z z' hzz => ?_⟩, fun τ =>
    ⟨(hMP τ).1, (hMP τ).2, hXΨ τ, hΨX τ, hdispΨ τ⟩⟩
  · funext z; simp only [clampLE_clampLE]
  · exact hfc.comp (hΨc.comp (((continuous_clampLE δ).comp continuous_fst).prodMk continuous_snd))
  · exact le_of_tendsto' ((hfc.tendsto _).comp (hpt (clampLE δ t) z)) fun n => (hcl n).le_exp t z
  · exact (hMP (clampLE δ t)).1.integrable_comp_of_integrable hfin.integrable
  · have h1 := ((hfc.tendsto _).comp (hpt (clampLE δ t) z)).sub
      ((hfc.tendsto _).comp (hpt (clampLE δ t) z'))
    exact le_of_tendsto' h1.abs fun n => (hcl n).holder t z z' hzz

end CoulombCutoff.Thp
