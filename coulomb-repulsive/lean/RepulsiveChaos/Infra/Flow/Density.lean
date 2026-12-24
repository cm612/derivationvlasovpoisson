module

public import RepulsiveChaos.Infra.Flow.Good
public import CoulombCutoff.Infra.Flow.Density

/-! F3: joint measurability and volume preservation of the entire flow, and its exact
transported density. -/

@[expose] public section
namespace RepulsiveChaos

open CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

theorem chosen_entire {N : ℕ} {δ σ : ℝ} {Z : Config N} (hZ : Z ∈ goodInitial δ σ) :
    IsEntireTrajectory δ σ Z (fun t => particleFlow δ σ t Z) := by
  classical
  simp only [particleFlow,dif_pos hZ]
  exact Classical.choose_spec hZ

theorem entire_flow_eq {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {Z : Config N} {γ : ℝ → Config N} (hγ : IsEntireTrajectory δ σ Z γ) :
    (fun t => particleFlow δ σ t Z) = γ := by
  have hz : Z ∈ goodInitial δ σ := ⟨γ,hγ⟩
  exact (goodInitial_characterize_proof hN hσ hσ').2.2.2 Z hz |>.unique (chosen_entire hz) hγ

theorem shifted_entire {N : ℕ} {δ σ : ℝ} {Z : Config N} {γ : ℝ → Config N}
    (hγ : IsEntireTrajectory δ σ Z γ) (s : ℝ) :
    IsEntireTrajectory δ σ (γ s) (fun t => γ (t+s)) := by
  refine ⟨by simp,fun t => hγ.2.1 _,fun t => ?_⟩
  have h := (hγ.2.2 (t+s)).scomp t ((hasDerivAt_id t).add_const s)
  simpa [Function.comp_def] using h

theorem particleFlow_grp {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    (∀ Z : Config N, particleFlow δ σ 0 Z = Z) ∧
    (∀ s t (Z : Config N), particleFlow δ σ s (particleFlow δ σ t Z) = particleFlow δ σ (s+t) Z) ∧
    (∀ t (Z : Config N), particleFlow δ σ t Z ∈ goodInitial δ σ ↔ Z ∈ goodInitial δ σ) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro Z
    by_cases hz : Z ∈ goodInitial δ σ
    · exact (chosen_entire hz).1
    · simp [particleFlow,hz]
  · intro s t Z
    by_cases hz : Z ∈ goodInitial δ σ
    · exact congrFun (entire_flow_eq hN hσ hσ' (shifted_entire (chosen_entire hz) t)) s
    · simp [particleFlow,hz]
  · intro t Z
    by_cases hz : Z ∈ goodInitial δ σ
    · exact iff_of_true ⟨_,shifted_entire (chosen_entire hz) t⟩ hz
    · simp [particleFlow,hz]

theorem particleFlow_joint_measurable {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    Measurable (fun p : ℝ × Config N => particleFlow δ σ p.1 p.2) := by
  classical
  let F := fun n (p : ℝ × Config N) => if p.2 ∈ goodInitial δ σ then
      regularFlow (coreRadius δ N) σ (etaSequence δ N n) p.1 p.2 else p.2
  have hF : ∀ n, Measurable (F n) := fun n =>
    Measurable.ite (measurable_snd ((goodInitial_characterize_proof hN hσ hσ').2.1))
      (regularFlow_facts_proof (N:=N) (coreRadius_pos hN δ) hσ hσ' (etaSequence_pos hN δ n)
        ((etaSequence_le hN δ n).trans (min_le_left _ _))).1.measurable measurable_snd
  apply measurable_of_tendsto_metrizable hF
  apply tendsto_pi_nhds.mpr
  intro p
  apply Tendsto.congr' _ tendsto_const_nhds
  by_cases hz : p.2 ∈ goodInitial δ σ
  · obtain ⟨m,hm⟩ := exists_nat_ge |p.1|
    obtain ⟨n,hn⟩ := entire_regular_eventually hN hσ hσ' (chosen_entire hz) m
    filter_upwards [eventually_ge_atTop n] with k hk
    simp only [F,if_pos hz]
    exact ((hn k hk).2 p.1 (abs_le.mp hm)).symm
  · exact Eventually.of_forall fun n => by simp [F,particleFlow,hz]

theorem particleFlow_volume_le {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (t : ℝ) (U : Set (Config N)) (hU : MeasurableSet U) :
    volume ((particleFlow δ σ t) ⁻¹' U) ≤ volume U := by
  let G := fun n => regularFlow (N:=N) (coreRadius δ N) σ (etaSequence δ N n) t
  let E := fun k : ℕ => {Z : Config N | ∀ n ≥ k, G n Z = particleFlow δ σ t Z}
  have hm : Monotone E := fun a b hab z hz n hn => hz n (hab.trans hn)
  obtain ⟨m,hm'⟩ := exists_nat_ge |t|
  have hae : ∀ᵐ z ∂(volume : Measure (Config N)), z ∈ ⋃ k, E k := by
    filter_upwards [particleFlow_eventually_proof hN hσ hσ' m] with z hz
    obtain ⟨k,hk⟩ := hz
    exact mem_iUnion.mpr ⟨k,fun n hn => hk n hn t (abs_le.mp hm')⟩
  have he : (⋃ k, ((particleFlow δ σ t) ⁻¹' U) ∩ E k) = ((particleFlow δ σ t) ⁻¹' U) ∩ ⋃ k, E k :=
    (inter_iUnion _ _).symm
  rw [← Measure.measure_inter_eq_of_ae hae,inter_comm,← he]
  rw [(show Monotone (fun k => (particleFlow δ σ t ⁻¹' U) ∩ E k) from fun a b hab z hz => ⟨hz.1,hm hab hz.2⟩).measure_iUnion]
  refine iSup_le fun k => ?_
  have hsub : ((particleFlow δ σ t) ⁻¹' U) ∩ E k ⊆ (G k) ⁻¹' U := by
    intro z hz
    have h := hz.2 k le_rfl
    change G k z ∈ U
    rw [h]
    exact hz.1
  have hMP := (regularFlow_facts_proof (N:=N) (coreRadius_pos hN δ) hσ hσ' (etaSequence_pos hN δ k)
    ((etaSequence_le hN δ k).trans (min_le_left _ _))).2.2.2.1 t
  exact (measure_mono hsub).trans_eq (hMP.measure_preimage hU.nullMeasurableSet)

theorem particleFlow_volume {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (t : ℝ) : MeasurePreserving (particleFlow (N:=N) δ σ t) volume volume := by
  have hm : Measurable (particleFlow (N:=N) δ σ t) := (particleFlow_joint_measurable (N:=N) (δ:=δ) hN hσ hσ').comp (measurable_const.prodMk measurable_id)
  have hg := particleFlow_grp (N:=N) (δ:=δ) hN hσ hσ'
  refine ⟨hm,?_⟩
  ext U hU
  rw [Measure.map_apply hm hU]
  refine le_antisymm (particleFlow_volume_le hN hσ hσ' t U hU) ?_
  have h := particleFlow_volume_le (δ:=δ) hN hσ hσ' (-t) ((particleFlow δ σ t) ⁻¹' U) (hm hU)
  have he : (particleFlow δ σ (-t)) ⁻¹' (particleFlow δ σ t ⁻¹' U) = U := by
    ext z
    change particleFlow δ σ t (particleFlow δ σ (-t) z) ∈ U ↔ z ∈ U
    rw [hg.2.1,add_neg_cancel,hg.1]
  rwa [he] at h

private theorem flow_field_comp_perm {N : ℕ} (K : Pos → Pos) (π : Equiv.Perm (Fin N)) (Z : Config N) :
    CoulombCutoff.particleField K (fun i => Z (π i)) = fun i => CoulombCutoff.particleField K Z (π i) := by
  funext i
  simp only [CoulombCutoff.particleField,CoulombCutoff.particleForce]
  congr 2
  refine Finset.sum_equiv π (fun j => ?_) (fun j _ => rfl)
  simp

theorem perm_entire {N : ℕ} {δ σ : ℝ} {Z : Config N} {γ : ℝ → Config N}
    (hγ : IsEntireTrajectory δ σ Z γ) (π : Equiv.Perm (Fin N)) :
    IsEntireTrajectory δ σ (fun i => Z (π i)) (fun t i => γ t (π i)) := by
  refine ⟨by funext i; exact congrFun hγ.1 (π i),?_,?_⟩
  · intro t i j hij
    exact hγ.2.1 t (π i) (π j) (π.injective.ne hij)
  · intro t
    unfold field
    rw [flow_field_comp_perm,hasDerivAt_pi]
    intro i
    exact hasDerivAt_pi.mp (hγ.2.2 t) (π i)

theorem particleFlow_perm {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (t : ℝ) (π : Equiv.Perm (Fin N)) (Z : Config N) :
    particleFlow δ σ t (fun i => Z (π i)) = fun i => particleFlow δ σ t Z (π i) := by
  classical
  by_cases hz : Z ∈ goodInitial δ σ
  · exact congrFun (entire_flow_eq hN hσ hσ' (perm_entire (chosen_entire hz) π)) t
  · have hz' : (fun i => Z (π i)) ∉ goodInitial δ σ := by
      rintro ⟨γ,hγ⟩
      have h := perm_entire hγ π.symm
      have hinit : (fun i => Z (π (π.symm i))) = Z := by funext i; simp
      rw [hinit] at h
      exact hz ⟨_,h⟩
    simp [particleFlow,hz,hz']

/-- F3, exact measurable group of measure-preserving maps, invariant on the common good set. -/
theorem particleFlow_facts_proof {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    Measurable (fun p : ℝ × Config N => particleFlow δ σ p.1 p.2) ∧
    (∀ Z : Config N, Z ∈ goodInitial δ σ → IsEntireTrajectory δ σ Z (fun t => particleFlow δ σ t Z)) ∧
    (∀ Z : Config N, particleFlow δ σ 0 Z = Z) ∧
    (∀ s t (Z : Config N), particleFlow δ σ s (particleFlow δ σ t Z) =
      particleFlow δ σ (s+t) Z) ∧
    (∀ t (Z : Config N), particleFlow δ σ t Z ∈ goodInitial δ σ ↔ Z ∈ goodInitial δ σ) ∧
    (∀ t, MeasurePreserving (particleFlow (N := N) δ σ t) volume volume) ∧
    (∀ t (π : Equiv.Perm (Fin N)) (Z : Config N),
      particleFlow δ σ t (fun i => Z (π i)) = fun i => particleFlow δ σ t Z (π i)) :=
  ⟨particleFlow_joint_measurable hN hσ hσ',fun _ => chosen_entire,
    (particleFlow_grp hN hσ hσ').1,(particleFlow_grp hN hσ hσ').2.1,
    (particleFlow_grp hN hσ hσ').2.2,particleFlow_volume hN hσ hσ',
    particleFlow_perm hN hσ hσ'⟩

/-- F3: push the product initial law forward by the measurable, volume-preserving group. -/
theorem particleLaw_density_proof {N : ℕ} (hN : 1 ≤ N) {δ σ T pad C c : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) :
    DensityVersion δ σ f N := by
  classical
  have h0 : (0:ℝ) ∈ paddedWindow T pad := by
    unfold paddedWindow
    exact ⟨neg_lt_zero.mpr hf.pad_pos,add_pos hf.T_pos hf.pad_pos⟩
  have hf0 : Continuous (f 0) := by
    have hh := hf.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun z : Phase => ((0:ℝ),z)) (univ : Set Phase) (paddedWindow T pad ×ˢ univ) from
        fun z _ => ⟨h0,mem_univ _⟩)
    exact continuousOn_univ.mp hh
  have hfpos : ∀ z, 0 ≤ f 0 z := fun z => (hf.positive 0 h0 z).le
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f 0)) := by
    refine ⟨?_⟩
    unfold CoulombCutoff.initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf.probability 0 h0).1 (ae_of_all _ hfpos),
      (hf.probability 0 h0).2,ENNReal.ofReal_one]
  have hF := particleFlow_facts_proof (N:=N) (δ:=δ) hN hσ hσ'
  have hm : MeasurableSet (goodInitial (N:=N) δ σ) := (goodInitial_characterize_proof hN hσ hσ').2.1
  refine ⟨?_,?_,?_,?_⟩
  · unfold particleDensity
    refine Measurable.ite (measurable_snd hm) (Finset.measurable_prod _ fun i _ =>
      hf0.measurable.comp ((measurable_pi_apply i).comp (hF.1.comp
        ((measurable_fst.neg).prodMk measurable_snd)))) measurable_const
  · intro t
    haveI : IsProbabilityMeasure (productLaw f 0 N) := by
      change IsProbabilityMeasure (CoulombCutoff.initialLaw (f 0) N)
      unfold CoulombCutoff.initialLaw; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (hF.2.2.2.2.2.1 t).measurable.aemeasurable).mpr inferInstance
  · intro t
    let Φ := particleFlow (N:=N) δ σ
    have hMP := hF.2.2.2.2.2.1 t
    let e : Config N ≃ᵐ Config N := {
      toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun z => by dsimp [Φ]; rw [hF.2.2.2.1,neg_add_cancel,hF.2.2.1]
      right_inv := fun z => by dsimp [Φ]; rw [hF.2.2.2.1,add_neg_cancel,hF.2.2.1]
      measurable_toFun := hMP.measurable
      measurable_invFun := (hF.2.2.2.2.2.1 (-t)).measurable }
    change (CoulombCutoff.initialLaw (f 0) N).map (Φ t) = _
    rw [initialLaw_eq_withDensity hf0.measurable,
      map_withDensity_of_measurePreserving hMP e.measurableEmbedding e.left_inv]
    apply withDensity_congr_ae
    have hae : ∀ᵐ z ∂(volume : Measure (Config N)), z ∈ goodInitial δ σ :=
      ae_iff.mpr (goodInitial_characterize_proof hN hσ hσ').2.2.1
    filter_upwards [hae] with z hz
    simp only [Function.comp_apply,particleDensity,if_pos hz]
    change (∏ i, ENNReal.ofReal (f 0 (Φ (-t) z i))) = ENNReal.ofReal (∏ i, f 0 (Φ (-t) z i))
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hfpos _)).symm
  · intro t Z hZ
    have hz := (hF.2.2.2.2.1 t Z).mpr hZ
    simp only [particleDensity,if_pos hz]
    rw [hF.2.2.2.1,neg_add_cancel,hF.2.2.1]


end RepulsiveChaos
