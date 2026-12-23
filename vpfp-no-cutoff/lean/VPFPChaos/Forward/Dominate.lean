module

public import VPFPChaos.Forward.PkWeak
public import VPFPChaos.Forward.SurvDefs
public import VPFPChaos.Forward.WeakTime
public import VPFPChaos.Setting.Sanity
public import VPFPChaos.Hierarchy.Mollify
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Final assembly of the forward domination theorem. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

variable {N : ℕ}

theorem wrapConfig_measurable (G : Geometry) :
    Measurable (@wrapConfig G N) := by
  have hW : Measurable G.wrap := by
    cases G with
    | whole => exact measurable_id
    | torus =>
        unfold Geometry.wrap
        exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
          (measurable_pi_lambda fun i => measurable_fract.comp
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable)
  exact measurable_pi_lambda fun i => (hW.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
    (measurable_snd.comp (measurable_pi_apply i))

theorem wrapConfig_mem_domain (G : Geometry) (z : Config N) :
    wrapConfig G z ∈ domainConfig G N := by
  intro i _
  cases G with
  | whole => exact ⟨mem_univ _,mem_univ _⟩
  | torus => exact ⟨wrap_mem_cell_torus _,mem_univ _⟩

theorem wrapConfig_sub_period (G : Geometry) (z : Config N) (i : Fin N) :
    (wrapConfig G z i).1-(z i).1 ∈ G.periods := by
  cases G with
  | whole => simp [wrapConfig,Geometry.wrap,Geometry.periods]
  | torus => exact wrap_sub_mem_lattice_torus _

theorem wrapConfig_collisionFree (G : Geometry) {z : Config N}
    (hz : z ∈ collisionFree G N) : wrapConfig G z ∈ collisionFree G N := by
  intro i j hij hc
  apply hz i j hij
  have h := G.sub_mem_periods (wrapConfig_sub_period G z i) (wrapConfig_sub_period G z j)
  have he := G.sub_mem_periods hc h
  convert he using 1
  abel

/-- Invariance under changes of all the position representatives at once. -/
theorem periodic_congr_positions {G : Geometry} {f : Config N → ℝ}
    (hf : IsPeriodicConfig G N f) {z y : Config N}
    (hp : ∀ i, (y i).1-(z i).1 ∈ G.periods) (hv : ∀ i, (y i).2 = (z i).2) :
    f y = f z := by
  classical
  let Y (s : Finset (Fin N)) : Config N := fun i => if i ∈ s then y i else z i
  have hY (s : Finset (Fin N)) : f (Y s) = f z := by
    induction s using Finset.induction_on with
    | empty => simp [Y]
    | insert i s hi ih =>
      let p := (y i).1-(z i).1
      have heq : Y (insert i s) = Function.update (Y s) i (((Y s) i).1+p,((Y s) i).2) := by
        funext j
        by_cases hj : j=i
        · subst j
          simp only [Y,Finset.mem_insert, true_or,ite_true,Function.update_self,hi,ite_false,p]
          apply Prod.ext
          · abel
          · exact hv i
        · simp [Y,hj]
      rw [heq,hf _ _ _ (hp i),ih]
  simpa [Y] using hY Finset.univ

theorem periodic_wrapConfig {G : Geometry} {f : Config N → ℝ}
    (hf : IsPeriodicConfig G N f) (z : Config N) : f (wrapConfig G z) = f z :=
  periodic_congr_positions hf (wrapConfig_sub_period G z) (fun _ => rfl)

theorem domainConfig_measurableSet (G : Geometry) : MeasurableSet (domainConfig G N) := by
  cases G with
  | whole => simp [domainConfig,Geometry.domain,Geometry.cell]
  | torus =>
      have he : domainConfig .torus N =
          ⋂ i : Fin N, ⋂ a : Fin 3, {z : Config N | (z i).1 a ∈ Ico (0:ℝ) 1} := by
        ext z
        simp [domainConfig,Geometry.domain,Geometry.cell]
      rw [he]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
        (by fun_prop : Measurable (fun z : Config N => (z i).1 a)) measurableSet_Ico

theorem Kcl_isClosed (I : Interaction) (d R : ℝ) : IsClosed (Kcl I N d R) := by
  have he : Kcl I N d R =
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i ≠ j, ⋂ p : I.geom.periods,
        {z : Config N | d ≤ ‖(z i).1-(z j).1-p.1‖}) ∩
      (⋂ i : Fin N, {z : Config N | ‖(z i).2‖ ≤ R}) ∩
      (⋂ _ : I.geom = .whole, ⋂ i : Fin N, {z : Config N | ‖(z i).1‖ ≤ R}) := by
    ext z; simp [Kcl]; aesop
  rw [he]
  exact (IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun p => isClosed_le continuous_const (by fun_prop))
    (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)

theorem Kcl_mono (I : Interaction) {d d' R R' : ℝ} (hd : d' ≤ d) (hR : R ≤ R') :
    Kcl I N d R ⊆ Kcl I N d' R' :=
  fun _ hz => ⟨fun i j hij p hp => hd.trans (hz.1 i j hij p hp),
    fun i => (hz.2.1 i).trans hR, fun h i => (hz.2.2 h i).trans hR⟩

/-- A smooth forward test has its nonzero set in some separated stage of the exhaustion. -/
theorem forwardTest_Kcl (I : Interaction) {ψ : Config N → ℝ}
    (hψ : IsForwardTest I.geom N ψ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ z, ψ z ≠ 0 → z ∈ Kcl I N (1/(n:ℝ)) n := by
  obtain ⟨d,hd,hsep⟩ := hψ.2.1
  obtain ⟨R,hR⟩ := hψ.2.2.2.1
  have hpos : ∃ R', I.geom = .whole → ∀ z, (∃ i, R' < ‖(z i).1‖) → ψ z = 0 := by
    by_cases h : I.geom = .whole
    · obtain ⟨R',hR'⟩ := hψ.2.2.2.2 h
      exact ⟨R',fun _ => hR'⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  obtain ⟨R',hR'⟩ := hpos
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max R R') (max 1 (1/d)))
  have hn1 : (1:ℝ) < n := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  refine ⟨n,by exact_mod_cast hn1.le,fun z hz => ?_⟩
  have hnd : 1/d < (n:ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hd' : 1/(n:ℝ) ≤ d := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)<n)).2
    linarith [(div_lt_iff₀ hd).mp hnd]
  refine ⟨fun i j hij p hp => hd'.trans (hsep z hz i j hij p hp),?_,?_⟩
  · intro i
    by_contra! h
    exact hz (hR z ⟨i,((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hn.trans h)⟩)
  · intro h i
    by_contra! hh
    exact hz (hR' h z ⟨i,((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hn.trans hh)⟩)

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

variable {N : ℕ}

abbrev FullPaths (N : ℕ) := Config N × ForwardPaths N

/-- Closed regularised safe-path event for an exhaustion index. -/
def safeEvent (I : Interaction) (n : ℕ) (t : ℝ≥0) :
    Set (FullPaths N) :=
  {p | ∀ s : ℝ≥0, s ≤ t →
    Phi I N (1/(8*(n:ℝ))) p.2 s p.1 ∈ Kcl I N (1/(n:ℝ)) n}

theorem safeEvent_measurable (I : Interaction) (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0) :
    MeasurableSet (safeEvent I (N := N) n t) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hρ : 0 < 1/(8*(n:ℝ)) := by positivity
  have he : safeEvent I (N := N) n t =
      ⋂ s : Icc (0:ℝ≥0) t, (fun p : FullPaths N => Phi I N (1/(8*(n:ℝ))) p.2 s.1 p.1)
        ⁻¹' Kcl I N (1/(n:ℝ)) n := by
    ext p
    simp [safeEvent]
  rw [he]
  apply IsClosed.measurableSet
  refine isClosed_iInter fun s => ?_
  have hc : Continuous (fun p : FullPaths N => Phi I N (1/(8*(n:ℝ))) p.2 s.1 p.1) :=
    (Phi_continuous_initial_noise I (N := N) hρ s.1).comp continuous_swap
  exact (Kcl_isClosed (N := N) I (1/(n:ℝ)) n).preimage hc

/-- For paths starting with zero Wiener noise, safe regularised trajectories and
surviving true trajectories in the same closed set are equivalent. -/
theorem safeEvent_iff (I : Interaction) (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0)
    (p : FullPaths N) (h0 : ∀ i, p.2 i 0 = 0) :
    p ∈ safeEvent I n t ↔ (t : ℝ≥0∞) < lifetime I p.2 p.1 ∧
      ∀ s : ℝ≥0, s ≤ t → solAt I p.2 p.1 s ∈ Kcl I N (1/(n:ℝ)) n := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hρ : 0 < 1/(8*(n:ℝ)) := by positivity
  have hρn : 1/(8*(n:ℝ)) < 1/(n:ℝ) :=
    one_div_lt_one_div_of_lt hn0 (by linarith)
  have h := Phi_eq_solAt I _ hρ n hn hρn p.2 h0 p.1 t
  constructor
  · intro hp
    obtain ⟨ht,hsol⟩ := h.1 hp
    exact ⟨ht,fun s hs => by rw [hsol s hs]; exact hp s hs⟩
  · intro hp s hs
    rw [h.2 hp s hs]
    exact hp.2 s hs

theorem safeEvent_solAt (I : Interaction) (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0)
    (p : FullPaths N) (h0 : ∀ i, p.2 i 0 = 0) (hp : p ∈ safeEvent I n t) :
    Phi I N (1/(8*(n:ℝ))) p.2 t p.1 = solAt I p.2 p.1 t := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hρ : 0 < 1/(8*(n:ℝ)) := by positivity
  have hρn : 1/(8*(n:ℝ)) < 1/(n:ℝ) := one_div_lt_one_div_of_lt hn0 (by linarith)
  exact ((Phi_eq_solAt I _ hρ n hn hρn p.2 h0 p.1 t).1 hp).2 t le_rfl |>.symm

theorem eventually_safeEvent (I : Interaction) (t : ℝ≥0) (p : FullPaths N)
    (h0 : ∀ i, p.2 i 0 = 0) (ht : (t : ℝ≥0∞) < lifetime I p.2 p.1) :
    ∀ᶠ n : ℕ in atTop, p ∈ safeEvent I n t := by
  have hsol := solOf_spec I ht
  have hcol : ∀ s ∈ Icc (0:ℝ) t, ∀ i j, i ≠ j →
      0 < perDist I ((solOf I ht s i).1-(solOf I ht s j).1) :=
    fun s hs i j hij => perDist_pos_of_not_mem I (hsol.mem_collisionFree s hs i j hij)
  obtain ⟨k,hk⟩ := exists_margin I t.2 hsol.continuousOn hcol
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (t:ℝ))).bddAbove_image hsol.continuousOn.norm
  obtain ⟨m,hm⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop (max (k+1) (max 1 m))] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hk1 : k+1 ≤ n := (le_max_left _ _).trans hn
  have hm1 : m ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  apply (safeEvent_iff I n hn1 t p h0).2
  refine ⟨ht,fun s hs => ?_⟩
  rw [solAt_eq_solOf I ht hs]
  have hst : (s:ℝ) ∈ Icc (0:ℝ) t := ⟨s.2,NNReal.coe_le_coe.mpr hs⟩
  have hnorm : ‖solOf I ht (s:ℝ)‖ ≤ n :=
    (hB (mem_image_of_mem _ hst)).trans (hm.le.trans (by exact_mod_cast hm1))
  have hs' : 1/(n:ℝ) ≤ 1/((k:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk1)
  refine ⟨fun i j hij => le_perDist_iff.mp (hs'.trans (by simpa only [zero_add] using hk _ hst i j hij)),?_,?_⟩
  · intro i
    exact ((norm_snd_le _).trans (norm_le_pi_norm _ i)).trans hnorm
  · intro _ i
    exact ((norm_fst_le _).trans (norm_le_pi_norm _ i)).trans hnorm

theorem noise_zero_ae (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    ∀ᵐ p : FullPaths N ∂(μ.prod (Measure.pi fun _ : Fin N => W)), ∀ i, p.2 i 0 = 0 := by
  haveI := hW.isProbabilityMeasure
  have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), ∀ i, w i 0 = 0 :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => W) i).ae (wiener_ae_zero hW)
  exact (Measure.quasiMeasurePreserving_snd).ae h1

/-- Measurable representative of the surviving event, obtained by the safe exhaustion. -/
theorem survival_nullMeasurable (I : Interaction) (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) :
    NullMeasurableSet {p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}
      (μ.prod (Measure.pi fun _ : Fin N => W)) := by
  let E : Set (FullPaths N) := ⋃ n : ℕ, safeEvent I (n+1) t
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun n =>
    safeEvent_measurable I (n+1) (Nat.succ_le_succ (Nat.zero_le _)) t
  apply hEm.nullMeasurableSet.congr
  filter_upwards [noise_zero_ae μ W hW] with p h0
  change p ∈ E ↔ (t : ℝ≥0∞) < lifetime I p.2 p.1
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    exact ((safeEvent_iff I (n+1) (Nat.succ_le_succ (Nat.zero_le _)) t p h0).mp hn).1
  · intro hp
    obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_safeEvent I t p h0 hp)
    exact mem_iUnion.mpr ⟨n,hn (n+1) (Nat.le_succ n)⟩

theorem solAt_aemeasurable_surviving (I : Interaction) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) :
    AEMeasurable (fun p : FullPaths N => solAt I p.2 p.1 t)
      ((μ.prod (Measure.pi fun _ : Fin N => W)).restrict
        {p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}) := by
  let ν := μ.prod (Measure.pi fun _ : Fin N => W)
  let S := {p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}
  let E (q : Fin N → CemPath t) : Config N :=
    fun i => Sum.elim (fun c : C(Icc (0:ℝ) (t:ℝ),Phase) => c ⟨t,t.2,le_rfl⟩) (fun _ => 0) (q i)
  have hE : Measurable E := measurable_pi_lambda fun i =>
    ((continuous_eval_const (⟨t,t.2,le_rfl⟩ : Icc (0:ℝ) (t:ℝ))).measurable.sumElim
      measurable_const).comp (measurable_pi_apply i)
  have hm := (hE.comp_aemeasurable (pathMap_aemeasurable_of I t μ W hW)).mono_measure
    (Measure.restrict_le_self (s := S) (μ := ν))
  apply hm.congr
  filter_upwards [ae_restrict_mem₀ (survival_nullMeasurable I μ W hW t)] with p hp
  change E (pathMap I t p.1 p.2) = solAt I p.2 p.1 t
  have hlt : (t : ℝ≥0∞) < lifetime I p.2 p.1 := hp
  unfold E pathMap solAt
  rw [dif_pos hlt,dif_pos hlt]
  rfl

theorem survLaw_carried (I : Interaction) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) :
    survLaw I μ W t (domainConfig I.geom N)ᶜ = 0 ∧
    survLaw I μ W t (collisionFree I.geom N)ᶜ = 0 := by
  let S := {p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}
  let ν := (μ.prod (Measure.pi fun _ : Fin N => W)).restrict S
  let f (p : FullPaths N) := wrapConfig I.geom (solAt I p.2 p.1 t)
  have hfm : AEMeasurable f ν :=
    (wrapConfig_measurable I.geom).comp_aemeasurable (solAt_aemeasurable_surviving I μ W hW t)
  change ν.map f _ = 0 ∧ ν.map f _ = 0
  constructor
  · rw [Measure.map_apply_of_aemeasurable hfm (domainConfig_measurableSet I.geom).compl]
    have h : ∀ᵐ p ∂ν, p ∉ f ⁻¹' (domainConfig I.geom N)ᶜ := ae_of_all _ fun p => by
      simpa only [mem_preimage,mem_compl_iff,not_not] using wrapConfig_mem_domain I.geom (solAt I p.2 p.1 t)
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h
  · rw [Measure.map_apply_of_aemeasurable hfm (isOpen_collisionFree I.geom N).measurableSet.compl]
    have h : ∀ᵐ p ∂ν, p ∉ f ⁻¹' (collisionFree I.geom N)ᶜ := by
      filter_upwards [ae_restrict_mem₀ (survival_nullMeasurable I μ W hW t)] with p hp
      simp only [mem_preimage,mem_compl_iff,not_not]
      apply wrapConfig_collisionFree
      rw [solAt_eq_solOf I hp le_rfl]
      exact (solOf_spec I hp).mem_collisionFree t ⟨t.2,le_rfl⟩
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

variable {N : ℕ}

private theorem coord_x_dist_le (z y : Config N) (i : Fin N) :
    ‖(z i).1-(y i).1‖ ≤ dist z y := by
  rw [dist_eq_norm]
  exact (norm_fst_le (z i-y i)).trans (norm_le_pi_norm (z-y) i)

private theorem coord_v_dist_le (z y : Config N) (i : Fin N) :
    ‖(z i).2-(y i).2‖ ≤ dist z y := by
  rw [dist_eq_norm]
  exact (norm_snd_le (z i-y i)).trans (norm_le_pi_norm (z-y) i)

/-- A displacement bounded by a configuration distance loses twice that distance
in separation and only once in velocity and position radii. -/
theorem Kcl_perturb (I : Interaction) {d R e : ℝ} {z y : Config N}
    (hy : y ∈ Kcl I N d R) (hzy : dist z y ≤ e) :
    z ∈ Kcl I N (d-2*e) (R+e) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij p hp
    have he : (y i).1-(y j).1-p =
        ((z i).1-(z j).1-p)+(((y i).1-(z i).1)-((y j).1-(z j).1)) := by abel
    have hdist : dist y z ≤ e := dist_comm z y ▸ hzy
    have hnorm : ‖(y i).1-(y j).1-p‖ ≤ ‖(z i).1-(z j).1-p‖ +
        (‖(y i).1-(z i).1‖ + ‖(y j).1-(z j).1‖) := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    linarith [hy.1 i j hij p hp,(coord_x_dist_le y z i).trans hdist,(coord_x_dist_le y z j).trans hdist]
  · intro i
    have he : (z i).2 = (y i).2+((z i).2-(y i).2) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hy.2.1 i) ((coord_v_dist_le z y i).trans hzy))
  · intro h i
    have he : (z i).1 = (y i).1+((z i).1-(y i).1) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hy.2.2 h i) ((coord_x_dist_le z y i).trans hzy))

theorem Kop_subset_Kcl (I : Interaction) {d R : ℝ} :
    Kop I N d R ⊆ Kcl I N d R :=
  fun _ hz => ⟨fun i j hij p hp => (hz.1 i j hij p hp).le,
    fun i => (hz.2.1 i).le, fun h i => (hz.2.2 h i).le⟩

theorem Kcl_subset_Kop (I : Interaction) {d R d' R' : ℝ} (hd : d' < d) (hR : R < R') :
    Kcl I N d R ⊆ Kop I N d' R' :=
  fun _ hz => ⟨fun i j hij p hp => hd.trans_le (hz.1 i j hij p hp),
    fun i => (hz.2.1 i).trans_lt hR, fun h i => (hz.2.2 h i).trans_lt hR⟩

/-- Invariance of the safe set under lattice shifts. -/
theorem Kcl_shift (I : Interaction) {d R : ℝ} {z : Config N} {p : Fin N → Pos}
    (hp : ∀ i, p i ∈ I.geom.periods) (hz : z ∈ Kcl I N d R) :
    (fun i => ((z i).1+p i,(z i).2)) ∈ Kcl I N d R := by
  refine ⟨?_,hz.2.1,?_⟩
  · intro i j hij q hq
    have he : (z i).1+p i-((z j).1+p j)-q = (z i).1-(z j).1-(q-(p i-p j)) := by abel
    change d ≤ ‖(z i).1+p i-((z j).1+p j)-q‖
    rw [he]
    exact hz.1 i j hij _ (Geometry.sub_mem_periods _ hq (Geometry.sub_mem_periods _ (hp i) (hp j)))
  · intro h i
    have hp0 : p i = 0 := by simpa [h,Geometry.periods] using hp i
    change ‖(z i).1+p i‖ ≤ R
    rw [hp0,add_zero]
    exact hz.2.2 h i

/-- Distance to a nonempty periodically invariant set is itself periodic. -/
theorem infDist_periodic (G : Geometry) (S : Set (Config N)) (hS : S.Nonempty)
    (hpS : ∀ z : Config N, ∀ p : Fin N → Pos, (∀ i, p i ∈ G.periods) →
      z ∈ S → (fun i => ((z i).1+p i,(z i).2)) ∈ S) :
    IsPeriodicConfig G N (fun z => infDist z S) := by
  classical
  intro z i p hp
  let a : Config N := Pi.single i (p,0)
  have hA (y : Config N) (hy : y ∈ S) : y+a ∈ S := by
    have h := hpS y (fun j => (a j).1) (fun j => by
      by_cases hj : j=i
      · subst j; simpa [a] using hp
      · simp [a,hj,Geometry.zero_mem_periods]) hy
    have he : y+a = (fun j => ((y j).1+(a j).1,(y j).2)) := by
      funext j
      by_cases hj : j=i
      · subst j; simp [a,Prod.add_def]
      · simp [a,hj,Prod.add_def]
    rwa [he]
  have hNA (y : Config N) (hy : y ∈ S) : y-a ∈ S := by
    have h := hpS y (fun j => -(a j).1) (fun j => by
      by_cases hj : j=i
      · subst j
        simpa [a] using Geometry.sub_mem_periods G (Geometry.zero_mem_periods G) hp
      · simp [a,hj,Geometry.zero_mem_periods]) hy
    have he : y-a = (fun j => ((y j).1+(-(a j).1),(y j).2)) := by
      funext j
      by_cases hj : j=i
      · subst j; apply Prod.ext <;> simp [a,Prod.sub_def,sub_eq_add_neg,Prod.add_def]
      · simp [a,hj,Prod.sub_def]
    rwa [he]
  have hza : Function.update z i ((z i).1+p,(z i).2) = z+a := by
    funext j
    by_cases hj : j=i
    · subst j; simp [a,Prod.add_def]
    · simp [a,hj]
  change infDist (Function.update z i ((z i).1+p,(z i).2)) S = infDist z S
  rw [hza]
  apply le_antisymm
  · apply (le_infDist hS).2
    intro y hy
    have h := infDist_le_dist_of_mem (x := z+a) (hA y hy)
    simpa only [dist_eq_norm,add_sub_add_right_eq_sub] using h
  · apply (le_infDist hS).2
    intro y hy
    have h := infDist_le_dist_of_mem (x := z) (hNA y hy)
    rw [dist_eq_norm] at h ⊢
    convert h using 2 <;> abel

/-- A periodic Lipschitz killing rate equal to zero on K and one off U. -/
theorem exists_killing_rate (I : Interaction) (n : ℕ) (hn : 1 ≤ n) :
    ∃ η : Config N → ℝ, (∃ L : ℝ≥0, LipschitzWith L η) ∧
      (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧ IsPeriodicConfig I.geom N η ∧
      (∀ z ∈ Kcl I N (1/(n:ℝ)) n, η z = 0) ∧
      (∀ z ∉ Kop I N (1/(2*(n:ℝ))) ((n:ℝ)+1), η z = 1) := by
  let K := Kcl I N (1/(n:ℝ)) n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hK : K.Nonempty
  · let η (z : Config N) := min 1 (8*(n:ℝ)*infDist z K)
    have hconst : LipschitzWith (8*(n:ℝ≥0)) (fun z : Config N => 8*(n:ℝ)*infDist z K) := by
      refine LipschitzWith.of_dist_le_mul fun z y => ?_
      rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8*(n:ℝ))]
      exact mul_le_mul_of_nonneg_left ((lipschitz_infDist_pt K).dist_le_mul z y |>.trans_eq (by simp [Real.dist_eq]))
        (by positivity)
    refine ⟨η,⟨_,hconst.const_min 1⟩,fun z => ⟨le_min zero_le_one (mul_nonneg (by positivity) infDist_nonneg),min_le_left _ _⟩,?_,?_,?_⟩
    · have hp := infDist_periodic I.geom K hK
        (fun _ _ hp hz => Kcl_shift I hp hz)
      intro z i p hper
      dsimp only [η]
      have h := hp z i p hper
      dsimp only at h
      rw [h]
    · intro z hz
      have h : infDist z K = 0 := infDist_zero_of_mem hz
      simp [η,h]
    · intro z hz
      have hd : 1/(8*(n:ℝ)) ≤ infDist z K := by
        apply (le_infDist hK).2
        intro y hy
        by_contra! hh
        apply hz
        have h := Kcl_perturb I hy hh.le
        apply Kcl_subset_Kop I _ _ h
        · have hh1 : 0 < (n:ℝ) := by linarith
          field_simp
          linarith
        · apply (add_lt_add_iff_left _).2
          apply (div_lt_iff₀ (by positivity : 0 < 8*(n:ℝ))).2
          linarith
      have hmul : 1 ≤ 8*(n:ℝ)*infDist z K := by
        have ht := (div_le_iff₀ (by positivity : 0 < 8*(n:ℝ))).mp hd
        linarith [mul_comm (infDist z K) (8*(n:ℝ))]
      exact min_eq_left hmul
  · refine ⟨fun _ => 1,⟨0,LipschitzWith.const _⟩,fun _ => ⟨zero_le_one,le_rfl⟩,
      fun _ _ _ _ => rfl,fun z hz => (hK ⟨z,hz⟩).elim,fun _ _ => rfl⟩

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

variable {N : ℕ}

local instance (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure :=
  config_volume_isAddHaarMeasure N

local instance (N : ℕ) : SigmaFinite (volume : Measure (Config N)) := by
  unfold Config
  exact Measure.pi.sigmaFinite _

local instance (N : ℕ) : IsLocallyFiniteMeasure (volume : Measure (Config N)) := by
  refine ⟨fun x => ⟨closedBall x 1,closedBall_mem_nhds _ zero_lt_one,?_⟩⟩
  exact (isCompact_closedBall x 1).measure_lt_top

theorem exists_mollifier_config {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Config N → ℝ, IsMollifier ε m :=
  ⟨Hierarchy.mollifier ε hε,Hierarchy.mollifier_contDiff _ ε hε,
    Hierarchy.mollifier_nonneg ε hε,fun _ hz => Hierarchy.mollifier_eq_zero ε hε hz,
    Hierarchy.mollifier_integral ε hε⟩

theorem mollifier_config_compact {ε : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m) :
    HasCompactSupport m :=
  HasCompactSupport.intro (isCompact_closedBall 0 ε) fun z hz =>
    hm.2.2.1 z (le_of_lt (by simpa [mem_closedBall_zero_iff,not_le] using hz))

theorem mollifier_config_integrable {ε : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m) :
    Integrable m := hm.1.continuous.integrable_of_hasCompactSupport (mollifier_config_compact hm)

theorem conv_config_integrable {ε : ℝ} {m U : Config N → ℝ} (hm : IsMollifier ε m)
    (hU : Continuous U) (z : Config N) : Integrable (fun y => U (z-y)*m y) := by
  refine ((hU.comp (continuous_const.sub continuous_id)).mul hm.1.continuous).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.intro (isCompact_closedBall 0 ε) fun y hy => by
    change U (z-y)*m y = 0
    rw [hm.2.2.1 y (le_of_lt (by simpa [mem_closedBall_zero_iff,not_le] using hy)),mul_zero]

theorem conv_config_le_local {ε b : ℝ} {m U : Config N → ℝ} (hm : IsMollifier ε m)
    (hU : Continuous U) (z : Config N) (hb : ∀ y, ‖y‖ < ε → U (z-y) ≤ b) :
    conv m U z ≤ b := by
  unfold conv
  calc
    _ ≤ ∫ y, b*m y := integral_mono (conv_config_integrable hm hU z)
      ((mollifier_config_integrable hm).const_mul b) fun y => by
        by_cases hy : ‖y‖ < ε
        · exact mul_le_mul_of_nonneg_right (hb y hy) (hm.2.1 y)
        · rw [hm.2.2.1 y (not_lt.mp hy),mul_zero,mul_zero]
    _ = b := by rw [integral_const_mul,hm.2.2.2,mul_one]

theorem conv_config_ge_local {ε b : ℝ} {m U : Config N → ℝ} (hm : IsMollifier ε m)
    (hU : Continuous U) (z : Config N) (hb : ∀ y, ‖y‖ < ε → b ≤ U (z-y)) :
    b ≤ conv m U z := by
  unfold conv
  calc
    b = ∫ y, b*m y := by rw [integral_const_mul,hm.2.2.2,mul_one]
    _ ≤ _ := integral_mono ((mollifier_config_integrable hm).const_mul b)
      (conv_config_integrable hm hU z) fun y => by
        by_cases hy : ‖y‖ < ε
        · exact mul_le_mul_of_nonneg_right (hb y hy) (hm.2.1 y)
        · rw [hm.2.2.1 y (not_lt.mp hy),mul_zero,mul_zero]

theorem conv_config_periodic {G : Geometry} {m U : Config N → ℝ}
    (hU : IsPeriodicConfig G N U) : IsPeriodicConfig G N (conv m U) := by
  intro z i p hp
  unfold conv
  apply integral_congr_ae
  filter_upwards [] with y
  have he : Function.update z i ((z i).1+p,(z i).2)-y =
      Function.update (z-y) i (((z-y) i).1+p,((z-y) i).2) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp only [Pi.sub_apply,Function.update_self]
      apply Prod.ext
      · simp [Prod.fst_sub]; abel
      · rfl
    · simp [hj]
  rw [he,hU _ i p hp]

theorem conv_config_approx {ε : ℝ} {m U : Config N → ℝ} (hm : IsMollifier ε m)
    {L : ℝ≥0} (hU : LipschitzWith L U) (z : Config N) :
    |conv m U z - U z| ≤ L*ε := by
  rw [abs_le]
  have hpoint (y : Config N) (hy : ‖y‖ < ε) : |U (z-y)-U z| ≤ L*ε := by
    have h := hU.dist_le_mul (z-y) z
    rw [Real.dist_eq,dist_eq_norm,sub_sub_cancel_left,norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy.le L.2)
  constructor
  · have h := conv_config_ge_local hm hU.continuous z (b := U z-L*ε)
      (fun y hy => by linarith [(abs_le.mp (hpoint y hy)).1])
    linarith
  · have h := conv_config_le_local hm hU.continuous z (b := U z+L*ε)
      (fun y hy => by linarith [(abs_le.mp (hpoint y hy)).2])
    linarith

theorem forwardTest_integrable_domain (I : Interaction) {ψ : Config N → ℝ}
    (hψ : IsForwardTest I.geom N ψ) :
    Integrable ψ (volume.restrict (domainConfig I.geom N)) := by
  have hs : IsSmoothTest I.geom N ψ := ⟨hψ.1,hψ.2.2⟩
  obtain ⟨K,hK⟩ := smoothTest_isC3b hs
  obtain ⟨n,hn,hD⟩ := forwardTest_Kcl I hψ
  let D := domainConfig I.geom N
  have hDmeas : MeasurableSet D := domainConfig_measurableSet I.geom
  have hball (z : Config N) (hz : z ∈ D) (h0 : ψ z ≠ 0) :
      z ∈ closedBall (0:Config N) (max (n:ℝ) 2) := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Prod.norm_def]
    apply max_le_iff.2
    refine ⟨?_,((hD z h0).2.1 i).trans (le_max_left _ _)⟩
    cases hg : I.geom with
    | whole => exact ((hD z h0).2.2 hg i).trans (le_max_left _ _)
    | torus =>
      have hcell : (z i).1 ∈ Geometry.cell .torus := by
        have h := hz i (mem_univ _)
        exact hg ▸ h.1
      have hh : ‖(z i).1‖ ≤ 2 := by
        have h3 : ∀ a : Fin 3, (z i).1 a ^ 2 ≤ 1 := fun a => by
          nlinarith [(hcell a).1,(hcell a).2]
        rw [EuclideanSpace.norm_eq]
        apply Real.sqrt_le_iff.2
        refine ⟨by norm_num,?_⟩
        simp only [Real.norm_eq_abs,sq_abs]
        have hsum : ∑ a : Fin 3, (z i).1 a ^ 2 ≤ ∑ _a : Fin 3, (1:ℝ) :=
          Finset.sum_le_sum fun a _ => h3 a
        simp at hsum
        linarith
      exact hh.trans (le_max_right _ _)
  classical
  have hI : Integrable (fun z => if z ∈ closedBall (0:Config N) (max (n:ℝ) 2) then ψ z else 0) := by
    change Integrable ((closedBall (0:Config N) (max (n:ℝ) 2)).indicator ψ)
    exact (hψ.1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  apply (hI.integrableOn (s := D)).congr
  filter_upwards [ae_restrict_mem hDmeas] with z hz
  classical
  by_cases h0 : ψ z = 0
  · simp [h0]
  · simp [hball z hz h0]

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

theorem forwardTest_lipschitz (I : Interaction) {ψ : Config N → ℝ}
    (hψ : IsForwardTest I.geom N ψ) : ∃ L : ℝ≥0, LipschitzWith L ψ := by
  obtain ⟨K,hK⟩ := smoothTest_isC3b (show IsSmoothTest I.geom N ψ from ⟨hψ.1,hψ.2.2⟩)
  have hK0 := (abs_nonneg _).trans (hK.bound0 0)
  refine ⟨⟨K,hK0⟩,lipschitzWith_of_nnNorm_fderiv_le (hK.contDiff.differentiable (by norm_num))
    (fun z => ?_)⟩
  exact_mod_cast hK.bound1 z

/-- Chain rule for the regularised generator. Its extra Hessian term is a
sum of squares in the velocity directions. -/
theorem genReg_chain (I : Interaction) (ρ : ℝ) {U : Config N → ℝ} {φ : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hφ : ContDiff ℝ 2 φ) (z : Config N) :
    genReg I N ρ (fun z => φ (U z)) z =
      deriv φ (U z) * genReg I N ρ U z +
        I.σ * deriv (deriv φ) (U z) *
          ∑ i : Fin N, ∑ a : Fin 3,
            (fderiv ℝ U z (liftPV 0 (Pi.single i (EuclideanSpace.single a 1))))^2 := by
  have hUd := hU.differentiable (by norm_num)
  have hφd := hφ.differentiable (by norm_num)
  have hU1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hφ1 : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hfirst (z' : Config N) :
      fderiv ℝ (fun x => φ (U x)) z' = deriv φ (U z') • fderiv ℝ U z' := by
    change fderiv ℝ (φ ∘ U) z' = _
    rw [fderiv_comp z' (hφd _) (hUd _)]
    apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply,fderiv_eq_deriv_mul]
    rfl
  have hfirst' : fderiv ℝ (fun x => φ (U x)) =
      (fun x => deriv φ (U x) • fderiv ℝ U x) := funext hfirst
  have hsecond (w : Config N) :
      iteratedFDeriv ℝ 2 (fun x => φ (U x)) z ![w,w] =
      deriv φ (U z) * iteratedFDeriv ℝ 2 U z ![w,w] +
        deriv (deriv φ) (U z) * (fderiv ℝ U z w)^2 := by
    have hcd : DifferentiableAt ℝ (fun x => deriv φ (U x)) z :=
      (hφ1.differentiable (by norm_num) (U z)).comp z (hUd z)
    rw [Dynkin.iteratedFDeriv_two_pair,Dynkin.iteratedFDeriv_two_pair,hfirst',
      fderiv_fun_smul hcd (hU1.differentiable one_ne_zero z)]
    have hφfirst : fderiv ℝ (fun x => deriv φ (U x)) z w =
        deriv (deriv φ) (U z) * fderiv ℝ U z w := by
      change fderiv ℝ (deriv φ ∘ U) z w = _
      rw [fderiv_comp z (hφ1.differentiable (by norm_num) _) (hUd _)]
      rw [ContinuousLinearMap.comp_apply,fderiv_eq_deriv_mul]
    change deriv φ (U z) * fderiv ℝ (fderiv ℝ U) z w w +
        fderiv ℝ (fun x => deriv φ (U x)) z w * fderiv ℝ U z w = _
    rw [hφfirst]
    ring
  have hcd : ContDiff ℝ 2 (fun z => φ (U z)) := hφ.comp hU
  have hap (w : Config N) : fderiv ℝ (fun z => φ (U z)) z w = deriv φ (U z)*fderiv ℝ U z w := by
    rw [hfirst]; rfl
  rw [genReg,Dynkin.genK_eq_closed hcd,genReg,Dynkin.genK_eq_closed hU]
  simp_rw [hap,hsecond]
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem genReg_of_isSep (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Config N → ℝ} {z : Config N} (hz : IsSep I ρ z) :
    genReg I N ρ U z = configGen I N U z := by
  rw [genReg,← Dynkin.genK_eq_configGen]
  have he : forceReg I N ρ z = force I N z := funext (forceReg_eq_force I hρ
    ((isSep_iff_perDist I ρ z).1 hz))
  rw [he]

/-- Local vanishing isolates every derivative entering the generator. -/
theorem genReg_zero_of_eventually_zero (I : Interaction) (ρ : ℝ)
    {U : Config N → ℝ} {z : Config N} (hU : ContDiff ℝ 2 U)
    (hz : U =ᶠ[𝓝 z] fun _ => 0) :
    genReg I N ρ U z = 0 ∧ configGen I N U z = 0 := by
  have hd : fderiv ℝ U z = 0 := by
    rw [hz.fderiv_eq]
    simp
  have hdd : iteratedFDeriv ℝ 2 U z = 0 := by
    rw [(hz.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp
  have hk (b : Fin N → Pos) : genK I.σ U z b = 0 := by
    rw [Dynkin.genK_eq_closed hU,hd,hdd]
    simp
  exact ⟨hk _,hk _⟩

/-- A test supported strictly inside the regularised region has identical
singular and regularised generators at every configuration. -/
theorem genReg_eq_configGen_supported (I : Interaction) {ρ d R : ℝ} (hρ : 0 < ρ)
    (hρd : ρ < d) {U : Config N → ℝ} (hU : ContDiff ℝ 2 U)
    (hs : ∀ z, U z ≠ 0 → z ∈ Kcl I N d R) (z : Config N) :
    genReg I N ρ U z = configGen I N U z := by
  by_cases hz : IsSep I ρ z
  · exact genReg_of_isSep I hρ hz
  · have hz' : z ∉ Kcl I N d R := fun hz' => hz
      (fun i j hij p hp => hρd.trans_le (hz'.1 i j hij p hp))
    have hzero : U =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(Kcl_isClosed I d R).isOpen_compl.mem_nhds hz'] with y hy
      by_contra h; exact hy (hs y h)
    obtain ⟨h1,h2⟩ := genReg_zero_of_eventually_zero I ρ hU hzero
    rw [h1,h2]

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

local instance (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure :=
  config_volume_isAddHaarMeasure N
local instance (N : ℕ) : IsLocallyFiniteMeasure (volume : Measure (Config N)) := by
  refine ⟨fun x => ⟨closedBall x 1,closedBall_mem_nhds _ zero_lt_one,?_⟩⟩
  exact (isCompact_closedBall x 1).measure_lt_top

theorem conv_config_joint {ε t : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m)
    {U : ℝ → Config N → ℝ}
    (hU : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Config N => conv m (U q.1) q.2) (Icc 0 t ×ˢ univ) := by
  simp_rw [conv_eq_mollifyConv]
  exact mollifyConv_joint hU hm.1.continuous (mollifier_config_compact hm)

theorem conv_config_fderiv_joint {ε t : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m)
    {U : ℝ → Config N → ℝ}
    (hU : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ))
    (hUc : ∀ a ∈ Icc 0 t, Continuous (U a)) :
    ContinuousOn (fun q : ℝ × Config N => fderiv ℝ (conv m (U q.1)) q.2)
      (Icc 0 t ×ˢ univ) := by
  have hm1 : ContDiff ℝ 1 m := hm.1.of_le (by simp)
  have h := mollifyConv_joint hU
    (hm1.continuous_fderiv one_ne_zero)
    (show HasCompactSupport (fderiv ℝ m) from (mollifier_config_compact hm).fderiv (𝕜 := ℝ))
  apply h.congr
  intro q hq
  dsimp only
  rw [conv_eq_mollifyConv,mollifyConv_fderiv (hUc q.1 hq.1).locallyIntegrable
    (mollifier_config_compact hm) (hm.1.of_le (by simp))]

theorem IsForwardSol.restrict_time {I : Interaction} {T t : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)}
    (hν : IsForwardSol I T μ ν) (ht : t ≤ T) : IsForwardSol I t μ ν := by
  have he : Icc (0:ℝ) (t:ℝ) ⊆ Icc (0:ℝ) (T:ℝ) :=
    Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  exact ⟨fun s hs => hν.isProbabilityMeasure s (he hs),fun s hs => hν.carried s (he hs),
    hν.initial,fun f hf => (hν.narrowContinuous f hf).mono he,
    fun f hf s hs => hν.weakForm f hf s (he hs)⟩

/-- The mollified cutoff is supported in a smaller regularisation region.
A nonzero value forces the centre to lie near an input point of V. -/
theorem mollified_support (I : Interaction) (n : ℕ) (hn : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hεn : ε ≤ 1/(32*(n:ℝ)))
    {m U : Config N → ℝ} (hm : IsMollifier ε m) (hU : Continuous U)
    (hOff : ∀ z ∉ Kop I N (1/(4*(n:ℝ))) ((n:ℝ)+2), U z ≤ δ)
    {φ : ℝ → ℝ} (hφ : ∀ y, y ≤ δ → φ y = 0)
    (z : Config N) (hz : φ (conv m U z) ≠ 0) :
    z ∈ Kcl I N (3/(16*(n:ℝ))) ((n:ℝ)+3) := by
  have hnd : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsome : ∃ y : Config N, ‖y‖ < ε ∧ δ < U (z-y) := by
    by_contra! h
    exact hz (hφ _ (conv_config_le_local hm hU z h))
  obtain ⟨y,hy,huy⟩ := hsome
  have hp : z-y ∈ Kop I N (1/(4*(n:ℝ))) ((n:ℝ)+2) := by
    by_contra hh
    exact not_le_of_gt huy (hOff _ hh)
  have hdist : dist z (z-y) ≤ ε := by rw [dist_eq_norm,sub_sub_cancel]; exact hy.le
  have ht := Kcl_perturb I (Kop_subset_Kcl I hp) hdist
  apply Kcl_mono I _ _ ht
  · have he : 1/(4*(n:ℝ))-2*(1/(32*(n:ℝ))) = 3/(16*(n:ℝ)) := by
      field_simp
      ring
    rw [← he]
    linarith
  · have hsmall : 1/(32*(n:ℝ)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 32*(n:ℝ))).2
      linarith
    linarith

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

/-- A time slice of a jointly continuous function is continuous. -/
private theorem dominateTime_slice_cont {N : ℕ} {T : ℝ} {f : ℝ → Config N → ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) : Continuous (f s) := by
  rw [← continuousOn_univ]
  have hpair : Continuous (fun z : Config N => (s,z)) := by fun_prop
  exact hf.comp hpair.continuousOn (fun z _ => ⟨hs, mem_univ z⟩)

/-- A closed support bound on the carried domain makes time continuity uniform there. -/
private theorem dominateTime_uniform {N : ℕ} {T B : ℝ} {D : Set (Config N)}
    {f : ℝ → Config N → ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc 0 T ×ˢ univ))
    (hz : ∀ s ∈ Icc 0 T, ∀ z ∈ D, z ∉ closedBall 0 B → f s z = 0) :
    ∀ ε > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, dist s r < d →
      ∀ z ∈ D, |f s z - f r z| ≤ ε := by
  have hc : IsCompact (Icc 0 T ×ˢ closedBall (0 : Config N) B) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc := hc.uniformContinuousOn_of_continuous (hf.mono
    (Set.prod_mono_right (Set.subset_univ _)))
  intro ε hε
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨d, hd, fun s hs r hr hsr z hzD => ?_⟩
  by_cases hzb : z ∈ closedBall (0 : Config N) B
  · have hab : dist (s,z) (r,z) < d := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hsr, hd⟩
    exact (by simpa [Real.dist_eq] using
      (hclose (s,z) ⟨hs,hzb⟩ (r,z) ⟨hr,hzb⟩ hab).le)
  · simp [hz s hs z hzD hzb, hz r hr z hzD hzb, hε.le]

/-- Jointly continuous supported observables are uniformly bounded on the carried domain. -/
private theorem dominateTime_bound {N : ℕ} {T B : ℝ} {D : Set (Config N)}
    {f : ℝ → Config N → ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc 0 T ×ˢ univ))
    (hz : ∀ s ∈ Icc 0 T, ∀ z ∈ D, z ∉ closedBall 0 B → f s z = 0) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 T, ∀ z ∈ D, |f s z| ≤ C := by
  have hc : IsCompact (Icc 0 T ×ˢ closedBall (0 : Config N) B) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun q : ℝ × Config N => |f q.1 q.2|)
      (Icc 0 T ×ˢ closedBall 0 B) := continuous_abs.comp_continuousOn
    (hf.mono (Set.prod_mono_right (Set.subset_univ _)))
  obtain ⟨C, hC⟩ := hc.bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs z hzD => ?_⟩
  by_cases hzb : z ∈ closedBall (0 : Config N) B
  · exact le_trans (hC ⟨(s,z),⟨hs,hzb⟩,rfl⟩) (le_max_left _ _)
  · simp [hz s hs z hzD hzb]

/-- Narrow continuity suffices for a continuous periodic test bounded only on the carried domain:
clip it to a bounded continuous periodic test. -/
private theorem dominateTime_narrow_on_domain {I : Interaction} {N : ℕ} {T : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)} (hν : IsForwardSol I T μ ν)
    {φ : Config N → ℝ} (hφ : Continuous φ) (hp : IsPeriodicConfig I.geom N φ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z ∈ domainConfig I.geom N, |φ z| ≤ C) :
    ContinuousOn (fun s => ∫ z, φ z ∂(ν s)) (Icc (0 : ℝ) T) := by
  let g : Config N → ℝ := fun z => min C (max (-C) (φ z))
  have hg : IsConfigBCF I.geom N g := by
    refine ⟨by unfold g; fun_prop, ⟨C, fun z => ?_⟩, ?_⟩
    · rw [abs_le]
      unfold g
      exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    · intro z i y hy
      simp only [g, hp z i y hy]
  apply (hν.narrowContinuous g hg).congr
  intro s hs
  apply integral_congr_ae
  have hae : ∀ᵐ z ∂(ν s), z ∈ domainConfig I.geom N := ae_iff.mpr (hν.carried s hs)
  filter_upwards [hae] with z hz
  have h := abs_le.mp (hb z hz)
  simp [g, max_eq_right h.1, min_eq_right h.2]

/-- A slice is integrable for each narrowly continuous probability on the carried domain. -/
private theorem dominateTime_slice_integrable {I : Interaction} {N : ℕ} {T : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)} (hν : IsForwardSol I T μ ν)
    {f : ℝ → Config N → ℝ} (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ univ)) {C : ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N, |f s z| ≤ C)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb' : b ∈ Icc (0 : ℝ) T) :
    Integrable (f b) (ν a) := by
  let := hν.isProbabilityMeasure a ha
  apply Integrable.of_bound (dominateTime_slice_cont hf hb').aestronglyMeasurable C
  have hae : ∀ᵐ z ∂(ν a), z ∈ domainConfig I.geom N := ae_iff.mpr (hν.carried a ha)
  filter_upwards [hae] with z hz
  simpa only [Real.norm_eq_abs] using hb b hb' z hz

/-- Integrating a jointly continuous, uniformly supported periodic observable against a
narrowly continuous probability is jointly continuous in the two time arguments. -/
private theorem dominateTime_joint_integral {I : Interaction} {N : ℕ} {T : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)} (hν : IsForwardSol I T μ ν)
    {f : ℝ → Config N → ℝ} {B : ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hp : ∀ s ∈ Icc (0 : ℝ) T, IsPeriodicConfig I.geom N (f s))
    (hz : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N, z ∉ closedBall 0 B → f s z = 0) :
    ContinuousOn (fun q : ℝ × ℝ => ∫ z, f q.2 z ∂(ν q.1))
      (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := by
  obtain ⟨C,hC,hb⟩ := dominateTime_bound hf hz
  rw [Metric.continuousOn_iff]
  intro p hp' ε hε
  obtain ⟨d,hd,huct⟩ := dominateTime_uniform hf hz (ε/3) (by positivity)
  have hfix := dominateTime_narrow_on_domain hν (dominateTime_slice_cont hf hp'.2)
    (hp p.2 hp'.2) hC (hb p.2 hp'.2)
  obtain ⟨e,he,hucx⟩ := Metric.continuousOn_iff.mp hfix p.1 hp'.1 (ε/3) (by positivity)
  refine ⟨min d e, lt_min hd he, fun q hq hqp => ?_⟩
  have hq1 : dist q.1 p.1 < e := by
    apply lt_of_lt_of_le _ (min_le_right d e)
    exact lt_of_le_of_lt (le_max_left _ _) (by simpa only [Prod.dist_eq] using hqp)
  have hq2 : dist q.2 p.2 < d := by
    apply lt_of_lt_of_le _ (min_le_left d e)
    exact lt_of_le_of_lt (le_max_right _ _) (by simpa only [Prod.dist_eq] using hqp)
  have hiq := dominateTime_slice_integrable hν hf hb hq.1 hq.2
  have hip := dominateTime_slice_integrable hν hf hb hq.1 hp'.2
  have hbound : |(∫ z, f q.2 z ∂(ν q.1)) - ∫ z, f p.2 z ∂(ν q.1)| ≤ ε/3 := by
    rw [← integral_sub hiq hip, ← Real.norm_eq_abs]
    let := hν.isProbabilityMeasure q.1 hq.1
    have hae : ∀ᵐ z ∂(ν q.1), z ∈ domainConfig I.geom N := ae_iff.mpr (hν.carried q.1 hq.1)
    have hnorm : ∀ᵐ z ∂(ν q.1), ‖f q.2 z - f p.2 z‖ ≤ ε/3 := by
      filter_upwards [hae] with z hzD
      simpa only [Real.norm_eq_abs] using huct q.2 hq.2 p.2 hp'.2 hq2 z hzD
    simpa using norm_integral_le_of_norm_le_const hnorm
  rw [Real.dist_eq]
  have hfix' := hucx q.1 hq.1 hq1
  rw [Real.dist_eq] at hfix'
  calc
    _ ≤ |(∫ z, f q.2 z ∂(ν q.1)) - ∫ z, f p.2 z ∂(ν q.1)| +
          |(∫ z, f p.2 z ∂(ν q.1)) - ∫ z, f p.2 z ∂(ν p.1)| :=
      abs_sub_le _ _ _
    _ < ε := by linarith

/-- The position norm on the unit torus cell is at most two. -/
private theorem dominateTime_cell_bound (x : Pos) (hx : x ∈ Geometry.cell .torus) : ‖x‖ ≤ 2 := by
  change ∀ i, 0 ≤ x i ∧ x i < 1 at hx
  have h3 : ∀ i, x i ^ 2 ≤ 1 := fun i => by
    nlinarith [(hx i).1, (hx i).2]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin 3, x i ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => h3 i
  simp at hsum
  linarith

/-- The support is in one compact ball on the domain of the forward measures. -/
private theorem dominateTime_Kcl_bound {I : Interaction} {N : ℕ} {δ R : ℝ} {z : Config N}
    (hz : z ∈ Kcl I N δ R) (hzD : z ∈ domainConfig I.geom N) :
    z ∈ closedBall 0 (max R 2) := by
  have hB : 0 ≤ max R 2 := le_trans (by norm_num) (le_max_right _ _)
  rw [mem_closedBall_zero_iff]
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro i
  rw [Prod.norm_def]
  apply max_le
  · cases hg : I.geom
    · exact le_trans (hz.2.2 hg i) (le_max_left _ _)
    · have hcell : (z i).1 ∈ Geometry.cell .torus := by
        have hi := hzD i (mem_univ i)
        simpa [Geometry.domain, hg] using hi.1
      exact le_trans (dominateTime_cell_bound _ hcell) (le_max_right _ _)
  · exact le_trans (hz.2.1 i) (le_max_left _ _)

/-- The derivative of the moving test satisfies the frozen spatial support and periodicity. -/
private theorem dominateTime_dw_support_periodic {I : Interaction} {N : ℕ} {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) {w dw : ℝ → Config N → ℝ} {δ R : ℝ}
    (hw : ∀ s ∈ Icc (0 : ℝ) T, IsForwardTest I.geom N (w s))
    (hsupp : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, w s z ≠ 0 → z ∈ Kcl I N δ R)
    (hd : ∀ z : Config N, ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => w u z) (dw s z) (Icc (0 : ℝ) T) s) :
    (∀ s ∈ Icc (0 : ℝ) T, ∀ z, z ∉ Kcl I N δ R → dw s z = 0) ∧
    ∀ s ∈ Icc (0 : ℝ) T, IsPeriodicConfig I.geom N (dw s) := by
  have hu := uniqueDiffOn_Icc hT
  constructor
  · intro s hs z hz
    have hzero : ∀ u ∈ Icc (0 : ℝ) T, w u z = 0 := fun u hu => by
      by_contra hne
      exact hz (hsupp u hu z hne)
    have hd0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (dw s z) (Icc 0 T) s :=
      (hd z s hs).congr (fun u hu => (hzero u hu).symm) (hzero s hs).symm
    rw [← hd0.derivWithin (hu s hs)]
    change derivWithin (Function.const ℝ (0 : ℝ)) (Icc 0 (T : ℝ)) s = 0
    simp only [derivWithin_const, Pi.zero_apply]
  · intro s hs z i y hy
    have hper (u : ℝ) (hu' : u ∈ Icc (0 : ℝ) T) :
        w u (Function.update z i ((z i).1 + y, (z i).2)) = w u z :=
      (hw u hu').2.2.1 z i y hy
    have hd' := (hd (Function.update z i ((z i).1 + y, (z i).2)) s hs).congr
      (fun u hu' => (hper u hu').symm) (hper s hs).symm
    rw [← hd'.derivWithin (hu s hs), (hd z s hs).derivWithin (hu s hs)]


end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

/-- Applying the time-dependent forward formulation to the smooth cutoff of a
mollified backward semigroup. The mollifier scale error is the only loss. -/
theorem forward_mollified_estimate (I : Interaction) {t : ℝ≥0} (ht : 0 < (t:ℝ))
    (μ : Measure (Config N)) (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I t μ ν)
    (n : ℕ) (hn : 1 ≤ n) {j δ ε C : ℝ} (hj : 0 ≤ j) (hε : 0 < ε)
    (hεn : ε ≤ 1/(32*(n:ℝ))) (hC : 0 ≤ C)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤:ℕ∞) φ)
    (hφ0 : ∀ y, y ≤ δ → φ y = 0)
    (hφ1 : ∀ y, 0 ≤ deriv φ y ∧ deriv φ y ≤ 1)
    (hφ2 : ∀ y, 0 ≤ deriv (deriv φ) y)
    {η m : Config N → ℝ} (hm : IsMollifier ε m) (hηc : Continuous η)
    (hη0 : ∀ z, 0 ≤ η z)
    {U du e : ℝ → Config N → ℝ}
    (hUc : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 (t:ℝ) ×ˢ univ))
    (hUs : ∀ a ∈ Icc (0:ℝ) (t:ℝ), Continuous (U a))
    (hUp : ∀ a, IsPeriodicConfig I.geom N (U a)) (hU0 : ∀ a z, 0 ≤ U a z)
    (hOff : ∀ a ∈ Icc (0:ℝ) (t:ℝ), ∀ z ∉ Kop I N (1/(4*(n:ℝ))) ((n:ℝ)+2), U a z ≤ δ)
    (hsm : ∀ a ∈ Icc (0:ℝ) (t:ℝ), ContDiff ℝ (⊤:ℕ∞) (conv m (U a)))
    (hder : ∀ z, ∀ a ∈ Icc (0:ℝ) (t:ℝ),
      HasDerivWithinAt (fun a' => conv m (U a') z) (du a z) (Icc 0 (t:ℝ)) a)
    (hduc : ContinuousOn (fun q : ℝ × Config N => du q.1 q.2) (Icc 0 (t:ℝ) ×ˢ univ))
    (hgen : ContinuousOn (fun q : ℝ × Config N =>
      genReg I N (1/(8*(n:ℝ))) (conv m (U q.1)) q.2) (Icc 0 (t:ℝ) ×ˢ univ))
    (heq : ∀ a ∈ Icc (0:ℝ) (t:ℝ), ∀ z, du a z =
      genReg I N (1/(8*(n:ℝ))) (conv m (U a)) z - j * conv m (fun y => η y*U a y) z + e a z)
    (he : ∀ a z, |e a z| ≤ C*ε) :
    ∫ z, φ (conv m (U 0) z) ∂(ν t) ≥
      (∫ z, φ (conv m (U t) z) ∂μ) - C*ε*t := by
  let ρ := 1/(8*(n:ℝ))
  let d := 3/(16*(n:ℝ))
  let R := (n:ℝ)+3
  let S := Icc (0:ℝ) (t:ℝ)
  let V (s : ℝ) := conv m (U ((t:ℝ)-s))
  let w (s : ℝ) (z : Config N) := φ (V s z)
  let dw (s : ℝ) (z : Config N) := -(deriv φ (V s z) * du ((t:ℝ)-s) z)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρd : ρ < d := by
    dsimp [ρ,d]; field_simp; linarith
  have hTmap (a : ℝ) (ha : a ∈ S) : (t:ℝ)-a ∈ S := ⟨by linarith [ha.2],by linarith [ha.1]⟩
  have hwcd (a : ℝ) (ha : a ∈ S) : ContDiff ℝ (⊤:ℕ∞) (w a) :=
    hφ.comp (hsm _ (hTmap a ha))
  have hsupp (a : ℝ) (ha : a ∈ S) (z : Config N) (hz : w a z ≠ 0) :
      z ∈ Kcl I N d R :=
    mollified_support I n hn hε hεn hm (hUs _ (hTmap a ha)) (hOff _ (hTmap a ha)) hφ0 z hz
  have hw : ∀ a ∈ S, IsForwardTest I.geom N (w a) := by
    intro a ha
    refine ⟨hwcd a ha,⟨d,hρ.trans hρd,fun z hz => (hsupp a ha z hz).1⟩,?_,?_,?_⟩
    · intro z i p hp
      have h := conv_config_periodic (m := m) (hUp ((t:ℝ)-a)) z i p hp
      simp only [w,V,h]
    · refine ⟨R,fun z hz => ?_⟩
      by_contra h
      obtain ⟨i,hi⟩ := hz
      exact not_lt_of_ge ((hsupp a ha z h).2.1 i) hi
    · intro hg
      refine ⟨R,fun z hz => ?_⟩
      by_contra h
      obtain ⟨i,hi⟩ := hz
      exact not_lt_of_ge ((hsupp a ha z h).2.2 hg i) hi
  have hds : ∀ z, ∀ s ∈ S, HasDerivWithinAt (fun u => w u z) (dw s z) S s := by
    intro z s hs
    have hsub : HasDerivWithinAt (fun a : ℝ => (t:ℝ)-a) (-1) S s := by
      exact ((hasDerivAt_id s).const_sub (t:ℝ)).hasDerivWithinAt
    have hV := (hder z _ (hTmap s hs)).comp s hsub hTmap
    have hφd := (hφ.differentiable (by simp) (V s z)).hasDerivAt
    have h := hφd.comp_hasDerivWithinAt s hV
    convert h using 1 <;> simp [dw,w,V,Function.comp_def] <;> ring
  let rev (q : ℝ × Config N) := ((t:ℝ)-q.1,q.2)
  have hrevc : Continuous rev := by unfold rev; fun_prop
  have hrevm : MapsTo rev (S ×ˢ (univ : Set (Config N))) (S ×ˢ univ) :=
    fun q hq => ⟨hTmap q.1 hq.1,mem_univ _⟩
  have hVc : ContinuousOn (fun q : ℝ × Config N => V q.1 q.2) (S ×ˢ univ) :=
    (conv_config_joint hm hUc).comp hrevc.continuousOn hrevm
  have hVd : ContinuousOn (fun q : ℝ × Config N => fderiv ℝ (V q.1) q.2) (S ×ˢ univ) :=
    (conv_config_fderiv_joint hm hUc hUs).comp hrevc.continuousOn hrevm
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hφ3 : ContDiff ℝ 3 φ := hφ.of_le (by simp)
  have hφ'' : Continuous (deriv (deriv φ)) :=
    (show ContDiff ℝ 2 (deriv φ) from hφ3.deriv').continuous_deriv (by norm_num)
  have hdwc : ContinuousOn (fun q : ℝ × Config N => dw q.1 q.2) (S ×ˢ univ) :=
    ((hφ'.comp_continuousOn hVc).mul (hduc.comp hrevc.continuousOn hrevm)).neg
  have hgen_eq (s : ℝ) (hs : s ∈ S) (z : Config N) :
      configGen I N (w s) z = genReg I N ρ (w s) z :=
    (genReg_eq_configGen_supported I hρ hρd ((hwcd s hs).of_le (by simp)) (hsupp s hs) z).symm
  have hgen_chain (s : ℝ) (hs : s ∈ S) (z : Config N) :
      configGen I N (w s) z =
        deriv φ (V s z) * genReg I N ρ (V s) z +
          I.σ * deriv (deriv φ) (V s z) *
            ∑ i : Fin N, ∑ a : Fin 3,
              (fderiv ℝ (V s) z (liftPV 0 (Pi.single i (EuclideanSpace.single a 1))))^2 := by
    rw [hgen_eq s hs z]
    exact genReg_chain I ρ ((hsm _ (hTmap s hs)).of_le (by simp)) (hφ.of_le (by simp)) z
  have hLc : ContinuousOn (fun q : ℝ × Config N => configGen I N (w q.1) q.2) (S ×ˢ univ) := by
    refine (show ContinuousOn (fun q : ℝ × Config N => deriv φ (V q.1 q.2) *
        genReg I N ρ (V q.1) q.2 + I.σ * deriv (deriv φ) (V q.1 q.2) *
          ∑ i : Fin N, ∑ a : Fin 3,
            (fderiv ℝ (V q.1) q.2 (liftPV 0 (Pi.single i (EuclideanSpace.single a 1))))^2)
        (S ×ˢ univ) from ?_).congr (fun q hq => hgen_chain q.1 hq.1 q.2)
    exact ((hφ'.comp_continuousOn hVc).mul (hgen.comp hrevc.continuousOn hrevm)).add
      ((continuousOn_const.mul (hφ''.comp_continuousOn hVc)).mul
        (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun a _ =>
          (hVd.clm_apply continuousOn_const).pow 2))
  have hpoint (s : ℝ) (hs : s ∈ S) (z : Config N) :
      -(C*ε) ≤ dw s z + configGen I N (w s) z := by
    have hnconv : 0 ≤ conv m (fun y => η y*U ((t:ℝ)-s) y) z :=
      conv_config_ge_local hm (hηc.mul (hUs _ (hTmap s hs))) z
        (fun y _ => mul_nonneg (hη0 _) (hU0 _ _))
    rw [hgen_chain s hs z]
    unfold dw
    rw [heq _ (hTmap s hs) z]
    have he' := (abs_le.mp (he ((t:ℝ)-s) z)).2
    have hφ'0 := hφ1 (V s z)
    have hprod := mul_le_mul_of_nonneg_left he' hφ'0.1
    have hprod' := mul_le_mul_of_nonneg_right hφ'0.2 (mul_nonneg hC hε.le)
    have hpos : 0 ≤ deriv φ (V s z) * (j*conv m (fun y => η y*U ((t:ℝ)-s) y) z) :=
      mul_nonneg hφ'0.1 (mul_nonneg hj hnconv)
    have hdiff : 0 ≤ I.σ * deriv (deriv φ) (V s z) *
        ∑ i : Fin N, ∑ a : Fin 3,
          (fderiv ℝ (V s) z (liftPV 0 (Pi.single i (EuclideanSpace.single a 1))))^2 :=
      mul_nonneg (mul_nonneg I.σ_pos.le (hφ2 _)) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun a _ => sq_nonneg _)
    change - (C*ε) ≤ -(deriv φ (V s z) *
      (genReg I N ρ (V s) z - j * conv m (fun y => η y*U ((t:ℝ)-s) y) z + e ((t:ℝ)-s) z)) + _
    nlinarith
  obtain ⟨hdzero,hdper⟩ := dominateTime_dw_support_periodic ht hw hsupp hds
  have hLzero (s : ℝ) (hs : s ∈ S) (z : Config N) (hz : z ∉ Kcl I N d R) :
      configGen I N (w s) z = 0 := by
    have hz0 : w s =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(Kcl_isClosed I d R).isOpen_compl.mem_nhds hz] with y hy
      by_contra h; exact hy (hsupp s hs y h)
    exact (genReg_zero_of_eventually_zero I ρ ((hwcd s hs).of_le (by simp)) hz0).2
  have hLp (s : ℝ) (hs : s ∈ S) : IsPeriodicConfig I.geom N (configGen I N (w s)) := by
    have htest : IsSmoothTest I.geom N (w s) := ⟨(hw s hs).1,(hw s hs).2.2⟩
    have hp := genReg_periodic I hρ htest
    intro z i p hp'
    rw [hgen_eq s hs _,hgen_eq s hs _]
    exact hp z i p hp'
  let G (s : ℝ) (z : Config N) := dw s z + configGen I N (w s) z
  have hGc : ContinuousOn (fun q : ℝ × Config N => G q.1 q.2) (S ×ˢ univ) := hdwc.add hLc
  have hGp (s : ℝ) (hs : s ∈ S) : IsPeriodicConfig I.geom N (G s) := by
    intro z i p hp
    dsimp only [G]
    rw [hdper s hs z i p hp,hLp s hs z i p hp]
  have hGzero (s : ℝ) (hs : s ∈ S) (z : Config N) (hz : z ∈ domainConfig I.geom N)
      (hb : z ∉ closedBall 0 (max R 2)) : G s z = 0 := by
    have hnK : z ∉ Kcl I N d R := fun hk => hb (dominateTime_Kcl_bound hk hz)
    simp [G,hdzero s hs z hnK,hLzero s hs z hnK]
  have hGjoint := dominateTime_joint_integral hν hGc hGp hGzero
  have hdiag : Continuous (fun s : ℝ => (s,s)) := by fun_prop
  have hGdiag : ContinuousOn (fun s => ∫ z, G s z ∂(ν s)) S :=
    hGjoint.comp hdiag.continuousOn (fun s hs => ⟨hs,hs⟩)
  have hGint : IntervalIntegrable (fun s => ∫ z, G s z ∂(ν s)) volume 0 t :=
    hGdiag.intervalIntegrable_of_Icc ht.le
  obtain ⟨D,hD,hDb⟩ := dominateTime_bound hGc hGzero
  have hGpoint (s : ℝ) (hs : s ∈ S) : -(C*ε) ≤ ∫ z, G s z ∂(ν s) := by
    letI := hν.isProbabilityMeasure s hs
    have hI := dominateTime_slice_integrable hν hGc hDb hs hs
    calc
      _ = ∫ _z : Config N, -(C*ε) ∂(ν s) := by simp
      _ ≤ _ := integral_mono (integrable_const _) hI (hpoint s hs)
  have htime := intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hGint hGpoint
  have hwid := weak_timedep I t μ ν hν w dw hw
    ⟨d,R,hρ.trans hρd,hsupp⟩ hds hdwc hLc t ⟨ht.le,le_rfl⟩
  change (∫ z, w t z ∂(ν t)) = (∫ z, w 0 z ∂μ) + ∫ s in (0:ℝ)..t, ∫ z, G s z ∂(ν s) at hwid
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at htime
  simp only [w,V,sub_self,sub_zero] at hwid
  linarith

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

/-- For each separated stage and δ>0 the forward equation dominates the killed
regularised semigroup pairing up to the cutoff loss 3δ. -/
theorem forward_killed_estimate (I : Interaction) {t : ℝ≥0} (ht : 0 < (t:ℝ))
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N))
    (hν : IsForwardSol I t μ ν) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (n : ℕ) (hn : 1 ≤ n) (ψ : Config N → ℝ) (hψ : IsForwardTest I.geom N ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψD : ∀ z, ψ z ≠ 0 → z ∈ Kcl I N (1/(n:ℝ)) n)
    {η : Config N → ℝ} (hηL : ∃ L : ℝ≥0, LipschitzWith L η)
    (hη : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hηp : IsPeriodicConfig I.geom N η)
    (hηU : ∀ z ∉ Kop I N (1/(2*(n:ℝ))) ((n:ℝ)+1), η z = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℝ, 0 ≤ j ∧
      (∫ z, Pk I N (1/(8*(n:ℝ))) W j η ψ t z ∂μ) - 3*δ ≤ ∫ z, ψ z ∂(ν t) := by
  let ρ := 1/(8*(n:ℝ))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  letI : IsProbabilityMeasure (ν (t:ℝ)) := hν.isProbabilityMeasure _ ⟨ht.le,le_rfl⟩
  obtain ⟨B,hB⟩ := smoothTest_isC3b (show IsSmoothTest I.geom N ψ from ⟨hψ.1,hψ.2.2⟩)
  have hB0 := (abs_nonneg _).trans (hB.bound0 0)
  obtain ⟨Lψ,hψL⟩ := forwardTest_lipschitz I hψ
  have hψc := hψ.1.continuous
  obtain ⟨Lη,hηL'⟩ := hηL
  have hηc := hηL'.continuous
  obtain ⟨j0,hj0⟩ := Pk_small_off I ρ hρ W hW n hn η ψ B hηc hψc hψ0
    (fun z => (le_abs_self _).trans (hB.bound0 z)) hψD hη hηU t δ hδ
  let j := max j0 0
  have hj : 0 ≤ j := le_max_right _ _
  refine ⟨j,hj,?_⟩
  let U (a : ℝ) (z : Config N) := Pk I N ρ W j η ψ a.toNNReal z
  obtain ⟨hUψ,hUb,hUn,⟨Lu,hUl⟩,hUc⟩ :=
    Pk_props I hρ W hW j hj η ψ ⟨Lη,hηL'⟩ hη ⟨Lψ,hψL⟩ B hB.bound0 t
  have hU0 (a : ℝ) (z : Config N) : 0 ≤ U a z := hUn _ _ hψ0
  have hUp (a : ℝ) : IsPeriodicConfig I.geom N (U a) :=
    Pk_periodic I hρ W j η ψ hηp hψ.2.2.1 a.toNNReal
  have hUL (a : ℝ) (ha : a ∈ Icc (0:ℝ) (t:ℝ)) : LipschitzWith Lu (U a) := by
    apply hUl
    exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal a ha.1]; exact ha.2)
  have hUs (a : ℝ) (ha : a ∈ Icc (0:ℝ) (t:ℝ)) : Continuous (U a) := (hUL a ha).continuous
  have hOff (a : ℝ) (ha : a ∈ Icc (0:ℝ) (t:ℝ)) (z : Config N)
      (hz : z ∉ Kop I N (1/(4*(n:ℝ))) ((n:ℝ)+2)) : U a z ≤ δ :=
    hj0 j (le_max_left _ _) a.toNNReal
      (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ ha.1]; exact ha.2)) z hz
  have hweak : ∀ χ : Config N → ℝ, IsSmoothTest I.geom N χ →
      ∀ a ∈ Icc (0:ℝ) (t:ℝ),
      (∫ z in domainConfig I.geom N, U a z * χ z) - ∫ z in domainConfig I.geom N, ψ z * χ z =
        ∫ s in (0:ℝ)..a, ∫ z in domainConfig I.geom N, U s z * (genAdj I N ρ χ z-j*η z*χ z) := by
    intro χ hχ a ha
    have h := Pk_weak I hρ W hW j hj η ψ χ hηc.measurable
      ⟨1,fun z => by rw [abs_of_nonneg (hη z).1]; exact (hη z).2⟩ hηp
      hψc.measurable ⟨B,hB.bound0⟩ hψ0 hψ.2.2.2.1 hψ.2.2.1
      (forwardTest_integrable_domain I hψ) hχ a.toNNReal
    rw [Real.coe_toNNReal a ha.1] at h
    exact h
  obtain ⟨Lf,hLf⟩ := forceReg_lipschitz I (N := N) hρ
  obtain ⟨C,hC,hM⟩ := mollify_backward I hρ W j hj η ψ t ht.le hηc hη hηp
    U Lf Lu hLf ⟨B,fun a z => hUb a.toNNReal z⟩ hUp hUc hUL
    (fun z => by simpa [U] using hUψ z) hweak
  obtain ⟨φ,hφ,hφ0,hφ1,hφ2,hφb⟩ := exists_cutoff δ hδ
  have hUat0 : U 0 = ψ := funext fun z => by simpa [U] using hUψ z
  have hUatt : U (t:ℝ) = Pk I N ρ W j η ψ t := by funext z; simp [U]
  have hUi : Integrable (U (t:ℝ)) μ :=
    Integrable.of_bound (hUs _ ⟨ht.le,le_rfl⟩).aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hUb _ z)
  have hψi : Integrable ψ (ν t) :=
    Integrable.of_bound hψc.aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hB.bound0 _)
  have hK0 : 0 ≤ (Lψ:ℝ)+Lu+C*t := by positivity
  apply le_of_forall_pos_le_add
  intro a ha
  let ε := min (1/(32*(n:ℝ))) (a/(1+(Lψ:ℝ)+Lu+C*t))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεn : ε ≤ 1/(32*(n:ℝ)) := min_le_left _ _
  have hε' : ε < 1/2 := hεn.trans_lt (by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply (div_lt_iff₀ (by positivity : 0 < 32*(n:ℝ))).2
    linarith)
  have hεa : ((Lψ:ℝ)+Lu+C*t)*ε ≤ a := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+(Lψ:ℝ)+Lu+C*t)).mp
      (show ε ≤ a/(1+(Lψ:ℝ)+Lu+C*t) from min_le_right _ _)
    nlinarith [hε.le]
  obtain ⟨m,hm⟩ := exists_mollifier_config (N := N) hε
  obtain ⟨du,e,hsm,hder,hduc,hgen,heq,he⟩ := hM ε m hε hε' hm
  have htest := forward_mollified_estimate I ht μ ν hν n hn hj hε hεn hC hφ
    hφ0 hφ1 hφ2 hm hηc (fun z => (hη z).1) hUc hUs hUp hU0 hOff
    hsm hder hduc hgen heq he
  have hphiB (r : ℝ) (hr : r ∈ Icc (0:ℝ) (t:ℝ)) (z : Config N) :
      |φ (conv m (U r) z)| ≤ B+3*δ := by
    have hp0 := conv_config_ge_local hm (hUs r hr) z (b := 0) (fun _ _ => hU0 _ _)
    have hpB := conv_config_le_local hm (hUs r hr) z (b := B)
      (fun y _ => (le_abs_self _).trans (hUb r.toNNReal (z-y)))
    have h := hφb _ hp0
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hφi {r : ℝ} (hr : r ∈ Icc (0:ℝ) (t:ℝ)) {μa : Measure (Config N)}
      [IsProbabilityMeasure μa] : Integrable (fun z => φ (conv m (U r) z)) μa :=
    Integrable.of_bound (hφ.continuous.comp (hsm r hr).continuous).aestronglyMeasurable
      (B+3*δ) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hphiB r hr z)
  have hl (z : Config N) : φ (conv m (U 0) z) ≤ ψ z + Lψ*ε := by
    rw [hUat0]
    have h0 := conv_config_ge_local hm hψc z (b := 0) (fun _ _ => hψ0 _)
    exact (hφb _ h0).2.trans (by linarith [(abs_le.mp (conv_config_approx hm hψL z)).2])
  have hr (z : Config N) : U t z - Lu*ε - 3*δ ≤ φ (conv m (U t) z) := by
    have h0 := conv_config_ge_local hm (hUs _ ⟨ht.le,le_rfl⟩) z (b := 0) (fun _ _ => hU0 _ _)
    have h := (abs_le.mp (conv_config_approx hm (hUL _ ⟨ht.le,le_rfl⟩) z)).1
    linarith [(hφb _ h0).1]
  have hli := integral_mono (hφi (μa := ν t) ⟨le_rfl,ht.le⟩)
    (hψi.add (integrable_const (Lψ*ε))) hl
  have hri := integral_mono ((hUi.sub (integrable_const (Lu*ε))).sub (integrable_const (3*δ)))
    (hφi (μa := μ) ⟨ht.le,le_rfl⟩) hr
  simp only [Pi.add_apply,Pi.sub_apply] at hli hri
  rw [integral_add hψi (integrable_const _),integral_const] at hli
  have hUi1 : Integrable (fun z => U t z - Lu*ε) μ := hUi.sub (integrable_const _)
  rw [integral_sub hUi1 (integrable_const _),
    integral_sub hUi (integrable_const _),integral_const,integral_const] at hri
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hli hri
  rw [← hUatt]
  linarith
end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {N : ℕ}

/-- The exponential killing is one on all paths of the safe event. -/
theorem safeEvent_payoff_le (I : Interaction) (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0)
    (n : ℕ) (hn : 1 ≤ n) (j : ℝ) (hj : 0 ≤ j)
    (η ψ : Config N → ℝ) (hηc : Measurable η) (hη0 : ∀ z, 0 ≤ η z)
    (hηK : ∀ z ∈ Kcl I N (1/(n:ℝ)) n, η z = 0)
    (hψc : Continuous ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (B : ℝ) (hB : ∀ z, |ψ z| ≤ B) :
    (∫ p, (safeEvent I n t).indicator
      (fun p : FullPaths N => ψ (Phi I N (1/(8*(n:ℝ))) p.2 t p.1)) p
      ∂(μ.prod (Measure.pi fun _ : Fin N => W))) ≤
      ∫ z, Pk I N (1/(8*(n:ℝ))) W j η ψ t z ∂μ := by
  let ρ : ℝ := 1/(8*(n:ℝ))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  haveI := hW.isProbabilityMeasure
  let wLaw := Measure.pi fun _ : Fin N => W
  let π := μ.prod wLaw
  let g (p : FullPaths N) := ψ (Phi I N ρ p.2 t p.1)
  let a (p : FullPaths N) := ∫ s in (0:ℝ)..(t:ℝ), η (Phi I N ρ p.2 s.toNNReal p.1)
  let f (p : FullPaths N) := g p * Real.exp (-(j*a p))
  let k := (safeEvent I n t).indicator g
  have hm : Measurable f :=
    (Pk_weight_measurable I hρ j hηc hψc.measurable t).comp measurable_swap
  have hg : Measurable g := (hψc.comp ((Phi_continuous_initial_noise I hρ t).comp continuous_swap)).measurable
  have hk : Measurable k := hg.indicator (safeEvent_measurable I n hn t)
  have hB0 := (abs_nonneg _).trans (hB (0:Config N))
  have ha (p : FullPaths N) : 0 ≤ a p :=
    intervalIntegral.integral_nonneg t.2 (fun _ _ => hη0 _)
  have hfbound (p : FullPaths N) : ‖f p‖ ≤ B := by
    change ‖g p * Real.exp (-(j*a p))‖ ≤ B
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    have hh : Real.exp (-(j*a p)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hj (ha p)))
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by simpa [g] using hB (Phi I N ρ p.2 t p.1))
  have hi : Integrable f π := Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hfbound)
  have hik : Integrable k π := by
    apply Integrable.of_bound hk.aestronglyMeasurable B
    apply ae_of_all
    intro p
    by_cases hp : p ∈ safeEvent I n t
    · simpa [k,Set.indicator_of_mem hp,g,Real.norm_eq_abs] using hB (Phi I N ρ p.2 t p.1)
    · simp [k,Set.indicator_of_notMem hp,hB0]
  have hle (p : FullPaths N) : k p ≤ f p := by
    by_cases hp : p ∈ safeEvent I n t
    · have ha0 : a p = 0 := by
        change (∫ s in (0:ℝ)..(t:ℝ), η (Phi I N ρ p.2 s.toNNReal p.1)) = 0
        calc
          _ = ∫ _ : ℝ in (0:ℝ)..(t:ℝ), (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            have hs' : s ∈ Icc (0:ℝ) (t:ℝ) := by simpa only [Set.uIcc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)] using hs
            have hst : s.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hs'.1]; exact hs'.2)
            exact hηK _ (hp _ hst)
          _ = 0 := intervalIntegral.integral_zero
      simp [k,f,ha0,Set.indicator_of_mem hp]
    · simp only [k,Set.indicator_of_notMem hp,f]
      exact mul_nonneg (hψ0 _) (Real.exp_pos _).le
  have h := integral_mono hik hi hle
  change (∫ p, k p ∂π) ≤ ∫ z, Pk I N ρ W j η ψ t z ∂μ
  change (∫ p, k p ∂π) ≤ ∫ z, ∫ w, f (z,w) ∂wLaw ∂μ
  rw [← integral_prod f hi]
  exact h

/-- Periodic test integrals of the survivor law as indicators on the product path space. -/
theorem survLaw_integral (I : Interaction) (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0)
    (ψ : Config N → ℝ) (hψ : Continuous ψ) (hper : IsPeriodicConfig I.geom N ψ) :
    (∫ z, ψ z ∂(survLaw I μ W t)) =
      ∫ p, ({p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}).indicator
        (fun p => ψ (solAt I p.2 p.1 t)) p ∂(μ.prod (Measure.pi fun _ : Fin N => W)) := by
  let S := {p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}
  let π := μ.prod (Measure.pi fun _ : Fin N => W)
  let f (p : FullPaths N) := wrapConfig I.geom (solAt I p.2 p.1 t)
  have hfm : AEMeasurable f (π.restrict S) :=
    (wrapConfig_measurable I.geom).comp_aemeasurable (solAt_aemeasurable_surviving I μ W hW t)
  change (∫ z, ψ z ∂(Measure.map f (π.restrict S))) = ∫ p, S.indicator (fun p => ψ (solAt I p.2 p.1 t)) p ∂π
  rw [integral_map hfm hψ.measurable.aestronglyMeasurable,integral_indicator₀ (survival_nullMeasurable I μ W hW t)]
  apply integral_congr_ae
  exact ae_of_all _ fun p => periodic_wrapConfig hper _

/-- F9: the forward solution dominates every periodic nonnegative smooth supported test. -/
theorem forward_test_inequality (I : Interaction) (T : ℝ≥0) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T)
    (ψ : Config N → ℝ) (hψ : IsForwardTest I.geom N ψ) (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ z, ψ z ∂(survLaw I μ W t) ≤ ∫ z, ψ z ∂(ν t) := by
  haveI := hW.isProbabilityMeasure
  let wLaw := Measure.pi fun _ : Fin N => W
  let π := μ.prod wLaw
  let S := {p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}
  let f (p : FullPaths N) := S.indicator (fun p => ψ (solAt I p.2 p.1 t)) p
  have hψc := hψ.1.continuous
  obtain ⟨B,hB⟩ := smoothTest_isC3b (show IsSmoothTest I.geom N ψ from ⟨hψ.1,hψ.2.2⟩)
  have hB0 := (abs_nonneg _).trans (hB.bound0 0)
  rw [survLaw_integral I μ W hW t ψ hψc hψ.2.2.1]
  change (∫ p, f p ∂π) ≤ ∫ z, ψ z ∂(ν t)
  by_cases htz : t = 0
  · subst t
    change (∫ p, S.indicator (fun p => ψ (solAt I p.2 p.1 0)) p ∂π) ≤ _
    rw [NNReal.coe_zero,hν.initial]
    have hS := survival_nullMeasurable I μ W hW 0
    have hsol (p : FullPaths N) (hp : p ∈ S) : solAt I p.2 p.1 0 = p.1 := by
      have ht' : (0:ℝ≥0∞) < lifetime I p.2 p.1 := hp
      rw [solAt_eq_solOf I (t:=0) ht' le_rfl]
      exact (solOf_spec I ht').start
    have hf' : (∫ p, S.indicator (fun p => ψ (solAt I p.2 p.1 0)) p ∂π) =
        ∫ p, S.indicator (fun p => ψ p.1) p ∂π := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by by_cases hp : p ∈ S <;> simp [Set.indicator_of_mem, hp, hsol p]
    rw [hf']
    have hi : Integrable (fun p : FullPaths N => ψ p.1) π :=
      Integrable.of_bound (hψc.measurable.comp measurable_fst).aestronglyMeasurable B
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hB.bound0 _)
    have hik := hi.indicator₀ hS
    have hle := integral_mono hik hi (fun p => by
      by_cases hp : p ∈ S
      · exact le_of_eq (Set.indicator_of_mem hp _)
      · rw [Set.indicator_of_notMem hp]; exact hψ0 _)
    have he : (∫ p : FullPaths N, ψ p.1 ∂π) = ∫ z, ψ z ∂μ := by
      rw [integral_prod _ hi]
      simp
    exact hle.trans (le_of_eq he)
  · have ht0 : 0 < (t:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr htz)
    obtain ⟨n0,hn0,hψD⟩ := forwardTest_Kcl I hψ
    let h (n : ℕ) (p : FullPaths N) := (safeEvent I (n+1) t).indicator
      (fun p => ψ (Phi I N (1/(8*((n+1:ℕ):ℝ))) p.2 t p.1)) p
    have hn1 (n : ℕ) : 1 ≤ n+1 := Nat.succ_le_succ (Nat.zero_le n)
    have hh (n : ℕ) : AEStronglyMeasurable (h n) π := by
      have hp : 0 < (1/(8*((n+1:ℕ):ℝ))) := by positivity
      exact ((hψc.comp ((Phi_continuous_initial_noise I hp t).comp continuous_swap)).measurable.indicator
        (safeEvent_measurable I (n+1) (hn1 n) t)).aestronglyMeasurable
    have hb (n : ℕ) (p : FullPaths N) : ‖h n p‖ ≤ B := by
      by_cases hp : p ∈ safeEvent I (n+1) t
      · simpa [h, Set.indicator_of_mem hp, Real.norm_eq_abs] using hB.bound0 (Phi I N (1/(8*((n+1:ℕ):ℝ))) p.2 t p.1)
      · simp [h,Set.indicator_of_notMem hp,hB0]
    have hevent (p : FullPaths N) (h0 : ∀ i, p.2 i 0 = 0) : ∀ᶠ n : ℕ in atTop, h n p = f p := by
      by_cases hs : p ∈ S
      · have hs' : (t : ℝ≥0∞) < lifetime I p.2 p.1 := hs
        obtain ⟨m,hm⟩ := eventually_atTop.1 (eventually_safeEvent I t p h0 hs')
        filter_upwards [eventually_ge_atTop m] with n hn
        have hmem := hm (n+1) (hn.trans (Nat.le_succ n))
        simp only [h, f, Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
        rw [safeEvent_solAt I (n+1) (hn1 n) t p h0 hmem]
      · apply Eventually.of_forall
        intro n
        have hn : p ∉ safeEvent I (n+1) t := fun hp => hs ((safeEvent_iff I _ (hn1 n) t p h0).mp hp).1
        simp [h,f,Set.indicator_of_notMem hn,Set.indicator_of_notMem hs]
    have hlim := tendsto_integral_of_dominated_convergence (μ := π) (F := h) (f := f)
      (fun _ => B) hh (integrable_const _) (fun n => ae_of_all _ (hb n))
      (by filter_upwards [noise_zero_ae μ W hW] with p h0
          exact tendsto_const_nhds.congr' ((hevent p h0).mono fun _ h => h.symm))
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hn' : n0 ≤ n+1 := hn.trans (Nat.le_succ n)
    have hD (z : Config N) (hz : ψ z ≠ 0) : z ∈ Kcl I N (1/((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ) := by
      exact Kcl_mono I (one_div_le_one_div_of_le (by exact_mod_cast (Nat.zero_lt_of_lt hn0)) (by exact_mod_cast hn')) (by exact_mod_cast hn') (hψD z hz)
    obtain ⟨η,hηL,hη,hηp,hηK,hηU⟩ := exists_killing_rate I (N := N) (n+1) (hn1 n)
    obtain ⟨Lη,hηL'⟩ := hηL
    have htν := IsForwardSol.restrict_time hν ht
    apply le_of_forall_pos_le_add
    intro b hb'
    have hδ : 0 < b/3 := by positivity
    obtain ⟨j,hj,hjineq⟩ := forward_killed_estimate I ht0 μ ν htν W hW (n+1) (hn1 n)
      ψ hψ hψ0 hD ⟨Lη,hηL'⟩ hη hηp hηU hδ
    have hk := safeEvent_payoff_le I μ W hW t (n+1) (hn1 n) j hj η ψ
      hηL'.continuous.measurable (fun z => (hη z).1) hηK hψc hψ0 B hB.bound0
    change (∫ p, h n p ∂π) ≤ _
    linarith

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

variable {N : ℕ}

/-- A compact collision-free set is contained in a uniform closed safe set. -/
theorem compact_subset_Kcl (I : Interaction) {K : Set (Config N)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKc : K ⊆ collisionFree I.geom N) :
    ∃ d R : ℝ, 0 < d ∧ K ⊆ Kcl I N d R := by
  have hpair : ∀ i j : Fin N, ∃ e : ℝ, 0 < e ∧ ∀ z ∈ K, i ≠ j →
      e ≤ perDist I ((z i).1-(z j).1) := by
    intro i j
    by_cases hij : i=j
    · exact ⟨1,one_pos,fun _ _ h => (h hij).elim⟩
    · have hc : Continuous (fun z : Config N => perDist I ((z i).1-(z j).1)) :=
        (perDist_lipschitz I).continuous.comp ((continuous_fst.comp (continuous_apply i)).sub
          (continuous_fst.comp (continuous_apply j)))
      obtain ⟨z0,hz0,hmin⟩ := hK.exists_isMinOn hKne hc.continuousOn
      exact ⟨_,perDist_pos_of_not_mem I (hKc hz0 i j hij),fun z hz _ => isMinOn_iff.1 hmin z hz⟩
  choose e hepos he using hpair
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i j, x ≤ e i j :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (hepos i j)) fun x hx => hx.2.le
  obtain ⟨x,hx,hxp⟩ := (hev.and (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi (0:ℝ))).exists
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  refine ⟨x,R,hxp,fun z hz => ?_⟩
  have hRz := hR (mem_image_of_mem _ hz)
  exact ⟨fun i j hij => le_perDist_iff.mp ((hx i j).trans (he i j z hz hij)),
    fun i => ((norm_snd_le _).trans (norm_le_pi_norm _ i)).trans hRz,
    fun _ i => ((norm_fst_le _).trans (norm_le_pi_norm _ i)).trans hRz⟩

/-- Periodic saturation of a compact subset of the fundamental domain. -/
def periodSaturate (G : Geometry) (K : Set (Config N)) : Set (Config N) :=
  {z | ∃ y ∈ K, (∀ i, (z i).1-(y i).1 ∈ G.periods) ∧ (∀ i, (z i).2 = (y i).2)}

theorem subset_periodSaturate (G : Geometry) (K : Set (Config N)) : K ⊆ periodSaturate G K := by
  intro z hz
  exact ⟨z,hz,fun i => by simpa only [sub_self] using Geometry.zero_mem_periods G,fun _ => rfl⟩

theorem periodSaturate_closed (G : Geometry) {K : Set (Config N)} (hK : IsCompact K) :
    IsClosed (periodSaturate G K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let A : Set (Config N × K) := {q | (∀ i, (q.1 i).1-(q.2.1 i).1 ∈ G.periods) ∧
      (∀ i, (q.1 i).2 = (q.2.1 i).2)}
  have he : A =
      (⋂ i : Fin N, (fun q : Config N × K => (q.1 i).1-(q.2.1 i).1) ⁻¹' G.periods) ∩
      (⋂ i : Fin N, {q : Config N × K | (q.1 i).2 = (q.2.1 i).2}) := by ext q; simp [A]
  have hA : IsClosed A := by
    rw [he]
    have hc : Continuous (fun q : Config N × K => q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact (isClosed_iInter fun i => (isClosed_periods G).preimage
      (((continuous_fst.comp (continuous_apply i)).comp continuous_fst).sub
        ((continuous_fst.comp (continuous_apply i)).comp hc))).inter
      (isClosed_iInter fun i => isClosed_eq
        ((continuous_snd.comp (continuous_apply i)).comp continuous_fst)
        ((continuous_snd.comp (continuous_apply i)).comp hc))
  have he' : Prod.fst '' A = periodSaturate G K := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact ⟨y.1,y.2,hy⟩
    · rintro ⟨y,hy,hp,hv⟩
      exact ⟨(z,⟨y,hy⟩),⟨hp,hv⟩,rfl⟩
  rw [← he']
  exact isClosedMap_fst_of_compactSpace _ hA

theorem periodSaturate_shift (G : Geometry) (K : Set (Config N)) (z : Config N)
    (p : Fin N → Pos) (hp : ∀ i, p i ∈ G.periods)
    (hz : z ∈ periodSaturate G K) : (fun i => ((z i).1+p i,(z i).2)) ∈ periodSaturate G K := by
  obtain ⟨y,hy,hp',hv⟩ := hz
  refine ⟨y,hy,fun i => ?_,hv⟩
  change (z i).1+p i-(y i).1 ∈ G.periods
  have hneg : -p i ∈ G.periods := by
    simpa only [zero_sub] using Geometry.sub_mem_periods G (Geometry.zero_mem_periods G) (hp i)
  convert Geometry.sub_mem_periods G (hp' i) hneg using 1
  abel

theorem periodSaturate_subset_Kcl (I : Interaction) {K : Set (Config N)} {d R : ℝ}
    (hK : K ⊆ Kcl I N d R) : periodSaturate I.geom K ⊆ Kcl I N d R := by
  intro z hz
  obtain ⟨y,hy,hp,hv⟩ := hz
  have hh := Kcl_shift I (z:=y) hp (hK hy)
  have he : (fun i => ((y i).1+((z i).1-(y i).1),(y i).2)) = z := by
    ext i : 1
    apply Prod.ext
    · simp only; abel
    · exact (hv i).symm
  rwa [he] at hh

/-- Two representatives in the cell which differ by periods agree exactly. -/
theorem same_cell_of_period (G : Geometry) {z y : Config N}
    (hz : z ∈ domainConfig G N) (hy : y ∈ domainConfig G N)
    (hp : ∀ i, (z i).1-(y i).1 ∈ G.periods) (hv : ∀ i, (z i).2 = (y i).2) :
    z = y := by
  funext i
  apply Prod.ext
  · cases G with
    | whole => exact sub_eq_zero.mp (by simpa [Geometry.periods] using hp i)
    | torus =>
      have hjz := (hz i (mem_univ i)).1
      have hjy := (hy i (mem_univ i)).1
      change ∀ a : Fin 3, 0 ≤ (z i).1 a ∧ (z i).1 a < 1 at hjz
      change ∀ a : Fin 3, 0 ≤ (y i).1 a ∧ (y i).1 a < 1 at hjy
      ext a
      obtain ⟨k,hk⟩ := hp i a
      simp only [PiLp.sub_apply] at hk
      have hl : (-1:ℝ) < (k:ℝ) := by linarith [(hjz a).1,(hjy a).2]
      have hu : (k:ℝ) < 1 := by linarith [(hjy a).1,(hjz a).2]
      have hl' : (-1:ℤ) < k := by exact_mod_cast hl
      have hu' : k < 1 := by exact_mod_cast hu
      have hk0 : k = 0 := by omega
      rw [hk0,Int.cast_zero] at hk
      exact sub_eq_zero.mp hk
  · exact hv i

theorem periodSaturate_inter_domain (G : Geometry) {K : Set (Config N)}
    (hK : K ⊆ domainConfig G N) : periodSaturate G K ∩ domainConfig G N = K := by
  ext z
  constructor
  · rintro ⟨⟨y,hy,hp,hv⟩,hz⟩
    rwa [same_cell_of_period G hz (hK hy) hp hv]
  · intro hz
    exact ⟨subset_periodSaturate G K hz,hK hz⟩

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

variable {N : ℕ}

local instance (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure :=
  config_volume_isAddHaarMeasure N
local instance (N : ℕ) : IsLocallyFiniteMeasure (volume : Measure (Config N)) := by
  refine ⟨fun x => ⟨closedBall x 1,closedBall_mem_nhds _ zero_lt_one,?_⟩⟩
  exact (isCompact_closedBall x 1).measure_lt_top

/-- Smooth periodic approximations of the indicator of a closed periodically
saturated set with uniform safe support. -/
theorem forwardTest_approx_indicator (I : Interaction) {S : Set (Config N)}
    (hS : IsClosed S) (hSne : S.Nonempty)
    (hSp : ∀ z : Config N, ∀ p : Fin N → Pos, (∀ i, p i ∈ I.geom.periods) →
      z ∈ S → (fun i => ((z i).1+p i,(z i).2)) ∈ S)
    {d R : ℝ} (hd : 0 < d) (hSR : S ⊆ Kcl I N d R) :
    ∃ φ : ℕ → Config N → ℝ, (∀ m, IsForwardTest I.geom N (φ m)) ∧
      (∀ m z, 0 ≤ φ m z ∧ φ m z ≤ 1) ∧
      (∀ z, ∀ᶠ m in atTop, φ m z = S.indicator (fun _ => 1) z) := by
  let ε (m : ℕ) : ℝ := (d/12)/(m+1)
  have hε (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have hεd (m : ℕ) : ε m ≤ d/12 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
    nlinarith [show 0 ≤ (m:ℝ) by positivity]
  choose k hk using fun m : ℕ => exists_mollifier_config (N:=N) (hε m)
  let u (m : ℕ) (z : Config N) : ℝ := max 0 (min 1 (2-infDist z S / ε m))
  let φ (m : ℕ) := conv (k m) (u m)
  have hu (m : ℕ) : Continuous (u m) := by
    dsimp [u]
    exact continuous_const.max (continuous_const.min (continuous_const.sub
      ((lipschitz_infDist_pt S).continuous.div_const _)))
  have hub (m : ℕ) (z : Config N) : 0 ≤ u m z ∧ u m z ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hup (m : ℕ) : IsPeriodicConfig I.geom N (u m) := by
    have hSper := infDist_periodic I.geom S hSne hSp
    intro z i p hp
    have he := hSper z i p hp
    dsimp only at he ⊢
    simp only [u,he]
  have hsmooth (m : ℕ) : ContDiff ℝ (⊤:ℕ∞) (φ m) := by
    rw [show φ m = conv (k m) (u m) from rfl,conv_eq_mollifyConv]
    exact mollifyConv_contDiff (hu m).locallyIntegrable (mollifier_config_compact (hk m)) (hk m).1
  have hφb (m : ℕ) (z : Config N) : 0 ≤ φ m z ∧ φ m z ≤ 1 :=
    ⟨conv_config_ge_local (hk m) (hu m) z (fun _ _ => (hub _ _).1),
    conv_config_le_local (hk m) (hu m) z (fun _ _ => (hub _ _).2)⟩
  have hsupp (m : ℕ) (z : Config N) (hz : φ m z ≠ 0) : z ∈ Kcl I N (d/2) (R+d) := by
    have hsome : ∃ y : Config N, ‖y‖ < ε m ∧ 0 < u m (z-y) := by
      by_contra! h
      have hle := conv_config_le_local (hk m) (hu m) z h
      exact hz (le_antisymm hle (hφb m z).1)
    obtain ⟨y,hy,hyu⟩ := hsome
    have hdist : infDist (z-y) S < 2*ε m := by
      dsimp [u] at hyu
      have h := (lt_max_iff.mp hyu).resolve_left (lt_irrefl _)
      have h' := (lt_min_iff.mp h).2
      exact (div_lt_iff₀ (hε m)).mp (show infDist (z-y) S / ε m < 2 by linarith)
    obtain ⟨w,hw,hdistw⟩ := (infDist_lt_iff hSne).1 hdist
    have hzw : dist z w ≤ 3*ε m := by
      have hzy : dist z (z-y) = ‖y‖ := by rw [dist_eq_norm]; congr 1; abel
      linarith [dist_triangle z (z-y) w]
    have hK := Kcl_perturb I (hSR hw) hzw
    exact Kcl_mono I (by linarith [hεd m]) (by linarith [hεd m]) hK
  have htest (m : ℕ) : IsForwardTest I.geom N (φ m) := by
    refine ⟨hsmooth m,⟨d/2,by positivity,fun z hz => (hsupp m z hz).1⟩,
      conv_config_periodic (hup m),?_,?_⟩
    · refine ⟨R+d,fun z hz => ?_⟩
      obtain ⟨i,hi⟩ := hz
      by_contra hn
      exact not_lt_of_ge ((hsupp m z hn).2.1 i) hi
    · intro hG
      refine ⟨R+d,fun z hz => ?_⟩
      obtain ⟨i,hi⟩ := hz
      by_contra hn
      exact not_lt_of_ge ((hsupp m z hn).2.2 hG i) hi
  refine ⟨φ,htest,hφb,fun z => ?_⟩
  by_cases hz : z ∈ S
  · apply Eventually.of_forall
    intro m
    have hlow : 1 ≤ φ m z := by
      apply conv_config_ge_local (hk m) (hu m)
      intro y hy
      have hdist : infDist (z-y) S ≤ ‖y‖ := by
        change infDist (z-y) S ≤ ‖y‖
        simpa [dist_eq_norm] using infDist_le_dist_of_mem (x:=z-y) hz
      have he : infDist (z-y) S / ε m ≤ 1 := (div_le_iff₀ (hε m)).2 (by linarith)
      dsimp [u]
      exact le_trans (le_min le_rfl (by linarith)) (le_max_right _ _)
    rw [Set.indicator_of_mem hz]
    exact le_antisymm (hφb m z).2 hlow
  · have hzdist : 0 < infDist z S := (hS.notMem_iff_infDist_pos hSne).mp hz
    have heps : Tendsto ε atTop (𝓝 0) := by
      simpa [ε,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d/12)
    filter_upwards [heps.eventually (gt_mem_nhds (show 0 < infDist z S/3 by positivity))] with m hm
    have hzero : φ m z ≤ 0 := by
      apply conv_config_le_local (hk m) (hu m)
      intro y hy
      have hh := (lipschitz_infDist_pt S).dist_le_mul z (z-y)
      have hh' : infDist z S - infDist (z-y) S ≤ ‖y‖ := by
        simpa only [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,sub_sub_cancel] using
          (le_abs_self (infDist z S - infDist (z-y) S)).trans hh
      have ht : 2 ≤ infDist (z-y) S / ε m := (le_div_iff₀ (hε m)).2 (by linarith)
      dsimp [u]
      exact max_le le_rfl (le_trans (min_le_right _ _) (by linarith))
    rw [Set.indicator_of_notMem hz]
    exact le_antisymm hzero (hφb m z).1

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

variable {N : ℕ}

/-- Periodic supported smooth tests detect every compact set in the carried
collision-free domain, even when the measures charge the sides of a cell. -/
theorem compact_measure_le_of_forall_test (I : Interaction) (m n : Measure (Config N))
    [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hmD : m (domainConfig I.geom N)ᶜ = 0) (hnD : n (domainConfig I.geom N)ᶜ = 0)
    (h : ∀ ψ : Config N → ℝ, IsForwardTest I.geom N ψ → (∀ z, 0 ≤ ψ z) →
      ∫ z, ψ z ∂m ≤ ∫ z, ψ z ∂n)
    {K : Set (Config N)} (hK : IsCompact K) (hKD : K ⊆ domainConfig I.geom N)
    (hKO : K ⊆ collisionFree I.geom N) : m K ≤ n K := by
  by_cases hKne : K.Nonempty
  · let S := periodSaturate I.geom K
    have hSne : S.Nonempty := hKne.mono (subset_periodSaturate I.geom K)
    have hSc := periodSaturate_closed I.geom hK
    have hSp := periodSaturate_shift I.geom K
    have hSD : S ∩ domainConfig I.geom N = K := periodSaturate_inter_domain I.geom hKD
    obtain ⟨d,R,hd,hKR⟩ := compact_subset_Kcl I hK hKne hKO
    have hSR := periodSaturate_subset_Kcl I hKR
    obtain ⟨φ,hφ,hφb,hφlim⟩ := forwardTest_approx_indicator I hSc hSne hSp hd hSR
    have hlim (μ : Measure (Config N)) [IsFiniteMeasure μ] (hμD : μ (domainConfig I.geom N)ᶜ = 0) :
        Tendsto (fun k => ∫ z, φ k z ∂μ) atTop (𝓝 (μ.real K)) := by
      have hDae : ∀ᵐ z ∂μ, z ∈ domainConfig I.geom N := ae_iff.mpr hμD
      have hl := tendsto_integral_of_dominated_convergence (μ := μ) (F := φ)
        (f := K.indicator (fun _ => (1:ℝ))) (fun _ => 1)
        (fun k => (hφ k).1.continuous.aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hφb k z).1]; exact (hφb k z).2)
        (by
          filter_upwards [hDae] with z hz
          have he : S.indicator (fun _ => (1:ℝ)) z = K.indicator (fun _ => (1:ℝ)) z := by
            have hx : z ∈ S ↔ z ∈ K := by
              rw [← hSD]
              simp [hz]
            by_cases hzs : z ∈ S
            · simp [Set.indicator_of_mem hzs,Set.indicator_of_mem (hx.mp hzs)]
            · simp [Set.indicator_of_notMem hzs,Set.indicator_of_notMem (fun hk => hzs (hx.mpr hk))]
          exact tendsto_const_nhds.congr' ((hφlim z).mono fun k hk => (hk.trans he).symm))
      simpa only [← Pi.one_def,integral_indicator_one hK.measurableSet] using hl
    have hm := hlim m hmD
    have hn := hlim n hnD
    have hreal := le_of_tendsto_of_tendsto' hm hn (fun k => h (φ k) (hφ k) (fun z => (hφb k z).1))
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  · simp [Set.not_nonempty_iff_eq_empty.mp hKne]

/-- F10. From smooth test inequalities to domination of the restricted measure. -/
theorem measure_le_of_forall_test (I : Interaction) (m n : Measure (Config N))
    [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hmD : m (domainConfig I.geom N)ᶜ = 0) (hnD : n (domainConfig I.geom N)ᶜ = 0)
    (hm : m (collisionFree I.geom N)ᶜ = 0)
    (h : ∀ ψ : Config N → ℝ, IsForwardTest I.geom N ψ → (∀ z, 0 ≤ ψ z) →
      ∫ z, ψ z ∂m ≤ ∫ z, ψ z ∂n) :
    m ≤ n.restrict (collisionFree I.geom N) := by
  refine Measure.le_iff.2 fun A hA => ?_
  have hO : MeasurableSet (collisionFree I.geom N) := (isOpen_collisionFree I.geom N).measurableSet
  rw [Measure.restrict_apply hA]
  let U := A ∩ domainConfig I.geom N ∩ collisionFree I.geom N
  have hU : MeasurableSet U := (hA.inter (domainConfig_measurableSet I.geom)).inter hO
  have he : m A = m U := by
    apply measure_congr
    filter_upwards [show ∀ᵐ z ∂m, z ∈ domainConfig I.geom N from ae_iff.mpr hmD,
      show ∀ᵐ z ∂m, z ∈ collisionFree I.geom N from ae_iff.mpr hm] with z hzD hzO
    change (z ∈ A) ↔ (z ∈ U)
    simp [U,hzD,hzO]
  rw [he]
  by_contra! hh
  haveI : SigmaCompactSpace (Config N) := by infer_instance
  haveI : m.InnerRegular := by infer_instance
  obtain ⟨K,hKU,hK,hlt⟩ := hU.exists_lt_isCompact hh
  have hmK := compact_measure_le_of_forall_test I m n hmD hnD h hK
    (hKU.trans (inter_subset_left.trans inter_subset_right)) (hKU.trans inter_subset_right)
  exact not_lt_of_ge (hmK.trans (measure_mono (hKU.trans (inter_subset_inter inter_subset_left subset_rfl)))) hlt

/-- F11. The survival law is dominated by the forward solution restricted to the
collision-free domain. -/
theorem forward_dominate_from_parts (I : Interaction) (T : ℝ≥0) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T) :
    survLaw I μ W t ≤ (ν t).restrict (collisionFree I.geom N) := by
  haveI := hW.isProbabilityMeasure
  letI := hν.isProbabilityMeasure t ⟨by positivity,NNReal.coe_le_coe.mpr ht⟩
  haveI : IsFiniteMeasure (survLaw I μ W t) := by unfold survLaw; infer_instance
  obtain ⟨hD,hO⟩ := survLaw_carried I μ W hW t
  exact measure_le_of_forall_test I _ _ hD (hν.carried t ⟨by positivity,NNReal.coe_le_coe.mpr ht⟩) hO
    (fun ψ hψ hψ0 => forward_test_inequality I T μ ν hν W hW t ht ψ hψ hψ0)

/-- The ENDGAME E7 forward domination theorem. -/
theorem forward_dominate (I : Interaction) (T : ℝ≥0) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T) :
    survLaw I μ W t ≤ (ν t).restrict (collisionFree I.geom N) :=
  forward_dominate_from_parts I T μ ν hν W hW t ht

end VPFPChaos
