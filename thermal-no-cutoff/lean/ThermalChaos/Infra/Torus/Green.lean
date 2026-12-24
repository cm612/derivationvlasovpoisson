module
public import ThermalChaos.Infra.Torus.Newton
public import ThermalChaos.Infra.Torus.Unfold
public import ThermalChaos.Infra.Torus.Coulomb

/-! The periodic Green function: distributional identity and normalization. -/
@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set Filter
open scoped Topology ENNReal

theorem gb_lattice_closed : IsClosed lattice := by
  have h : lattice = ⋂ i : Fin 3, (fun y : Pos => y i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext y
    simp only [lattice,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_range]
    exact forall_congr' fun i => exists_congr fun n => eq_comm
  rw [h]
  exact isClosed_iInter fun i => Real.isClosed_range_intCast.preimage (by fun_prop)

theorem gb_ae_off_lattice : ∀ᵐ x : Pos ∂volume, x ∉ lattice :=
  (periods_countable .torus).ae_notMem volume

theorem gb_lap_periodic {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) (hp : Periodic φ) :
    Periodic (laplacian φ) := by
  intro x k hk
  rw [gb_laplacian_bridge hφ.contDiffAt,gb_laplacian_bridge hφ.contDiffAt]
  have e : (fun z => φ (z-(-k))) = φ := funext fun z => by rw [sub_neg_eq_add,hp z k hk]
  have hh := laplacian_translate φ x (-k)
  rw [e,sub_neg_eq_add] at hh
  exact hh.symm

theorem gb_cell_cont_integrable {f : Pos → ℝ} (hf : Continuous f) : IntegrableOn f cell :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:Pos) 2)).mono_set
    (fun x hx => by rw [Metric.mem_closedBall,dist_zero_right]; exact cell_norm_le x hx)

theorem gb_cell_mul_integrable {f g : Pos → ℝ} (hf : IntegrableOn f cell) (hg : Continuous g) :
    IntegrableOn (fun x => f x*g x) cell := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Pos) 2).exists_bound_of_continuousOn hg.continuousOn
  apply hf.mul_bdd hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem unitCell_measurable] with x hx
  exact hC x (by rw [Metric.mem_closedBall,dist_zero_right]; exact cell_norm_le x hx)

private noncomputable def gbTestCut (x : Pos) : ℝ := newtonCut (‖x‖/3)

private theorem gbTestCut_contDiff : ContDiff ℝ 2 gbTestCut := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0:Pos)‖ < (1:ℝ)/3 by norm_num)] with y hy
    exact newtonCut_one (by linarith)
  · exact newtonCut_contDiff.contDiffAt.comp x ((contDiffAt_id.norm ℝ hx).div_const 3)

private theorem gbTestCut_compact : HasCompactSupport gbTestCut := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Pos) 1) isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hn : gbTestCut x ≠ 0 := hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact hn (newtonCut_zero (by linarith))

private theorem gbTestCut_near {x : Pos} (hx : ‖x‖ ≤ 1/4) :
    gbTestCut =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖x‖ < (1:ℝ)/3 by linarith)] with y hy
  exact newtonCut_one (by linarith)

theorem gb_localNewton_distribution {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∫ x, localNewton x*laplacian φ x = -(4*Real.pi)*φ 0 + ∫ x, localSource x*φ x := by
  let ψ := fun x => gbTestCut x*φ x
  have hψ : ContDiff ℝ 2 ψ := gbTestCut_contDiff.mul hφ
  have hψc : HasCompactSupport ψ := gbTestCut_compact.mul_right
  have hnear (x : Pos) (hx : ‖x‖ ≤ 1/4) : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [gbTestCut_near hx] with y hy
    simp [ψ,hy]
  have hL (x : Pos) (hx : ‖x‖ ≤ 1/4) : laplacian ψ x = laplacian φ x := by
    rw [gb_laplacian_bridge hψ.contDiffAt,gb_laplacian_bridge hφ.contDiffAt]
    exact (InnerProductSpace.laplacian_congr_nhds (hnear x hx)).eq_of_nhds
  have heq : (∫ x, localNewton x*laplacian φ x) = ∫ x, localNewton x*laplacian ψ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ‖x‖ ≤ 1/4
    · rw [hL x hx]
    · simp [localNewton_zero (le_of_lt (lt_of_not_ge hx))]
  have hs : (∫ x, ψ x*localSource x) = ∫ x, localSource x*φ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ‖x‖ ≤ 1/4
    · rw [(hnear x hx).eq_of_nhds,mul_comm]
    · simp [localSource_large (lt_of_not_ge hx)]
  have h0 : ψ 0 = φ 0 := (hnear 0 (by norm_num)).eq_of_nhds
  have hi : Integrable (fun x => invRadius x*laplacian ψ x) := by
    apply (newton_integrable_test (newton_lap_continuous hψ) (newton_lap_support hψc)).mono'
    · exact (continuous_norm.measurable.inv.mul (newton_lap_continuous hψ).measurable).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ invRadius x from inv_nonneg.mpr (norm_nonneg x)),Real.norm_eq_abs]
  have hi' : Integrable (fun x => newtonExterior x*laplacian ψ x) :=
    (newtonExterior_contDiff.continuous.mul (newton_lap_continuous hψ)).integrable_of_hasCompactSupport
      (newton_lap_support hψc).mul_left
  have hE : (∫ x, newtonExterior x*laplacian ψ x) = -(∫ x, ψ x*localSource x) := by
    rw [newton_green_second newtonExterior_contDiff hψ hψc]
    simp only [gb_laplacian_bridge newtonExterior_contDiff.contDiffAt,newtonExterior_lap,mul_neg,integral_neg]
  rw [heq,show (fun x => localNewton x*laplacian ψ x) =
      fun x => invRadius x*laplacian ψ x-newtonExterior x*laplacian ψ x by funext x; unfold newtonExterior; ring,
    integral_sub hi hi',gb_inv_radius_distribution hψ hψc,hE,h0,hs]
  ring

/-- Set the Torus.potential to zero on the null lattice, as required by the spec. -/
noncomputable def gbNormalized : Pos → ℝ := by
  classical
  exact latticeᶜ.piecewise Torus.potential (fun _ => 0)

theorem gbNormalized_off {x : Pos} (hx : x ∉ lattice) : gbNormalized x = Torus.potential x := by
  classical
  exact piecewise_eq_of_mem latticeᶜ _ _ hx

theorem gbNormalized_on {x : Pos} (hx : x ∈ lattice) : gbNormalized x = 0 := by
  classical
  exact piecewise_eq_of_notMem latticeᶜ _ _ (by simpa using hx)

theorem gbNormalized_ae : gbNormalized =ᵐ[volume.restrict cell] Torus.potential := by
  filter_upwards [ae_restrict_of_ae gb_ae_off_lattice] with x hx
  exact gbNormalized_off hx

theorem gbNormalized_spec : TorusGreenSpec gbNormalized := by
  classical
  have hp : Periodic Torus.potential := potential_periodic
  have hmeas := gb_lattice_closed.measurableSet
  have hA := gbNormalized_ae
  have hR : ContDiff ℝ 2 (fun x => correction x - ∫ y in cell,basePotential y) :=
    correction_smooth.sub contDiff_const
  let R := fun x => correction x-∫ y in cell,basePotential y
  have hRp : Periodic R := fun x k hk => by simp [R,correction_periodic x k hk]
  refine ⟨potential_contDiffOn.continuousOn.measurable_piecewise continuousOn_const hmeas.compl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x k hk
    have hk' : x+k ∈ lattice ↔ x ∈ lattice := by
      constructor
      · intro h
        have := latticeSub.sub_mem (show x+k ∈ latticeSub from h) (show k ∈ latticeSub from hk)
        change x+k-k ∈ lattice at this
        simpa only [add_sub_cancel_right] using this
      · intro h
        exact latticeSub.add_mem (show x ∈ latticeSub from h) (show k ∈ latticeSub from hk)
    by_cases hx : x ∈ lattice
    · rw [gbNormalized_on (hk'.2 hx),gbNormalized_on hx]
    · rw [gbNormalized_off (fun hh => hx (hk'.1 hh)),gbNormalized_off hx,hp x k hk]
  · intro x hx
    exact gbNormalized_on hx
  · exact potential_contDiffOn.congr (fun x hx => gbNormalized_off hx)
  · exact potential_integrableOn.congr hA.symm
  · rw [integral_congr_ae hA,potential_mean]
  · intro φ hφ hpφ
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
    have hpc : Continuous (laplacian φ) := newton_lap_continuous hφ2
    have hpp := gb_lap_periodic hφ2 hpφ
    have hin : IntegrableOn (fun x => periodize localNewton x*laplacian φ x) cell :=
      gb_cell_mul_integrable (periodize_integrableOn _ (fun x hx => localNewton_zero hx.le) localNewton_integrable) hpc
    have hinR : IntegrableOn (fun x => R x*laplacian φ x) cell :=
      gb_cell_cont_integrable (hR.continuous.mul hpc)
    have hL (x : Pos) : laplacian R x = 4*Real.pi-periodize localSource x := by
      rw [gb_laplacian_bridge hR.contDiffAt]
      change Laplacian.laplacian (correction - (fun _ : Pos => ∫ y in cell,basePotential y)) x = _
      rw [(correction_smooth (k := 2)).contDiffAt.laplacian_sub contDiffAt_const,InnerProductSpace.laplacian_const,
        correction_laplacian]
      simp
    have hRφ : (∫ x in cell, R x*laplacian φ x) = ∫ x in cell, φ x*laplacian R x := by
      have hh := gb_periodic_green_second hR hφ2 hRp hpφ
      change (∫ x in cell, R x*laplacian φ x-φ x*laplacian R x) = 0 at hh
      have hi : IntegrableOn (fun x => φ x*laplacian R x) cell :=
        gb_cell_cont_integrable (hφ.continuous.mul (newton_lap_continuous hR))
      rw [integral_sub hinR hi] at hh
      exact sub_eq_zero.mp hh
    have hRφ' : (∫ x in cell, R x*laplacian φ x) =
        4*Real.pi*(∫ x in cell, φ x)-∫ x, localSource x*φ x := by
      rw [hRφ]
      simp_rw [hL,mul_sub]
      have hps : Continuous (periodize localSource) := continuous_iff_continuousAt.2
        (fun x => (periodize_contDiffAt _ (fun _ hx => localSource_large hx) x
          (fun _ => (localSource_contDiff (n := 0)).contDiffAt)).continuousAt)
      have hi1 : IntegrableOn (fun x => φ x*(4*Real.pi)) cell :=
        gb_cell_cont_integrable (hφ.continuous.mul continuous_const)
      have hi2 : IntegrableOn (fun x => φ x*periodize localSource x) cell :=
        gb_cell_cont_integrable (hφ.continuous.mul hps)
      rw [integral_sub hi1 hi2]
      rw [show (fun x => φ x*(4*Real.pi)) = fun x => 4*Real.pi*φ x by funext x; ring,
        integral_const_mul]
      congr 1
      rw [show (fun x => φ x*periodize localSource x) = fun x => per localSource x*φ x by
        funext x; rw [gbu_per_eq_periodize,mul_comm]]
      exact gb_per_unfold (fun _ hx => localSource_large hx) localSource_integrable hpφ hφ.continuous
    have hn : (∫ x in cell, periodize localNewton x*laplacian φ x) =
        -(4*Real.pi)*φ 0+∫ x, localSource x*φ x := by
      rw [show (fun x => periodize localNewton x*laplacian φ x) = fun x => per localNewton x*laplacian φ x by
        funext x; rw [gbu_per_eq_periodize],gb_per_unfold (fun _ hx => localNewton_zero hx.le) localNewton_integrable hpp hpc]
      exact gb_localNewton_distribution hφ2
    have he : (∫ x in cell, gbNormalized x*(-laplacian φ x)) =
        -(∫ x in cell, (periodize localNewton x+R x)*laplacian φ x) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hA] with x hx
      rw [hx]
      unfold Torus.potential R basePotential
      ring
    rw [he,show (fun x => (periodize localNewton x+R x)*laplacian φ x) =
      fun x => periodize localNewton x*laplacian φ x+R x*laplacian φ x by funext x; ring,
      integral_add hin hinR,hn,hRφ']
    ring
  · refine ⟨1/8,by norm_num,by norm_num,R,correction_smooth.sub contDiff_const,?_⟩
    intro x hx hx'
    have hn : x ∉ lattice := fun h => by
      have hh := lattice_norm_ge x h (norm_pos_iff.mp hx)
      linarith
    rw [gbNormalized_off hn]
    unfold Torus.potential R basePotential
    rw [periodize_near_zero _ (fun x h => localNewton_zero h.le) (hx'.trans (by norm_num)),
      localNewton_near hx'.le]
    unfold invRadius
    ring


theorem gb_exists_spec : ∃ G, TorusGreenSpec G := ⟨gbNormalized,gbNormalized_spec⟩

theorem gb_lattice_add_iff (x k : Pos) (hk : k ∈ lattice) :
    x+k ∈ lattice ↔ x ∈ lattice := by
  constructor
  · intro h
    have hh := latticeSub.sub_mem (show x+k ∈ latticeSub from h) (show k ∈ latticeSub from hk)
    change x+k-k ∈ lattice at hh
    simpa only [add_sub_cancel_right] using hh
  · intro h
    exact latticeSub.add_mem (show x ∈ latticeSub from h) (show k ∈ latticeSub from hk)

/-- A continuous periodic nonnegative function of zero cell integral vanishes
everywhere. Transfer to the centered coordinate cube and use positivity on open
balls, then continuity at the faces. -/
theorem gb_periodic_nonneg_zero {F : Pos → ℝ} (hF : Continuous F) (hpF : Periodic F)
    (hn : ∀ x, 0 ≤ F x) (hint : ∫ x in cell,F x = 0) : ∀ x, F x = 0 := by
  have hcent : ∫ x in centeredCell, F x = 0 := by
    rw [← unitCell_fundamental.setIntegral_eq centeredCell_fundamental (f := F)
      (fun k x => by change F ((k:Pos)+x) = F x; rw [add_comm]; exact hpF x k k.2)]
    exact hint
  let G := fun y : Fin 3 → ℝ => F (Oddness.T y)
  have hGc : Continuous G := hF.comp Oddness.T.continuous
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).symm _
  have htr := hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding F centeredCell
  have hset : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' centeredCell =
      univ.pi (fun _ : Fin 3 => Ico (-(1/2:ℝ)) (1/2)) := by ext x; simp [centeredCell]
  rw [hset] at htr
  have hae : univ.pi (fun _ : Fin 3 => Ico (-(1/2:ℝ)) (1/2)) =ᵐ[volume] Icc Oddness.cubeA Oddness.cubeB :=
    Measure.univ_pi_Ico_ae_eq_Icc
  rw [setIntegral_congr_set hae,hcent] at htr
  have hzero : ∫ y in Icc Oddness.cubeA Oddness.cubeB, G y = 0 := htr
  have hop : EqOn G (fun _ => 0) (univ.pi (fun i : Fin 3 => Ioo (Oddness.cubeA i) (Oddness.cubeB i))) :=
    fun y hy => Oddness.Gsq_zero_of_int hGc (fun z => hn _) hzero hy
  have hcl := hop.closure hGc continuous_const
  rw [closure_pi_set] at hcl
  have hb : ∀ y ∈ Icc Oddness.cubeA Oddness.cubeB, G y = 0 := by
    intro y hy
    apply hcl
    intro i _
    change y i ∈ closure (Ioo (Oddness.cubeA i) (Oddness.cubeB i))
    rw [closure_Ioo (by norm_num [Oddness.cubeA,Oddness.cubeB])]
    exact ⟨hy.1 i,hy.2 i⟩
  intro x
  let y : Fin 3 → ℝ := fun i => x i
  let k : Fin 3 → ℝ := fun i => ⌊y i+1/2⌋
  have hk : Oddness.T k ∈ lattice := by intro i; exact ⟨⌊y i+1/2⌋,rfl⟩
  have hy : y-k ∈ Icc Oddness.cubeA Oddness.cubeB := by
    constructor
    · intro i
      change -(1/2:ℝ) ≤ y i - (⌊y i+1/2⌋:ℝ)
      linarith [Int.floor_le (y i+1/2)]
    · intro i
      change y i-(⌊y i+1/2⌋:ℝ) ≤ 1/2
      linarith [Int.lt_floor_add_one (y i+1/2)]
  have hTk : Oddness.T (y-k)+Oddness.T k = x := by
    rw [← map_add,sub_add_cancel]
    ext i
    rfl
  rw [← hTk,hpF _ _ hk]
  exact hb _ hy

theorem gb_lap_smooth {F : Pos → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (laplacian F) := by
  unfold laplacian
  apply ContDiff.sum
  intro i _
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := (contDiff_infty_iff_fderiv.mp hF).2
  have hDi : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ F x (EuclideanSpace.single i 1)) :=
    hD.clm_apply contDiff_const
  exact (contDiff_infty_iff_fderiv.mp hDi).2.clm_apply contDiff_const

theorem gb_periodic_harmonic_const {F : Pos → ℝ} (hF : ContDiff ℝ 2 F) (hpF : Periodic F)
    (hL : ∀ x, laplacian F x = 0) (x y : Pos) : F x = F y := by
  let U := F ∘ Oddness.T
  have hu : ContDiff ℝ 2 U := hF.comp Oddness.T.contDiff
  have hp : ∀ z (m : Fin 3 → ℝ), (∀ i, ∃ n : ℤ, m i = n) → U (z+m) = U z := by
    intro z m hm
    change F (Oddness.T (z+m)) = F (Oddness.T z)
    rw [map_add]
    exact hpF _ _ (show Oddness.T m ∈ lattice from hm)
  have hl : ∀ z ∉ (∅ : Set (Fin 3 → ℝ)),
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) z (Pi.single i 1) (Pi.single i 1) = 0 := by
    intro z _
    rw [Oddness.lapV_eq F hF,← gb_laplacian_bridge hF.contDiffAt]
    exact hL _
  exact Oddness.const_of_periodic_lap hu hp ∅ countable_empty hl (fun i => x i) (fun i => y i)

theorem gb_spec_unique {G₁ G₂ : Pos → ℝ} (h₁ : TorusGreenSpec G₁) (h₂ : TorusGreenSpec G₂) :
    G₁ = G₂ := by
  classical
  obtain ⟨r₁,hr₁,hr₁',a,ha,hea⟩ := h₁.singular
  obtain ⟨r₂,hr₂,hr₂',b,hb,heb⟩ := h₂.singular
  let H : Pos → ℝ := fun x => if x ∈ lattice then a 0-b 0 else G₁ x-G₂ x
  have hnear (k : Pos) (hk : k ∈ lattice) : H =ᶠ[𝓝 k] fun x => a (x-k)-b (x-k) := by
    filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (show ‖k-k‖ < min r₁ r₂ by simpa using lt_min hr₁ hr₂)] with x hx
    change ‖x-k‖ < min r₁ r₂ at hx
    by_cases he : x = k
    · subst x
      simp [H,hk]
    · have hv : 0 < ‖x-k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hx₁ := hx.trans_le (min_le_left _ _)
      have hx₂ := hx.trans_le (min_le_right _ _)
      have hn : x ∉ lattice := by
        intro hh
        have hsub : x-k ∈ latticeSub := latticeSub.sub_mem hh hk
        have hbig := lattice_norm_ge (x-k) hsub (sub_ne_zero.mpr he)
        linarith
      have hG₁ := h₁.periodic (x-k) k hk
      have hG₂ := h₂.periodic (x-k) k hk
      rw [sub_add_cancel] at hG₁ hG₂
      simp only [H,hn,if_false,hG₁,hG₂,hea _ hv hx₁,heb _ hv hx₂]
      ring
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ lattice
    · exact (((ha.comp (contDiff_id.sub contDiff_const)).sub
          (hb.comp (contDiff_id.sub contDiff_const))).contDiffAt).congr_of_eventuallyEq (hnear x hx)
    · have hcd := (h₁.smooth.contDiffAt (gb_lattice_closed.isOpen_compl.mem_nhds hx)).sub
          (h₂.smooth.contDiffAt (gb_lattice_closed.isOpen_compl.mem_nhds hx))
      apply hcd.congr_of_eventuallyEq
      filter_upwards [gb_lattice_closed.isOpen_compl.mem_nhds hx] with y hy
      simp [H,show y ∉ lattice from hy]
  have hpH : Periodic H := by
    intro x k hk
    simp only [H,gb_lattice_add_iff x k hk,h₁.periodic x k hk,h₂.periodic x k hk]
  have hHae : H =ᵐ[volume.restrict cell] fun x => G₁ x-G₂ x := by
    filter_upwards [ae_restrict_of_ae gb_ae_off_lattice] with x hx
    simp [H,hx]
  have hmean : ∫ x in cell,H x = 0 := by
    rw [integral_congr_ae hHae,integral_sub h₁.integrable_cell h₂.integrable_cell,h₁.zero_mean,h₂.zero_mean,sub_zero]
  have hdist (φ : Pos → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hpφ : Periodic φ) :
      ∫ x in cell,H x*(-laplacian φ x) = 0 := by
    have hEq : (fun x => H x*(-laplacian φ x)) =ᵐ[volume.restrict cell]
        fun x => G₁ x*(-laplacian φ x)-G₂ x*(-laplacian φ x) := by
      filter_upwards [hHae] with x hx
      rw [hx]
      ring
    have hpc := (newton_lap_continuous (hφ.of_le (by norm_num))).neg
    have hi1 : IntegrableOn (fun x => G₁ x*(-laplacian φ x)) cell :=
      gb_cell_mul_integrable h₁.integrable_cell hpc
    have hi2 : IntegrableOn (fun x => G₂ x*(-laplacian φ x)) cell :=
      gb_cell_mul_integrable h₂.integrable_cell hpc
    rw [integral_congr_ae hEq,integral_sub hi1 hi2,h₁.distribution φ hφ hpφ,
      h₂.distribution φ hφ hpφ,sub_self]
  have hH2 : ContDiff ℝ 2 H := hH.of_le (by norm_num)
  have hL := gb_lap_smooth hH
  have hLp := gb_lap_periodic hH2 hpH
  have hd := hdist (laplacian H) hL hLp
  have hh := gb_periodic_green_second hH2 (hL.of_le (by norm_num)) hpH hLp
  have hi1 : IntegrableOn (fun x => H x*laplacian (laplacian H) x) cell := gb_cell_cont_integrable (hH.continuous.mul (newton_lap_continuous (hL.of_le (by norm_num))))
  have hi2 : IntegrableOn (fun x => laplacian H x*laplacian H x) cell := gb_cell_cont_integrable (hL.continuous.mul hL.continuous)
  rw [show (fun x => H x*(-laplacian (laplacian H) x)) =
      fun x => -(H x*laplacian (laplacian H) x) by funext x; ring,integral_neg,neg_eq_zero] at hd
  rw [integral_sub hi1 hi2,hd,zero_sub,neg_eq_zero] at hh
  have hz := gb_periodic_nonneg_zero (hL.continuous.mul hL.continuous)
    (fun x k hk => by change laplacian H (x+k)*laplacian H (x+k) = laplacian H x*laplacian H x; rw [hLp x k hk]) (fun x => mul_self_nonneg _) hh
  have hzero (x : Pos) : laplacian H x = 0 := mul_self_eq_zero.mp (hz x)
  have hconst (x : Pos) : H x = H 0 := gb_periodic_harmonic_const hH2 hpH hzero x 0
  have hHzero : H 0 = 0 := by
    rw [show H = fun _ => H 0 from funext hconst,setIntegral_const,Measure.real,unitCell_volume] at hmean
    simpa using hmean
  funext x
  by_cases hx : x ∈ lattice
  · rw [h₁.diagonal x hx,h₂.diagonal x hx]
  · have h := (hconst x).trans hHzero
    exact sub_eq_zero.mp (by simpa [H,hx] using h)



private def gbNegCell : Set Pos := {x | ∀ i, x i ∈ Ioc (-1:ℝ) 0}

private theorem gbNegCell_fundamental : IsAddFundamentalDomain latticeSub gbNegCell volume :=
  box_isAddFundamentalDomain _ (fun _ => measurableSet_Ioc)
    (fun _ t => exists_unique_shift_Ioc (-1) 0 t (by norm_num))

private theorem gb_neg_preimage : (fun x : Pos => -x) ⁻¹' gbNegCell = cell := by
  ext x
  simp only [mem_preimage,gbNegCell,cell,mem_setOf_eq,PiLp.neg_apply,mem_Ioc,mem_Ico]
  exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem gb_neg_periodic {F : Pos → ℝ} (hF : Periodic F) : Periodic (fun x => F (-x)) := by
  intro x k hk
  change F (-(x+k)) = F (-x)
  rw [neg_add]
  exact hF _ _ (latticeSub.neg_mem hk)

theorem gb_cell_reflect {F : Pos → ℝ} (hp : Periodic F) :
    ∫ x in cell,F (-x) = ∫ x in cell,F x := by
  have hh := (Measure.measurePreserving_neg (volume : Measure Pos)).setIntegral_preimage_emb
    (Homeomorph.neg Pos).measurableEmbedding F gbNegCell
  change (∫ x in (fun x : Pos => -x) ⁻¹' gbNegCell, F (-x)) = ∫ x in gbNegCell,F x at hh
  rw [gb_neg_preimage] at hh
  exact hh.trans (gbNegCell_fundamental.setIntegral_eq unitCell_fundamental
    (fun k x => by change F ((k:Pos)+x) = F x; rw [add_comm]; exact hp x k k.2))

theorem gb_cell_reflect_integrable {F : Pos → ℝ} (hp : Periodic F) (hi : IntegrableOn F cell) :
    IntegrableOn (fun x => F (-x)) cell := by
  have h := (unitCell_fundamental.integrableOn_iff gbNegCell_fundamental
    (fun k x => by change F ((k:Pos)+x) = F x; rw [add_comm]; exact hp x k k.2)).mp hi
  have hh := ((Measure.measurePreserving_neg (volume : Measure Pos)).integrableOn_comp_preimage
    (Homeomorph.neg Pos).measurableEmbedding).mpr h
  change IntegrableOn (fun x => F (-x)) ((fun x : Pos => -x) ⁻¹' gbNegCell) at hh
  rw [gb_neg_preimage] at hh
  exact hh

theorem gb_lap_neg {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Pos) :
    laplacian (fun x => φ (-x)) x = laplacian φ (-x) := by
  have hψ : ContDiff ℝ 2 (fun x => φ (-x)) := hφ.comp contDiff_id.neg
  rw [gb_laplacian_bridge hψ.contDiffAt,gb_laplacian_bridge hφ.contDiffAt]
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h := iteratedFDeriv_comp_const_smul (-1:ℝ) hφ
  simp only [neg_one_smul,even_two.neg_pow,one_pow,one_smul] at h
  rw [h]

theorem gb_spec_neg {G : Pos → ℝ} (h : TorusGreenSpec G) : TorusGreenSpec (fun x => G (-x)) := by
  refine ⟨h.measurable.comp measurable_neg,gb_neg_periodic h.periodic,?_,?_,
    gb_cell_reflect_integrable h.periodic h.integrable_cell,?_,?_,?_⟩
  · intro x hx
    exact h.diagonal _ (latticeSub.neg_mem hx)
  · exact h.smooth.comp contDiff_id.neg.contDiffOn (fun x hx hn => by
      have hh : -(-x) ∈ lattice := latticeSub.neg_mem (show -x ∈ latticeSub from hn)
      exact hx (by simpa using hh))
  · rw [gb_cell_reflect h.periodic,h.zero_mean]
  · intro φ hφ hp
    let ψ := fun x => φ (-x)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp contDiff_id.neg
    have hpψ : Periodic ψ := gb_neg_periodic hp
    have hL (x : Pos) : laplacian ψ (-x) = laplacian φ x := by
      rw [gb_lap_neg (hφ.of_le (by norm_num)),neg_neg]
    have hper : Periodic (fun x => G x*(-laplacian ψ x)) := by
      intro x k hk
      change G (x+k)*(-laplacian ψ (x+k)) = G x*(-laplacian ψ x)
      rw [h.periodic x k hk,gb_lap_periodic (hψ.of_le (by norm_num)) hpψ x k hk]
    have he : (∫ x in cell,G (-x)*(-laplacian φ x)) =
        ∫ x in cell,G (-x)*(-laplacian ψ (-x)) := by
      congr 1
      funext x
      rw [hL]
    rw [he,gb_cell_reflect hper,h.distribution ψ hψ hpψ]
    change 4*Real.pi*(φ (-0)-(∫ x in cell,φ (-x))) = _
    rw [neg_zero,gb_cell_reflect hp]
  · obtain ⟨r,hr,hr',a,ha,he⟩ := h.singular
    refine ⟨r,hr,hr',fun x => a (-x),ha.comp contDiff_id.neg,?_⟩
    intro x hx hx'
    simpa only [norm_neg,invRadius] using he (-x) (by simpa using hx) (by simpa using hx')



theorem gb_torusGreen_exists_unique : ∃! G, TorusGreenSpec G := by
  obtain ⟨G,hG⟩ := gb_exists_spec
  exact ⟨G,hG,fun G' hG' => gb_spec_unique hG' hG⟩

theorem gb_torusGreen_spec : TorusGreenSpec torusGreen := by
  unfold torusGreen
  rw [dif_pos gb_exists_spec]
  exact Classical.choose_spec gb_exists_spec

theorem gb_torusGreen_facts : TorusGreenSpec torusGreen ∧ (∀ x, torusGreen (-x) = torusGreen x) :=
  ⟨gb_torusGreen_spec,congrFun (gb_spec_unique (gb_spec_neg gb_torusGreen_spec) gb_torusGreen_spec)⟩

theorem gb_torusGreen_eq : torusGreen = gbNormalized := by
  exact gb_spec_unique gb_torusGreen_spec gbNormalized_spec

theorem gb_torusGreen_poisson_off (x : Pos) (hx : x ∉ lattice) :
    laplacian torusGreen x = 4*Real.pi := by
  rw [gb_laplacian_bridge ((gb_torusGreen_spec.smooth.contDiffAt
    (gb_lattice_closed.isOpen_compl.mem_nhds hx)).of_le (by norm_num))]
  have he : torusGreen =ᶠ[𝓝 x] Torus.potential := by
    filter_upwards [gb_lattice_closed.isOpen_compl.mem_nhds hx] with y hy
    rw [gb_torusGreen_eq,gbNormalized_off hy]
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,potential_laplacian hx]

end ThermalChaos.GreenProofs
