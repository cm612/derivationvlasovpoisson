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

theorem gb_exists_spec : ∃ G, TorusGreenSpec G := by
  classical
  refine ⟨gbNormalized,?_⟩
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

end ThermalChaos.GreenProofs
