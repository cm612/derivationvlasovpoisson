module

public import ThermalChaos.Infra.Torus.FourierInverse

/-! The periodic Coulomb interaction on the three-dimensional unit torus.

Provenance (Part E copy): from Part C `VPFPChaos/Infra/Torus/Coulomb.lean` (read-only source); namespace `VPFPChaos.Torus` changed to `ThermalChaos.Torus`, Part C imports replaced by the Part E prelude and geometry. Declarations: basePotential, potential, localNewton_supported, localSource_supported, not_center, basePotential_contDiffAt, potential_contDiffOn, potential_periodic, potential_laplacian, potential_singular, basePotential_integrableOn, potential_integrableOn, potential_mean.
-/

@[expose] public section

namespace ThermalChaos.Torus

open CoulombCutoff InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal

/-- The Newton potential plus its smooth periodic correction, before
subtracting the mean. -/
noncomputable def basePotential (x : Pos) : ℝ := periodize localNewton x + correction x

/-- The normalized periodic Green potential. -/
noncomputable def potential (x : Pos) : ℝ :=
  basePotential x - ∫ y in cell, basePotential y

private theorem localNewton_supported (y : Pos) (hy : 1/4 < ‖y‖) :
    localNewton y = 0 := localNewton_zero hy.le

private theorem localSource_supported (y : Pos) (hy : 1/4 < ‖y‖) :
    localSource y = 0 := localSource_large hy

private theorem not_center {x : Pos} (hx : x ∉ lattice) (m : latticeSub) :
    x-(m:Pos) ≠ 0 := fun he => hx ((sub_eq_zero.mp he).symm ▸ m.2)

theorem basePotential_contDiffAt {k : ℕ∞} {x : Pos} (hx : x ∉ lattice) :
    ContDiffAt ℝ k basePotential x :=
  (periodize_contDiffAt _ localNewton_supported x (fun m => localNewton_contDiffAt (not_center hx m))).add
    correction_smooth.contDiffAt

theorem potential_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) potential latticeᶜ := by
  intro x hx
  exact (basePotential_contDiffAt hx).sub contDiffAt_const |>.contDiffWithinAt

theorem potential_periodic (x y : Pos) (hy : y ∈ lattice) : potential (x+y) = potential x := by
  simp only [potential,basePotential,periodize_periodic localNewton x y hy,correction_periodic x y hy]

theorem potential_laplacian {x : Pos} (hx : x ∉ lattice) :
    Laplacian.laplacian potential x = 4*Real.pi := by
  have hB : ContDiffAt ℝ 2 basePotential x := basePotential_contDiffAt hx
  have hS : ContDiffAt ℝ 2 (periodize localNewton) x :=
    periodize_contDiffAt _ localNewton_supported x (fun m => localNewton_contDiffAt (not_center hx m))
  have hP : Laplacian.laplacian (periodize localNewton) x = periodize localSource x :=
    periodize_laplacian _ _ localNewton_supported localSource_supported x
      (fun m => localNewton_laplacian (not_center hx m))
  let C : Pos → ℝ := fun _ => ∫ y in cell, basePotential y
  have hC : ContDiffAt ℝ 2 C x := contDiffAt_const
  have he : potential = basePotential - C := rfl
  have hC0 : Laplacian.laplacian C x = 0 := by
    unfold C
    rw [InnerProductSpace.laplacian_const]
    rfl
  rw [he,hB.laplacian_sub hC,hC0,sub_zero]
  have hB' : basePotential = periodize localNewton + correction := rfl
  rw [hB',hS.laplacian_add (correction_smooth (k := 2)).contDiffAt,hP,correction_laplacian]
  ring

theorem potential_singular :
    ∃ r > 0, ∃ h : Pos → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball 0 r, x ≠ 0 → potential x = ‖x‖⁻¹+h x := by
  let H := fun x => correction x - ∫ y in cell, basePotential y
  refine ⟨1/8,by norm_num,H,(correction_smooth.sub contDiff_const).contDiffOn,?_⟩
  intro x hx _
  have hx' : ‖x‖ < 1/8 := by simpa [Metric.mem_ball,dist_zero_right] using hx
  unfold potential H
  rw [show basePotential x = periodize localNewton x + correction x from rfl]
  rw [periodize_near_zero _ localNewton_supported (hx'.trans (by norm_num)),
    localNewton_near hx'.le]
  ring

theorem basePotential_integrableOn : IntegrableOn basePotential (cell) := by
  have hS : IntegrableOn (periodize localNewton) (cell) :=
    periodize_integrableOn _ localNewton_supported localNewton_integrable
  have hC : IntegrableOn correction (cell) :=
    ((correction_smooth (k := 0)).continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0:Pos) 2)).mono_set
      (fun x hx => by rw [Metric.mem_closedBall,dist_zero_right]; exact ThermalChaos.cell_norm_le x hx)
  exact hS.add hC

theorem potential_integrableOn : IntegrableOn potential (cell) := by
  have h := integrableOn_const (C := ∫ y in cell, basePotential y)
    (by rw [unitCell_volume]; exact ENNReal.one_lt_top.ne)
  exact basePotential_integrableOn.sub h

theorem potential_mean : (∫ x in cell, potential x) = 0 := by
  have h := integrableOn_const (C := ∫ y in cell, basePotential y)
    (by rw [unitCell_volume]; exact ENNReal.one_lt_top.ne)
  unfold potential
  rw [integral_sub basePotential_integrableOn h,setIntegral_const,Measure.real,unitCell_volume]
  simp

end ThermalChaos.Torus
