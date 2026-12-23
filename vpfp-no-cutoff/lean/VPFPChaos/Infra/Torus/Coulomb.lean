module

public import VPFPChaos.Infra.Torus.FourierInverse

/-! The periodic Coulomb interaction on the three-dimensional unit torus. -/

@[expose] public section

namespace VPFPChaos.Torus

open CoulombCutoff InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal

/-- The Newton potential plus its smooth periodic correction, before
subtracting the mean. -/
noncomputable def basePotential (x : Pos) : ℝ := periodize localNewton x + correction x

/-- The normalized periodic Green potential. -/
noncomputable def potential (x : Pos) : ℝ :=
  basePotential x - ∫ y in Geometry.cell .torus, basePotential y

private theorem localNewton_supported (y : Pos) (hy : 1/4 < ‖y‖) :
    localNewton y = 0 := localNewton_zero hy.le

private theorem localSource_supported (y : Pos) (hy : 1/4 < ‖y‖) :
    localSource y = 0 := localSource_large hy

private theorem not_center {x : Pos} (hx : x ∉ Geometry.lattice) (m : latticeSub) :
    x-(m:Pos) ≠ 0 := fun he => hx ((sub_eq_zero.mp he).symm ▸ m.2)

theorem basePotential_contDiffAt {k : ℕ∞} {x : Pos} (hx : x ∉ Geometry.lattice) :
    ContDiffAt ℝ k basePotential x :=
  (periodize_contDiffAt _ localNewton_supported x (fun m => localNewton_contDiffAt (not_center hx m))).add
    correction_smooth.contDiffAt

theorem potential_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) potential Geometry.latticeᶜ := by
  intro x hx
  exact (basePotential_contDiffAt hx).sub contDiffAt_const |>.contDiffWithinAt

theorem potential_periodic (x y : Pos) (hy : y ∈ Geometry.lattice) : potential (x+y) = potential x := by
  simp only [potential,basePotential,periodize_periodic localNewton x y hy,correction_periodic x y hy]

theorem potential_laplacian {x : Pos} (hx : x ∉ Geometry.lattice) :
    Laplacian.laplacian potential x = 4*Real.pi := by
  have hB : ContDiffAt ℝ 2 basePotential x := basePotential_contDiffAt hx
  have hS : ContDiffAt ℝ 2 (periodize localNewton) x :=
    periodize_contDiffAt _ localNewton_supported x (fun m => localNewton_contDiffAt (not_center hx m))
  have hP : Laplacian.laplacian (periodize localNewton) x = periodize localSource x :=
    periodize_laplacian _ _ localNewton_supported localSource_supported x
      (fun m => localNewton_laplacian (not_center hx m))
  let C : Pos → ℝ := fun _ => ∫ y in Geometry.cell .torus, basePotential y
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
  let H := fun x => correction x - ∫ y in Geometry.cell .torus, basePotential y
  refine ⟨1/8,by norm_num,H,(correction_smooth.sub contDiff_const).contDiffOn,?_⟩
  intro x hx _
  have hx' : ‖x‖ < 1/8 := by simpa [Metric.mem_ball,dist_zero_right] using hx
  unfold potential H
  rw [show basePotential x = periodize localNewton x + correction x from rfl]
  rw [periodize_near_zero _ localNewton_supported (hx'.trans (by norm_num)),
    localNewton_near hx'.le]
  ring

theorem basePotential_integrableOn : IntegrableOn basePotential (Geometry.cell .torus) := by
  have hS : IntegrableOn (periodize localNewton) (Geometry.cell .torus) :=
    periodize_integrableOn _ localNewton_supported localNewton_integrable
  have hC : IntegrableOn correction (Geometry.cell .torus) :=
    ((correction_smooth (k := 0)).continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0:Pos) 2)).mono_set
      (fun x hx => by rw [Metric.mem_closedBall,dist_zero_right]; exact VPFPChaos.Hierarchy.cell_norm_le x hx)
  exact hS.add hC

theorem potential_integrableOn : IntegrableOn potential (Geometry.cell .torus) := by
  have h := integrableOn_const (C := ∫ y in Geometry.cell .torus, basePotential y)
    (by rw [unitCell_volume]; exact ENNReal.one_lt_top.ne)
  exact basePotential_integrableOn.sub h

theorem potential_mean : (∫ x in Geometry.cell .torus, potential x) = 0 := by
  have h := integrableOn_const (C := ∫ y in Geometry.cell .torus, basePotential y)
    (by rw [unitCell_volume]; exact ENNReal.one_lt_top.ne)
  unfold potential
  rw [integral_sub basePotential_integrableOn h,setIntegral_const,Measure.real,unitCell_volume]
  simp

/-- A torus Coulomb interaction exists for every positive strength and
noise level, and for either choice of sign. -/
theorem exists_torus_interaction (c σ ε : ℝ) (hc : 0 < c) (hσ : 0 < σ)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ I : Interaction, I.geom = .torus ∧ I.c = c ∧ I.σ = σ ∧ I.ε = ε := by
  let g := fun x => ε*c*potential x
  have hg : g = (ε*c) • potential := rfl
  refine ⟨{
    geom := .torus
    c := c
    σ := σ
    ε := ε
    g := g
    K := fun x => -gradient g x
    c_pos := hc
    σ_pos := hσ
    ε_eq := hε
    g_smooth := ?_
    g_whole := ?_
    g_periodic := ?_
    g_singular := ?_
    g_laplacian := ?_
    g_mean := ?_
    K_eq := ?_
  }, rfl, rfl, rfl, rfl⟩
  · exact contDiffOn_const.mul potential_contDiffOn
  · intro h
    cases h
  · intro _ x y hy
    simp only [g,potential_periodic x y hy]
  · intro _
    obtain ⟨r,hr,H,hH,hS⟩ := potential_singular
    refine ⟨r,hr,(fun x => ε*c*H x),contDiffOn_const.mul hH,?_⟩
    intro x hx hx0
    simp only [g,hS x hx hx0,div_eq_mul_inv,mul_add]
  · intro _ x hx
    have hD : ContDiffAt ℝ 2 potential x := (basePotential_contDiffAt hx).sub contDiffAt_const
    rw [hg,InnerProductSpace.laplacian_smul (ε*c) hD,potential_laplacian hx]
    change ε*c*(4*Real.pi) = _
    ring
  · intro _
    refine ⟨potential_integrableOn.const_mul (ε*c),?_⟩
    simp only [g,integral_const_mul,potential_mean,mul_zero]
  · intro _ _
    rfl

end VPFPChaos.Torus
