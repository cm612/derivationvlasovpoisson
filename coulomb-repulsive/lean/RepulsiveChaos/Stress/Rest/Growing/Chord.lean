module

public import RepulsiveChaos.Stress.Rest.Growing.Defs

/-! # Growing work: interpolation along the chord (blueprint `G3`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- The chord parameter `u ↦ (1-u) y + u x` has derivative `x - y`. -/
theorem chord_hasDerivAt_aux {d : ℕ} (x y : Space d) (u : ℝ) :
    HasDerivAt (fun u : ℝ => chord u x y) (x - y) u := by
  unfold chord
  have h1 : HasDerivAt (fun u : ℝ => (1 - u) • y) ((0 - 1 : ℝ) • y) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).smul_const y
  have h2 : HasDerivAt (fun u : ℝ => u • x) ((1 : ℝ) • x) u := (hasDerivAt_id' u).smul_const x
  convert h1.add h2 using 1
  rw [zero_sub, neg_one_smul, one_smul]
  abel

/-- The derivative of a `C¹` map on `Pos × Pos` along `(dx, dv)` splits into the `x`- and `v`-partial derivatives. -/
theorem fderiv_prod_split {G : Phase → Pos} (hG : ContDiff ℝ 1 G) (z : Phase) (dx dv : Pos) :
    fderiv ℝ G z (dx, dv) = fderiv ℝ (fun x : Pos => G (x, z.2)) z.1 dx +
      fderiv ℝ (fun v : Pos => G (z.1, v)) z.2 dv := by
  have hD : DifferentiableAt ℝ G z := (hG.differentiable (by norm_num)) z
  have h1 : fderiv ℝ (fun x : Pos => G (x, z.2)) z.1 dx = fderiv ℝ G z (dx, 0) := by
    have hφ : HasFDerivAt (fun x : Pos => (x, z.2)) (ContinuousLinearMap.inl ℝ Pos Pos) z.1 :=
      hasFDerivAt_prodMk_left z.1 z.2
    have hc := hD.hasFDerivAt.comp z.1 hφ
    rw [show (fun x : Pos => G (x, z.2)) = G ∘ (fun x : Pos => (x, z.2)) from rfl, hc.fderiv]
    simp
  have h2 : fderiv ℝ (fun v : Pos => G (z.1, v)) z.2 dv = fderiv ℝ G z (0, dv) := by
    have hψ : HasFDerivAt (fun v : Pos => (z.1, v)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hc := hD.hasFDerivAt.comp z.2 hψ
    rw [show (fun v : Pos => G (z.1, v)) = G ∘ (fun v : Pos => (z.1, v)) from rfl, hc.fderiv]
    simp
  rw [h1, h2, ← map_add]
  congr 1
  ext <;> simp

/-- The `τ`-slice `z ↦ velGrad g t z` of a `C¹` map is `C¹`. -/
theorem velGrad_contDiff_slice {g : ℝ × Phase → ℝ}
    (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2)) (t : ℝ) :
    ContDiff ℝ 1 (fun z : Phase => velGrad g t z) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

/-- (G3) Interpolation along the chord (FTC for the `C¹` map `u ↦ ∇_v g(t, x_u, v_u)`):
`D_vg(x_i,v_i) - D_vg(x_j,v_j) = ∫_0^1 (D_x[D_v g](x_u,v_u)[x_i - x_j] + D_v²g(x_u,v_u)[v_i - v_j]) du`. -/
theorem chord_interpolation (g : ℝ × Phase → ℝ) (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2))
    (t : ℝ) (zi zj : Phase) :
    velGrad g t zi - velGrad g t zj =
      ∫ u in Icc (0 : ℝ) 1,
        (fderiv ℝ (fun x : Pos => velGrad g t (x, chord u zi.2 zj.2)) (chord u zi.1 zj.1) (zi.1 - zj.1) +
          velHess g t (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.2 - zj.2)) := by
  have hGc := velGrad_contDiff_slice hg t
  have hGd : ∀ z : Phase, HasFDerivAt (fun z : Phase => velGrad g t z)
      (fderiv ℝ (fun z : Phase => velGrad g t z) z) z :=
    fun z => ((hGc.differentiable (by norm_num)) z).hasFDerivAt
  have hpath : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (chord u zi.1 zj.1, chord u zi.2 zj.2))
      (zi.1 - zj.1, zi.2 - zj.2) u :=
    fun u => (chord_hasDerivAt_aux _ _ u).prodMk (chord_hasDerivAt_aux _ _ u)
  have hΦ : ∀ u : ℝ, HasDerivAt (fun u : ℝ => velGrad g t (chord u zi.1 zj.1, chord u zi.2 zj.2))
      (fderiv ℝ (fun z : Phase => velGrad g t z) (chord u zi.1 zj.1, chord u zi.2 zj.2)
        (zi.1 - zj.1, zi.2 - zj.2)) u :=
    fun u => (hGd _).comp_hasDerivAt u (hpath u)
  have hcont : Continuous (fun u : ℝ => fderiv ℝ (fun z : Phase => velGrad g t z)
      (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.1 - zj.1, zi.2 - zj.2)) := by
    have hfd : Continuous (fderiv ℝ (fun z : Phase => velGrad g t z)) :=
      hGc.continuous_fderiv (by norm_num)
    have hp : Continuous (fun u : ℝ => (chord u zi.1 zj.1, chord u zi.2 zj.2)) := by
      unfold chord
      fun_prop
    exact (hfd.comp hp).clm_apply continuous_const
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => velGrad g t (chord u zi.1 zj.1, chord u zi.2 zj.2)) (fun u _ => hΦ u)
    (hcont.intervalIntegrable 0 1)
  have hsplit : ∀ u : ℝ, fderiv ℝ (fun z : Phase => velGrad g t z)
      (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.1 - zj.1, zi.2 - zj.2) =
      fderiv ℝ (fun x : Pos => velGrad g t (x, chord u zi.2 zj.2)) (chord u zi.1 zj.1) (zi.1 - zj.1) +
      velHess g t (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.2 - zj.2) := by
    intro u
    rw [fderiv_prod_split hGc _ (zi.1 - zj.1) (zi.2 - zj.2)]
    rfl
  have hI : ∫ u in Icc (0 : ℝ) 1,
        (fderiv ℝ (fun x : Pos => velGrad g t (x, chord u zi.2 zj.2)) (chord u zi.1 zj.1) (zi.1 - zj.1) +
          velHess g t (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.2 - zj.2)) =
      ∫ u in (0 : ℝ)..1, fderiv ℝ (fun z : Phase => velGrad g t z)
        (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.1 - zj.1, zi.2 - zj.2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    congr 1
    funext u
    exact (hsplit u).symm
  have h1 : (chord (1 : ℝ) zi.1 zj.1, chord (1 : ℝ) zi.2 zj.2) = zi := by
    simp [chord]
  have h0 : (chord (0 : ℝ) zi.1 zj.1, chord (0 : ℝ) zi.2 zj.2) = zj := by
    simp [chord]
  rw [hI, key, h1, h0]

end RepulsiveChaos
