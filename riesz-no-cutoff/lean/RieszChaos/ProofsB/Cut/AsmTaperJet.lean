module

public import RieszChaos.ProofsB.Cut.MovingResidual

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

noncomputable def cut_asm_eta_smooth (D : CutTrial) (N : ℕ) (u : ℝ) : ℝ :=
  1 - smoothExtend D.χ (u / (20*signm D.row N))

set_option maxHeartbeats 620000 in
/-- The derivative of the actual tapered multiplier at fixed terminal time.
This product rule uses only the spatial derivative of the moving raw symbol. -/
theorem cut_asm_taper_jet (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s u : ℝ) (hu : 0 ≤ u) (i j : Fin N) (Z : Config N) :
    let h := signH D.row N
    let L := cut_raw D n N s i j u Z
    let C := cutSwitch D.χ D.row i j
    let η := cutEta D.χ D.row N u
    let η' := deriv (cut_asm_eta_smooth D N) u
    let V := RieszChaos.rieszParticleField D.α Z
    let T := fderiv ℝ (cut_moving_raw D n N i j (s+u)) (s,Z) (1,V)
    fderiv ℝ (cut_moving_taper D n N i j (s+u)) (s,Z) (1,V) =
      (1/h)*((1-η*C Z)*L) +
        (1-u/h)*((1-η*C Z)*T + (η'*C Z - η*fderiv ℝ C Z V)*L) := by
  intro h L C η η' V T
  let x : ℝ × Config N := (s,Z)
  let U : ℝ × Config N := (1,V)
  let τ (p : ℝ × Config N) := s+u-p.1
  let η₀ := cut_asm_eta_smooth D N
  let R := cut_moving_raw D n N i j (s+u)
  let A := ContinuousLinearMap.fst ℝ ℝ (Config N)
  let B := ContinuousLinearMap.snd ℝ ℝ (Config N)
  have hτ : HasFDerivAt τ (-A) x := A.hasFDerivAt.const_sub _
  have hτx : τ x = u := by dsimp [τ,x]; ring
  have hη : DifferentiableAt ℝ η₀ u := by
    have hχ : Differentiable ℝ (smoothExtend D.χ) :=
      (contDiff_smoothExtend D.hχ).differentiable (by norm_num)
    exact (differentiableAt_const _).sub ((hχ _).comp u (differentiableAt_id.div_const _))
  have hηx : HasDerivAt η₀ η' (τ x) := by
    rw [hτx]
    exact hη.hasDerivAt
  have hη₀ := hηx.hasFDerivAt.comp x hτ
  have hCx : HasFDerivAt C (fderiv ℝ C Z) (B x) :=
    ((cut_moving_switch D hN i j).differentiable (by norm_num) Z).hasFDerivAt
  have hC := hCx.comp x B.hasFDerivAt
  have hR : HasFDerivAt R (fderiv ℝ R x) x :=
    ((cut_moving_raw_regular D hf n hN ha i j).diff _ _).hasFDerivAt
  have hτh : HasFDerivAt (fun p => τ p / h) (h⁻¹ • (-A)) x := by
    simpa only [div_eq_inv_mul] using (hτ.const_mul h⁻¹)
  have hprod := (hτh.const_sub 1).mul
    (((hη₀.mul hC).const_sub 1).mul hR)
  change HasFDerivAt (cut_moving_taper D n N i j (s+u)) _ (s,Z) at hprod
  rw [hprod.fderiv]
  have hηeq : η₀ (τ x) = η := by
    rw [hτx]
    unfold η₀ η cut_asm_eta_smooth cutEta
    rw [smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu (by positivity [signm_pos D.row hN]))]
  have hinner : R x = L := cut_moving_raw_eq D n N i j s u Z
  have hηu : η₀ u = η := hτx ▸ hηeq
  simp [A,B,smul_eq_mul,ContinuousLinearMap.toSpanSingleton_apply,
    hηu,hτx,hinner,V,x]
  unfold T R
  ring

end RieszChaos.ProofsB
