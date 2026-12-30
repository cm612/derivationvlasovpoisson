module

public import RieszChaos.ProofsB.Cut.AsmIdentity
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 400000 in
/-- Differentiate a compact offset integral along a differentiable
space-time curve. Joint C¹ regularity gives the required local domination. -/
theorem cut_asm_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h t : ℝ} (hh : 0 ≤ h) {F : E → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) {γ : ℝ → E} {v : E}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun t' => ∫ u in (0 : ℝ)..h, F (γ t') u)
      (∫ u in (0 : ℝ)..h, fderiv ℝ (fun x => F x u) (γ t) v) t := by
  let J (u : ℝ) := fderiv ℝ (fun x => F x u) (γ t)
  have hFswap : ContDiff ℝ 1 (Function.uncurry (fun (u : ℝ) (x : E) => F x u)) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst)
  have hJ : Continuous J :=
    (hFswap.fderiv (g := fun _ => γ t) (n := 0) contDiff_const (by norm_num)).continuous
  have hJi : IntervalIntegrable J volume 0 h := hJ.intervalIntegrable 0 h
  have hd := hasFDerivAt_integral_of_contDiffOn
    (μ := (volume : Measure ℝ)) (f := F) (x₀ := γ t)
    (u := univ) Filter.univ_mem (k := Icc 0 h) (s := Ioc 0 h)
    isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hF.contDiffOn
  simp only [← intervalIntegral.integral_of_le hh] at hd
  have hc := HasFDerivAt.comp_hasDerivAt t hd hγ
  rw [ContinuousLinearMap.intervalIntegral_apply hJi v] at hc
  exact hc

set_option maxHeartbeats 500000 in
/-- The pair-level commutation needed in the exact Newton identity,
with the space-time direction derived from the particle flow. -/
theorem cut_asm_pair_commute (D : CutTrial) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (s : ℝ) (i j : Fin N) (Z : Config N)
    (hZ : IsCollisionFree Z) :
    let h := signH D.row N
    let L := cutL D.χ D.row (cut_raw D n N)
    let U := ((1 : ℝ), RieszChaos.rieszParticleField D.α Z)
    let G (u : ℝ) := fderiv ℝ (fun p : ℝ × Config N => L p.1 i j u p.2) (s, Z) U
    ContDiff ℝ 1 (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2) →
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..h, (1 - u / h) * L t i j u (D.S N (t - s) Z))
      (∫ u in (0 : ℝ)..h, (1 - u / h) * G u) s := by
  intro h L U G hL
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  let γ (t : ℝ) := (t, D.S N (t - s) Z)
  let F (p : ℝ × Config N) (u : ℝ) := (1 - u / h) * L p.1 i j u p.2
  have he : γ s = (s, Z) := by simp [γ, (D.hS N).zero]
  have hd : HasDerivAt (fun t => D.S N (t - s) Z) (RieszChaos.rieszParticleField D.α Z) s := by
    have hhD := (D.hS N).deriv 0 Z hZ
    rw [(D.hS N).zero] at hhD
    have hc := hhD.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    simpa only [id_eq, one_smul, Function.comp_def] using hc
  have hγ : HasDerivAt γ U s := (hasDerivAt_id s).prodMk hd
  have hF : ContDiff ℝ 1 (Function.uncurry F) :=
    (contDiff_const.sub (contDiff_snd.div_const h)).mul hL
  have hcomm := cut_asm_commute hh hF hγ
  rw [he] at hcomm
  have hb (u : ℝ) : fderiv ℝ (fun x => F x u) (s, Z) U = (1 - u / h) * G u := by
    let L₀ (x : ℝ × Config N) := L x.1 i j u x.2
    have hL₀ : ContDiff ℝ 1 L₀ := hL.comp (contDiff_id.prodMk contDiff_const)
    have hdL := (hL₀.differentiable (by norm_num) (s,Z)).hasFDerivAt.const_mul (1 - u / h)
    rw [show (fun x => F x u) = fun x => (1 - u / h) * L₀ x from rfl, hdL.fderiv]
    rfl
  simp_rw [hb] at hcomm
  exact hcomm

end RieszChaos.ProofsB
