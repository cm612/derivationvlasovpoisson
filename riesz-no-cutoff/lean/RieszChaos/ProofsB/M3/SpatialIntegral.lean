module

public import RieszChaos.ProofsB.M3.SpatialDerivative
public import RieszChaos.ProofsB.M3.IntegralPrimitive

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Control the first spatial derivative and the mixed jet of a time average
using an integrable envelope and its uniform cap. -/
theorem mthree_spatial_integral {h P Q L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    {F : ℝ → Phase → ℝ} {B : ℝ → Phase → ℝ}
    (hm : Measurable (Function.uncurry F))
    (hd : ∀ u ∈ Icc 0 h, ContDiff ℝ 3 (F u))
    (hp : ∀ u ∈ Icc 0 h, ∀ i, ‖F u i‖ ≤ P)
    (hb : ∀ u ∈ Icc 0 h, ∀ i, B u i ≤ Q)
    (hi : ∀ i, IntervalIntegrable (fun u => B u i) volume 0 h)
    (hg : ∀ u ∈ Icc 0 h, ∀ x v : Pos,
      let g := fun w : Pos => fderiv ℝ (fun a : Pos => F u (a,w)) x
      ‖g v‖ ≤ B u (x,v) ∧ ‖fderiv ℝ g v‖ ≤ L * B u (x,v)) (x : Pos) :
    let p := fun i => ∫ u in 0..h, (1 - u / h) • F u i
    let g := fun v : Pos => fderiv ℝ (fun a : Pos => p (a,v)) x
    (∀ v : Pos, Differentiable ℝ (fun a : Pos => p (a,v))) ∧
      ContDiff ℝ 1 g ∧ ∀ v, ‖g v‖ ≤ (∫ u in 0..h, B u (x,v)) ∧
        ‖fderiv ℝ g v‖ ≤ L * (∫ u in 0..h, B u (x,v)) := by
  intro p g
  let c := fun u : ℝ => max 0 (min u h)
  have hc (u : ℝ) : c u ∈ Icc 0 h := ⟨le_max_left _ _, max_le hh.le (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc 0 h) : c u = u :=
    (congrArg (max 0) (min_eq_left hu.2)).trans (max_eq_right hu.1)
  let G := fun (u : ℝ) (v : Pos) => fderiv ℝ (fun a : Pos => F (c u) (a,v)) x
  have hdx (u : ℝ) (hu : u ∈ Icc 0 h) (v : Pos) :
      ContDiff ℝ 1 (fun a : Pos => F u (a,v)) :=
    ((hd u hu).comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  have hj (v y : Pos) := mthree_spatial_derivative (F := fun u a => F u (a,v))
    (P := P) (Q := Q) hh (hm.comp (measurable_fst.prodMk
      (measurable_snd.prodMk measurable_const))) (fun u hu => hdx u hu v)
    (fun u hu a => hp u hu (a,v)) (fun u hu a => (hg u hu a v).1.trans (hb u hu _)) y
  have heq : g = fun v => ∫ u in 0..h, (1 - u / h) • G u v := by
    funext v
    refine (hj v x).fderiv.trans ?_
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    intro u hu
    simp only [G, hce u hu]
  refine ⟨fun v y => (hj v y).differentiableAt, ?_⟩
  rw [heq]
  let R := fun (q : ℝ × Pos) (a : Pos) => F (c q.1) (a,q.2)
  have hRm : Measurable (Function.uncurry R) :=
    hm.comp (show Measurable (fun z : (ℝ × Pos) × Pos => (c z.1.1,z.2,z.1.2)) by
      unfold c
      fun_prop)
  have hGm : Measurable (Function.uncurry G) :=
    (mthree_measurable_fderiv hRm (fun q =>
      (hdx _ (hc q.1) q.2).differentiable one_ne_zero)).comp
        (measurable_id.prodMk measurable_const)
  have hG (u : ℝ) (_ : u ∈ Icc 0 h) : ContDiff ℝ 1 (G u) := by
    let S := LinearIsometryEquiv.prodComm ℝ Pos Pos
    have hQ := (hd _ (hc u)).comp S.toContinuousLinearEquiv.contDiff
    exact (mthree_marked_velocity_jets hQ true x).1.of_le (by norm_num)
  have hGm' := mthree_interval_integral_measurable_jets (n := 1) hh.le hGm hG
  let D := fun (k : ℕ) (u : ℝ) (v : Pos) => L^k * B u (x,v)
  have hD : ∀ u ∈ Icc 0 h, ∀ v, ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (G u) v‖ ≤ D k u v := by
    intro u hu v k hk
    interval_cases k
    · simpa only [G,hce u hu,D,pow_zero,one_mul,norm_iteratedFDeriv_zero] using (hg u hu x v).1
    · simpa only [G,hce u hu,D,pow_one,norm_iteratedFDeriv_one] using (hg u hu x v).2
  obtain ⟨hgc, hgb⟩ := mthree_triangular_integral_jets (n := 1) (A := fun k => L^k * Q)
    hG hGm' hD (fun u hu v k _ => mul_le_mul_of_nonneg_left (hb u hu _) (pow_nonneg hL k))
    (fun v k _ => (hi (x,v)).const_mul _) hh
  refine ⟨hgc, fun v => ⟨?_, ?_⟩⟩
  · simpa only [D, pow_zero, one_mul, norm_iteratedFDeriv_zero] using hgb v 0 (by decide)
  · simpa only [D, pow_one, norm_iteratedFDeriv_one, intervalIntegral.integral_const_mul]
      using hgb v 1 le_rfl

end RieszChaos.ProofsB
