module
public import ChaosF.Section4.Proofs.FdiffFarSecant
public import ChaosF.Section4.Proofs.SquareExteriorPair
public import ChaosF.Section4.Proofs.PointwiseContinuity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_far_pair {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hN : 2≤N) (hh : 0<I.h) (he : 0<E.ε N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 0<C) (R : ℝ) (hR : 0<R) (heR : E.ε N≤R/2)
    (hsec : ∀ x y : Pos,R≤‖y‖ → ‖x-y‖≤‖y‖/2 →
      ∀ K∈({E.K N,nearK E χ N} : Set (Pos → Pos)),‖K x-K y‖≤C*‖x-y‖/(max R ‖y‖)^3)
    (back : Bool) (s : Fin N → ℝ) (i j : Fin N) (hij : i≠j)
    (hi : ∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖ ≤ s i)
    (hj : ∀ t∈Icc I.a I.b,‖I.dev E Z back t j‖ ≤ s j)
    (hfar : R<I.pr E back (Z (I.from' back) i) (Z (I.from' back) j))
    (hrel : ∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
      max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖/2)
    (K : Pos → Pos) (hK : K∈({E.K N,nearK E χ N} : Set (Pos → Pos))) :
    I.fdiff E Z K back i j≤C*I.h^2*I.Bker E back R (Z (I.from' back) i) (Z (I.from' back) j)*(s i+s j) := by
  let X := fun u => (Z u i).1-(Z u j).1
  let Y := fun u => (I.ref E Z back u i).1-(I.ref E Z back u j).1
  let F := fun u => charge N*‖K (X u)-K (Y u)‖
  let G := fun u => (max R ‖Y u‖^3)⁻¹
  have hq : 0≤charge N := by unfold charge; positivity
  have hphys (k : Fin N) : ContinuousOn (fun u=>Z u k) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) k).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href := miss_ref_cont I E Z hE ht back
  have hX : ContinuousOn X (Icc I.a I.b) := (hphys i).fst.sub (hphys j).fst
  have hY : ContinuousOn Y (Icc I.a I.b) := (href i).fst.sub (href j).fst
  have hKc : Continuous K := by
    have hcore : Continuous (E.K N) := pointwise_core_cont hE.cut he
    rcases hK with hK|hK
    · simpa only [Set.mem_singleton_iff] using hK ▸ hcore
    · have hK' : K=nearK E χ N := by simpa using hK
      subst K
      exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hcore
  have hFc : ContinuousOn F (Icc I.a I.b) := continuousOn_const.mul
    ((hKc.continuousOn.comp hX (mapsTo_univ _ _)).sub (hKc.continuousOn.comp hY (mapsTo_univ _ _))).norm
  have hGc : ContinuousOn G (Icc I.a I.b) := ((continuousOn_const.sup' hY.norm).pow 3).inv₀
    fun u _=>pow_ne_zero _ (ne_of_gt (hR.trans_le (le_max_left _ _)))
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) : F u≤C*I.h*charge N*(s i+s j)*G u := by
    have hr := (ratio_price_min I E hE ht hN back (Z (I.from' back) i) (Z (I.from' back) j)).2.2.1 u hu
    change I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ≤ max (E.ε N) ‖Y u‖ at hr
    have hYfar : R≤‖Y u‖ := by
      by_contra! hn
      have hmax : max (E.ε N) ‖Y u‖ < R := max_lt (by linarith) hn
      linarith
    have hrel' : ‖X u-Y u‖≤‖Y u‖/2 := by
      have hm := hrel u hu
      change ‖X u-Y u‖ ≤ max (E.ε N) ‖Y u‖/2 at hm
      rw [max_eq_right (by linarith)] at hm
      exact hm
    have hXdiff : ‖X u-Y u‖≤I.h*(s i+s j) := by
      have heq : X u-Y u=((Z u i).1-(I.ref E Z back u i).1)-((Z u j).1-(I.ref E Z back u j).1) := by unfold X Y; abel
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      linarith [(square_dev_pos I E Z back hh u i).trans (mul_le_mul_of_nonneg_left (hi u hu) hh.le),
        (square_dev_pos I E Z back hh u j).trans (mul_le_mul_of_nonneg_left (hj u hu) hh.le)]
    calc
      _ ≤ charge N*(C*‖X u-Y u‖/(max R ‖Y u‖)^3) := mul_le_mul_of_nonneg_left (hsec _ _ hYfar hrel' K hK) hq
      _ ≤ charge N*(C*(I.h*(s i+s j))/(max R ‖Y u‖)^3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXdiff hC.le) (by positivity)) hq
      _ = _ := by unfold G; ring
  change (∫ u in I.a..I.b,F u)≤_
  calc
    _ ≤ ∫ u in I.a..I.b,C*I.h*charge N*(s i+s j)*G u :=
      intervalIntegral.integral_mono_on ht.order (hFc.intervalIntegrable_of_Icc ht.order)
        ((hGc.const_mul _).intervalIntegrable_of_Icc ht.order) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul]; unfold Step.Bker; change _=C*I.h^2*(charge N/I.h*(∫ u in I.a..I.b,G u))*(s i+s j); field_simp
end ChaosF.Proofs
