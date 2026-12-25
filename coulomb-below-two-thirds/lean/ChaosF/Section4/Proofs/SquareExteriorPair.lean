module
public import ChaosF.Section4.Proofs.SquareKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem square_dev_pos {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (back : Bool)
    (hh : 0<I.h) (t : ℝ) (i : Fin N) :
    ‖(Z t i).1-(I.ref E Z back t i).1‖≤I.h*‖I.dev E Z back t i‖ := by
  have h1 := norm_fst_le (I.dev E Z back t i)
  change ‖I.h⁻¹ • ((Z t i).1-(I.ref E Z back t i).1)‖≤_ at h1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)] at h1
  rw [mul_comm I.h]
  apply (div_le_iff₀ hh).mp
  rw [div_eq_inv_mul]
  exact h1

theorem square_exterior_pair {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hh : 0<I.h) (hd : 0<I.d) (he : 0<E.ε N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 0<C)
    (hsec : ∀ x y : Pos,‖outForce χ E.ζ (E.ε N) I.d x-outForce χ E.ζ (E.ε N) I.d y‖≤
      C*‖x-y‖*((max I.d ‖x‖^3)⁻¹+(max I.d ‖y‖^3)⁻¹))
    (back : Bool) (s : Fin N → ℝ) (i j : Fin N) (hij : i≠j)
    (hi : ∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖ ≤ s i)
    (hj : ∀ t∈Icc I.a I.b,‖I.dev E Z back t j‖ ≤ s j) :
    I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i j≤
      C*I.h^2*squareKernel I E Z back i j*(s i+s j) := by
  let Kout := outForce χ E.ζ (E.ε N) I.d
  let X := fun u => (Z u i).1-(Z u j).1
  let Y := fun u => (I.ref E Z back u i).1-(I.ref E Z back u j).1
  let F := fun u => charge N*‖Kout (X u)-Kout (Y u)‖
  let G := fun u => squareWeight I Z i j u+squareWeight I (I.ref E Z back) i j u
  have hq : 0≤charge N := by unfold charge; positivity
  have hphys (k : Fin N) : ContinuousOn (fun u=>Z u k) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) k).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href := miss_ref_cont I E Z hE ht back
  have hX : ContinuousOn X (Icc I.a I.b) := (hphys i).fst.sub (hphys j).fst
  have hY : ContinuousOn Y (Icc I.a I.b) := (href i).fst.sub (href j).fst
  have hKout : Continuous Kout := miss_out_cont χ E.ζ hχ hE.cut _ _ he hd
  have hFc : ContinuousOn F (Icc I.a I.b) := continuousOn_const.mul
    ((hKout.continuousOn.comp hX (mapsTo_univ _ _)).sub (hKout.continuousOn.comp hY (mapsTo_univ _ _))).norm
  have hGc : ContinuousOn G (Icc I.a I.b) :=
    (square_weight_cont I Z hd hphys i j).add (square_weight_cont I _ hd href i j)
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) : F u≤C*I.h*(s i+s j)*G u := by
    have hXdiff : ‖X u-Y u‖≤I.h*(s i+s j) := by
      have heq : X u-Y u=((Z u i).1-(I.ref E Z back u i).1)-((Z u j).1-(I.ref E Z back u j).1) := by unfold X Y; abel
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      have h1 := (square_dev_pos I E Z back hh u i).trans (mul_le_mul_of_nonneg_left (hi u hu) hh.le)
      have h2 := (square_dev_pos I E Z back hh u j).trans (mul_le_mul_of_nonneg_left (hj u hu) hh.le)
      linarith
    have hW : 0≤(max I.d ‖X u‖^3)⁻¹+(max I.d ‖Y u‖^3)⁻¹ := by positivity
    calc
      _ ≤ charge N*(C*‖X u-Y u‖*((max I.d ‖X u‖^3)⁻¹+(max I.d ‖Y u‖^3)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hsec _ _) hq
      _ ≤ charge N*(C*(I.h*(s i+s j))*((max I.d ‖X u‖^3)⁻¹+(max I.d ‖Y u‖^3)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXdiff hC.le) hW) hq
      _ = _ := by unfold G squareWeight X Y; ring
  change (∫ u in I.a..I.b,F u)≤_
  calc
    _ ≤ ∫ u in I.a..I.b,C*I.h*(s i+s j)*G u :=
      intervalIntegral.integral_mono_on ht.order (hFc.intervalIntegrable_of_Icc ht.order)
        ((hGc.const_mul _).intervalIntegrable_of_Icc ht.order) hpoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,squareKernel,if_neg hij]
      change _=C*I.h^2*((∫ u in I.a..I.b,G u)/I.h)*(s i+s j)
      field_simp
end ChaosF.Proofs
