module
public import ChaosF.Section7.Proofs.CurReceiverAverage
public import ChaosF.Section7.Proofs.CurReceiverCubeMass

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The receiver inverse-cube time-average itself, with its conditional
untruncated mass and individual cap. Integrating a fine visit against
this kernel loses only the subcritical r^{-1/4} factor. -/
theorem cur_shift_cube_average {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (r : ℝ) (hr : 0<r) (hr1 : r≤1)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0≤D)
    (hμ : μ≤ENNReal.ofReal D • markLaw F.E.f L.I.a) :
    let M := |Cf| * (∫ v : Pos,Real.exp (-(cf*‖v‖)))*(4*Real.pi/3+16*Real.pi)+1
    let B := L.I.Bker F.E false r
    Measurable (Function.uncurry B) ∧ (∀ z z',B z z'=B z' z) ∧
    (∀ z z',0≤B z z' ∧ B z z'≤charge N/r^3) ∧
    ∀ z,∫ z',B z z' ∂μ≤D*M*charge N*r^(-(1/4:ℝ)) := by
  intro M B
  have hInt : 0≤∫ v : Pos,Real.exp (-(cf*‖v‖)) := integral_nonneg fun _=>(Real.exp_pos _).le
  have hM : 0<M := by unfold M; positivity
  let K := curCubeNorm r
  have hKm : Measurable K := measurable_const.div ((measurable_const.max measurable_norm).pow_const _)
  have hKb (x : Pos) : 0≤K x ∧ K x≤1 := by
    have hp : 0<max r ‖x‖ := hr.trans_le (le_max_left _ _)
    exact ⟨by unfold K curCubeNorm; positivity,(div_le_one (pow_pos hp 3)).mpr (pow_le_pow_left₀ hr.le (le_max_left _ _) _)⟩
  have hKs (x : Pos) : K (-x)=K x := by unfold K curCubeNorm; rw [norm_neg]
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  let U := fun z z' : Phase=>(1/L.I.h)*∫ t in Icc L.I.a L.I.b,K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
  obtain ⟨hUm,hUs,hUb,hUr⟩ := cur_receiver_average L P Bs T pad Cf cf Λ hF hL hh μ D hD hμ K hKm hKb hKs (M*r^(11/4:ℝ)) (by positivity)
    (fun t ht x=>cur_receiver_cube_mass hF.env.data.toRepulsive (hwin t ht) r hr hr1 x)
  have he (z z' : Phase) : B z z'=(charge N/r^3)*U z z' := by
    unfold B Step.Bker U K curCubeNorm
    rw [intervalIntegral.integral_of_le hL.order,←integral_Icc_eq_integral_Ioc]
    simp_rw [div_eq_mul_inv (r^3)]
    rw [integral_const_mul]
    change charge N/L.I.h*(∫ t in Icc L.I.a L.I.b, (max r ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖^3)⁻¹)=_
    field_simp
  have hq : 0≤charge N/r^3 := by unfold charge; positivity
  refine ⟨?_,?_,?_,?_⟩
  · have H : Function.uncurry B=(fun p : Phase×Phase=>(charge N/r^3)*Function.uncurry U p) := funext fun p=>he p.1 p.2
    rw [H]; exact measurable_const.mul hUm
  · intro z z'; rw [he,he]; exact congrArg ((charge N/r^3)*·) (hUs z z')
  · intro z z'; rw [he]
    exact ⟨mul_nonneg hq (hUb z z').1,(mul_le_mul_of_nonneg_left (hUb z z').2 hq).trans_eq (mul_one _)⟩
  · intro z
    simp_rw [he,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hUr z) hq).trans_eq ?_
    rw [show charge N/r^3*(D*(M*r^(11/4:ℝ)))=D*M*charge N*(r^(11/4:ℝ)/r^3) by ring]
    rw [←Real.rpow_natCast,←Real.rpow_sub hr]
    norm_num

end ChaosF.Proofs
