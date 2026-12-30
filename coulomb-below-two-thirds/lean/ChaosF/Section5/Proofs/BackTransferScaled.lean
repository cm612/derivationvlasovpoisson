module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LagReference
public import ChaosF.Section5.MidDefs

@[expose] public section
namespace ChaosF.Proofs
open Set CoulombCutoff RepulsiveChaos ChaosF.S5
open scoped NNReal

/-- Scaling operator on position, keeping the absolute velocity. -/
noncomputable def backScaleL (h : ℝ) : Phase→L[ℝ] Phase :=
  (h • ContinuousLinearMap.fst ℝ Pos Pos).prod (ContinuousLinearMap.snd ℝ Pos Pos)

theorem back_scale_apply (h : ℝ) (z : Phase) : backScaleL h z=bracket h z := rfl

theorem back_scale_inv {h : ℝ} (hh : h≠0) (z : Phase) :
    backScaleL h⁻¹ (backScaleL h z)=z := by
  change (h⁻¹ • (h • z.1),z.2)=z
  rw [smul_smul,inv_mul_cancel₀ hh,one_smul]

/-- Crucial sharp estimate: the second spatial derivative of the
scaled kinetic field carries h³, not just a uniform C² bound. -/
theorem back_lag_second {E₀ : ℝ→Pos→Pos} (hE : Jet3 E₀) {C : ℝ} (hC : 0≤C)
    (hEb : ∀ t x,‖iteratedFDeriv ℝ 2 (E₀ t) x‖≤C)
    (a h u : ℝ) (hh : 0≤h) (x : Phase) :
    ‖iteratedFDeriv ℝ 2 (lagKinetic E₀ a h u) x‖≤C*h^3 := by
  let L := h • ContinuousLinearMap.fst ℝ Pos Pos
  let V := ContinuousLinearMap.snd ℝ Pos Pos
  let M := h • ContinuousLinearMap.id ℝ Pos
  have hL : ‖L‖≤h := L.opNorm_le_bound hh fun z=>by
    change ‖h • z.1‖≤h*‖z‖
    rw [norm_smul,Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (norm_fst_le z) hh
  have hM : ‖M‖≤h := M.opNorm_le_bound hh fun z=>by
    change ‖h • z‖≤h*‖z‖
    rw [norm_smul,Real.norm_of_nonneg hh]
  have hEc := hE.first.contDiff (a+h*u)
  have hAff : ‖iteratedFDeriv ℝ 2 (E₀ (a+h*u) ∘ L) x‖≤C*h^2 := by
    have he := norm_iteratedFDeriv_affine_le (E₀ (a+h*u)) L 0 2 hEc x
    simp only [add_zero] at he
    exact he.trans (mul_le_mul (hEb _ _) (pow_le_pow_left₀ (norm_nonneg _) hL 2) (by positivity) hC)
  have hAc : ContDiff ℝ 2 (E₀ (a+h*u) ∘ L) := hEc.comp L.contDiff
  have hAb : ‖iteratedFDeriv ℝ 2 (M ∘ (E₀ (a+h*u) ∘ L)) x‖≤C*h^3 := by
    calc _ ≤ ‖M‖*‖iteratedFDeriv ℝ 2 (E₀ (a+h*u) ∘ L) x‖ :=
        M.norm_iteratedFDeriv_comp_left hAc.contDiffAt le_rfl
      _ ≤ h*(C*h^2) := mul_le_mul hM hAff (norm_nonneg _) hh
      _ = _ := by ring
  have hV : ‖iteratedFDeriv ℝ 2 (V : Phase→Pos) x‖=0 := by
    rw [←norm_iteratedFDeriv_fderiv,show fderiv ℝ (V : Phase→Pos)=fun _=>V from funext fun x=>V.fderiv,
      norm_iteratedFDeriv_one,show (fun _ : Phase=>V)=Function.const Phase V from rfl,fderiv_const]
    simp
  change ‖iteratedFDeriv ℝ 2 (fun z=>(V z,(M ∘ (E₀ (a+h*u) ∘ L)) z)) x‖≤_
  rw [iteratedFDeriv_prodMk (V.contDiff.contDiffAt (n:=2)) ((M.contDiff.comp hAc).contDiffAt) le_rfl,
    ContinuousMultilinearMap.opNorm_prod,hV]
  exact max_le (by positivity) hAb

/-- The scaled reference map and its inverse have uniform Lipschitz
constants, while the Hessian gains h³. -/
theorem back_scaled_reference {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ→ℝ→Phase→Phase} (hφ : ReferenceFlow T pad f φ)
    {a b h : ℝ} (ha : a∈Icc 0 T) (hab : a≤b) (hbh : b-a≤h)
    (hh : 0<h) (hh1 : h≤1) (hhpad : h≤pad/2) :
    let G := fun z=>backScaleL h⁻¹ (φ b a (backScaleL h z))
    let B := Real.exp (1+Cf)
    let D := Cf*Real.exp (3*(1+Cf))
    ContDiff ℝ 2 G ∧ (∀ x,‖fderiv ℝ G x‖≤B) ∧
      (∀ x,‖iteratedFDeriv ℝ 2 G x‖≤D*h^3) ∧
      (∀ x y,‖G x-G y‖≤B*‖x-y‖ ∧ ‖x-y‖≤B*‖G x-G y‖) := by
  intro G B D
  let E₀ := clampedField T pad f
  obtain ⟨hE,hD,hEb⟩ := clampedField_jets hf
  have hJ : Jet3 E₀ := ⟨hE,hD⟩
  let F := lagKinetic E₀ a h
  let K : ℝ≥0 := ⟨1+Cf,by linarith [hf.C_pos]⟩
  let K₂ : ℝ≥0 := ⟨Cf*h^3,by have := hf.C_pos; positivity⟩
  have hF := lagKinetic_jet3 E₀ hJ a h
  have hK (u : ℝ) (x : Phase) : ‖fderiv ℝ (F u) x‖≤K := by
    rw [←norm_iteratedFDeriv_one]
    exact lagKinetic_derivatives E₀ hJ Cf hf.C_pos.le (fun t n _ hn x=>hEb t n hn x)
      a h u hh.le hh1 1 (by norm_num) (by norm_num) x
  have hK₂ (u : ℝ) (x : Phase) : ‖fderiv ℝ (fderiv ℝ (F u)) x‖≤K₂ := by
    rw [←norm_iteratedFDeriv_one (f:=fderiv ℝ (F u)),norm_iteratedFDeriv_fderiv]
    exact back_lag_second hJ hf.C_pos.le (fun t x=>hEb t 2 (by norm_num) x) a h u hh.le x
  have hLip (u : ℝ) : LipschitzWith K (F u) :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.first.first.diff u) (fun x=>by exact_mod_cast hK u x)
  obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hF.first.first.joint hLip
  let σ := (b-a)/h
  have hσ : σ∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hab) hh.le,(div_le_one hh).mpr hbh⟩
  have htime : a+h*σ=b := by dsimp [σ]; field_simp; ring
  have hwin (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : a+h*u∈Icc (-pad/2) (T+pad/2) := by
    refine ⟨?_,?_⟩
    · nlinarith [ha.1,hf.pad_pos,mul_nonneg hh.le hu.1]
    · nlinarith [ha.2,mul_le_of_le_one_right hh.le hu.2]
  have he : G=ψ σ 0 := by
    funext x
    have hm := lagReference_match hf hφ hh hh1 (dns_stop_padded hf.toDensData ha) hwin hψ (backScaleL h x) σ hσ
    change ψ σ 0 (backScaleL h⁻¹ (backScaleL h x))=
      backScaleL h⁻¹ (φ (a+h*σ) a (backScaleL h x)) at hm
    rw [back_scale_inv hh.ne',htime] at hm
    exact hm.symm
  obtain ⟨hc,hb⟩ := flow_contDiff_two hF.first.first.joint hF.first.contDiff hF.first.first.derivative
    hF.first.second.derivative hK hK₂ hψ σ 0
  rw [he]
  refine ⟨hc,?_,?_,?_⟩
  · intro x
    refine (hb x).1.trans ?_
    change Real.exp ((1+Cf)* |σ-0|)≤Real.exp (1+Cf)
    rw [sub_zero,abs_of_nonneg hσ.1]
    exact Real.exp_le_exp.mpr (by nlinarith [hf.C_pos,hσ.2])
  · intro x
    refine (hb x).2.trans ?_
    change (Cf*h^3)* |σ-0| *Real.exp (3*(1+Cf)* |σ-0|)≤(Cf*Real.exp (3*(1+Cf)))*h^3
    rw [sub_zero,abs_of_nonneg hσ.1]
    have he : Real.exp (3*(1+Cf)*σ)≤Real.exp (3*(1+Cf)) :=
      Real.exp_le_exp.mpr (by nlinarith [hf.C_pos,hσ.2])
    calc
      _ ≤ (Cf*h^3)*Real.exp (3*(1+Cf)*σ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by have := hf.C_pos; positivity) hσ.2) (Real.exp_pos _).le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤Cf*h^3 by have := hf.C_pos; positivity)]
  · intro x y
    have hB' : Real.exp ((K:ℝ)* |σ-0|)≤B := by
      change Real.exp ((1+Cf)* |σ-0|)≤Real.exp (1+Cf)
      rw [sub_zero,abs_of_nonneg hσ.1]
      exact Real.exp_le_exp.mpr (by nlinarith [hf.C_pos,hσ.2])
    refine ⟨(timedepFlow_lipschitz_in_initial hLip hψ σ 0 x y).trans
      (mul_le_mul_of_nonneg_right hB' (norm_nonneg _)),?_⟩
    have hx := timedepFlow_comp hF.first.first.joint hLip hψ 0 σ 0 x
    have hy := timedepFlow_comp hF.first.first.joint hLip hψ 0 σ 0 y
    rw [hψ.self] at hx hy
    have hi := timedepFlow_lipschitz_in_initial hLip hψ 0 σ (ψ σ 0 x) (ψ σ 0 y)
    rw [←hx,←hy,abs_sub_comm 0 σ] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hB' (norm_nonneg _))

end ChaosF.Proofs
