module

public import RieszChaos.ProofsB.SoftReverse.Sdv3RevC
public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput

/-! # The reversed kernel term `sdv3_rev` (G3) and its Hilbert--Schmidt norm `sdv3_hs` (G4)

`sdv3_term S : RvsRevKernel (vlasovMeasure g t₀) S.ℓ (C'/d) C' (C' t₀)` with `C' = sdv3_Cp C₂ Cr`:
* `H z w = -Õ.P 0 t₀ (sdyFlip z) (sdyFlip w)`,
* `𝒞 = E (A_t_R Õ.U t₀) E⁻¹` with `E` the flip, i.e. the transport of `Ũ* Ũ - 1`,
* `D = E (Y Y* - 1) E⁻¹` with `Y = Õ.U 0 t₀ = Ũ⁻¹`, i.e. the transport of `(Ũ* Ũ)⁻¹ - 1`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdv3_adj_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] :
    ContinuousLinearMap.adjoint (1 : K →L[ℝ] K) = 1 := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ← ContinuousLinearMap.one_def]

/-- Adjoint of a right inverse is a left inverse of the adjoints. -/
lemma sdv3_adj_inv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {A B : K →L[ℝ] K} (h : A ∘L B = 1) :
    ContinuousLinearMap.adjoint B ∘L ContinuousLinearMap.adjoint A = 1 := by
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, sdv3_adj_one] at h'
  exact h'

lemma sdv3_H_rep {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    RepresentsIntegralOperator (sdv3_H S.Ot)
      (sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀)) := by
  have m0 : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  have hW' : RepresentsIntegralOperator (fun z w => -S.Ot.P 0 t₀ z w) (A_t_R S.Ot.U t₀) :=
    sdva_rep_neg (S.Ot.P_rep 0 m0 t₀ mt)
  have hkern : ∀ z w, (fun z w => -S.Ot.P 0 t₀ z w) (sdyFlip z) (sdyFlip w)
      = -(fun z w => S.Ot.P 0 t₀ (sdyFlip z) (sdyFlip w)) z w := fun _ _ => rfl
  intro f
  exact sdva_rep_conj (W' := fun z w => -S.Ot.P 0 t₀ z w)
    (Wst := fun z w => S.Ot.P 0 t₀ (sdyFlip z) (sdyFlip w))
    (sdv3_hTR S) sdv3_flip_emb (sdv3_hRT S) sdy_flip_flip hW' hkern f

lemma sdv3_norm_le {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    ‖sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀)‖ ≤ sdv3_Cp C₂ Cr * t₀ := by
  have m0 : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  rw [sdv3_conjE_opNorm]
  have hA : ‖A_t_R S.Ot.U t₀‖ ≤ C₂ * |t₀ - 0| := by
    unfold A_t_R
    rw [norm_neg]
    exact S.Ot.P_op 0 m0 t₀ mt
  rw [sub_zero, abs_of_pos S.h0] at hA
  have hC : C₂ ≤ sdv3_Cp C₂ Cr := by
    unfold sdv3_Cp
    linarith [le_abs_self C₂, abs_nonneg Cr]
  exact le_trans hA (mul_le_mul_of_nonneg_right hC S.h0.le)

lemma sdv3_inv_left {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    (1 + sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀))
        * (1 + sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) - 1))
      = 1 := by
  have m0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [S.hD.T_pos]⟩
  have mtT : t₀ ∈ softTimeInterval T := ⟨S.h0.le, S.ht⟩
  have m0t : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mtt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  have hYU := (S.Ot.prop.inverse m0t mtt).2
  have hUY := (S.Ot.prop.inverse m0t mtt).1
  have hA1 : ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0
      = A_t_R S.Ot.U t₀ + 1 := by
    rw [sdv3_A_eq, sub_add_cancel]
  have hB1 : S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) - 1
      + 1 = S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) := sub_add_cancel _ _
  have e1 : 1 + sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀)
      = sdv3_conjE (sdv3_E S) (ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0) := by
    rw [hA1, sdv3_conjE_add, sdv3_conjE_one, add_comm]
  have e2 : 1 + sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) - 1)
      = sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀)) := by
    rw [sdv3_conjE_sub, sdv3_conjE_one]
    abel
  have hprod : (ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0)
      ∘L (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀)) = 1 := by
    calc (ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0)
          ∘L (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀))
        = ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L ((S.Ot.U t₀ 0 ∘L S.Ot.U 0 t₀)
            ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L
            (1 ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀)) := by rw [hUY]
      _ = ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) := by
          rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = 1 := sdv3_adj_inv hYU
  rw [e1, e2, ContinuousLinearMap.mul_def, ← sdv3_conjE_mul, hprod, sdv3_conjE_one]

lemma sdv3_inv_right {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    (1 + sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) - 1))
        * (1 + sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀))
      = 1 := by
  have m0t : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mtt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  have hYU := (S.Ot.prop.inverse m0t mtt).2
  have hUY := (S.Ot.prop.inverse m0t mtt).1
  have hA1 : ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0
      = A_t_R S.Ot.U t₀ + 1 := by
    rw [sdv3_A_eq, sub_add_cancel]
  have e1 : 1 + sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀)
      = sdv3_conjE (sdv3_E S) (ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0) := by
    rw [hA1, sdv3_conjE_add, sdv3_conjE_one, add_comm]
  have e2 : 1 + sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) - 1)
      = sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀)) := by
    rw [sdv3_conjE_sub, sdv3_conjE_one]
    abel
  have hprod : (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀))
      ∘L (ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0) = 1 := by
    have hadj : ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) ∘L ContinuousLinearMap.adjoint
        (S.Ot.U t₀ 0) = 1 := sdv3_adj_inv hUY
    calc (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀))
          ∘L (ContinuousLinearMap.adjoint (S.Ot.U t₀ 0) ∘L S.Ot.U t₀ 0)
        = S.Ot.U 0 t₀ ∘L ((ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) ∘L
            ContinuousLinearMap.adjoint (S.Ot.U t₀ 0)) ∘L S.Ot.U t₀ 0) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = S.Ot.U 0 t₀ ∘L (1 ∘L S.Ot.U t₀ 0) := by rw [hadj]
      _ = S.Ot.U 0 t₀ ∘L S.Ot.U t₀ 0 := by
          rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = 1 := hYU
  rw [e1, e2, ContinuousLinearMap.mul_def, ← sdv3_conjE_mul, hprod, sdv3_conjE_one]

/-- The reversed kernel term of the time reversal, with `C' = sdv3_Cp C₂ Cr`. -/
noncomputable def sdv3_term {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    RvsRevKernel (vlasovMeasure g t₀) S.ℓ (sdv3_Cp C₂ Cr / d) (sdv3_Cp C₂ Cr)
      (sdv3_Cp C₂ Cr * t₀) where
  H := sdv3_H S.Ot
  𝒞 := sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀)
  D := sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) - 1)
  meas := sdv3_H_meas S
  symm := sdv3_H_symm S
  centred := sdv3_H_centred S
  bdd := sdv3_H_bdd S
  rowL2 := sdv3_H_rowL2 S
  rep := sdv3_H_rep S
  norm_le := sdv3_norm_le S
  inv_left := sdv3_inv_left S
  inv_right := sdv3_inv_right S
  hsD := sdv3_conjE_isHS _ (sdv3_YY_hs S.hD S.h0 S.ht S.O S.Ot)
  res := ⟨sdv3_conjE_res _ (S.Ot.spectral t₀ ⟨S.h0.le, le_rfl⟩)⟩

/-- **G3.** Constant `C' = sdv3_Cp C₂ Cr`, which depends only on `C₂` and `Cr`. For every setup, the
term `sdv3_term S` has the stated kernel and operators. -/
theorem sdv3_rev (C C₁ C₂ Cr : ℝ) : ∃ C' : ℝ, ∀ (d T t₀ : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ),
    ∃ r : RvsRevKernel (vlasovMeasure g t₀) S.ℓ (C' / d) C' (C' * t₀),
      (∀ z w, r.H z w = -S.Ot.P 0 t₀ (sdyFlip z) (sdyFlip w)) ∧
      r.𝒞 = sdv3_conjE (sdv3_E S) (A_t_R S.Ot.U t₀) ∧
      r.D = sdv3_conjE (sdv3_E S) (S.Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (S.Ot.U 0 t₀) - 1) :=
  ⟨sdv3_Cp C₂ Cr, fun _ _ _ _ _ _ S => ⟨sdv3_term S, fun _ _ => rfl, rfl, rfl⟩⟩

/-- **G4.** `‖D‖_HS = ‖A_t_R O.U t₀‖_HS` for the term of `sdv3_term`. -/
theorem sdv3_hs {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    hsNorm (sdv3_term S).D (sdv3_term S).hsD
      = hsNorm (A_t_R S.O.U t₀) (sdv3_isHS_of_res (S.O.spectral t₀ ⟨S.h0.le, S.ht⟩)) :=
  (sdv3_conjE_hsNorm _ _).trans (sdv3_YY_hsNorm S.hD S.h0 S.ht S.O S.Ot)

end RieszChaos.ProofsB
