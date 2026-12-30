module

public import ChaosF.Section7.Proofs.HatTestsWithStrong
public import ChaosF.Section7.Proofs.HatMatrixMatFinal

/-! # Feed the three translated propagation fields to the matrix estimate -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

set_option maxHeartbeats 800000 in
theorem w2_hat_matrix_prior (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ) (ha : 0 < a)
    (χ : ℝ→ℝ)
    (hNear : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_propNear κ χ))
    (hPartner : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_propPartner κ χ))
    (hRepeated : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_propRepeated κ χ)) :
    ∀ (Cl : ℝ) (ml : ℕ), HatMatrixPriorLaw P Bs T pad Cf cf κ a Cl ml χ := by
  let QN : arr_hat_Query := w2_hat_propNear κ χ
  let QP : arr_hat_Query := w2_hat_propPartner κ χ
  let QR : arr_hat_Query := w2_hat_propRepeated κ χ
  let QNP : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    w2_hat_Budgeted QN F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QP F L Z y Λ A c S₀ S
  have hNP : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1) χ QNP :=
    w2_hat_assembly_join_budgeted (Q:=QN) (R:=QP)
      (w2_hat_assembly_budget (hNear (a+1+1) (by linarith)))
      (w2_hat_assembly_budget (hPartner (a+1+1) (by linarith)))
  have h := w2_hat_assembly_join (Q:=QNP) (R:=w2_hat_Budgeted QR)
    hNP (w2_hat_assembly_budget (hRepeated (a+1) (by linarith))) (by
      intro N F L Z y Λ A B A' c d d' S₀ S _ _ hA hB hd hd' h₁ h₂
      obtain ⟨⟨An,cn,hAn,hcn,hn⟩,Ap,cp,hAp,hcp,hp⟩ := h₁
      obtain ⟨Ar,cr,hAr,hcr,hr⟩ := h₂
      exact ⟨⟨⟨An,cn,hAn.trans hA,hd.trans hcn,hn⟩,⟨Ap,cp,hAp.trans hA,hd.trans hcp,hp⟩⟩,
        ⟨Ar,cr,hAr.trans hB,hd'.trans hcr,hr⟩⟩)
  have h' : w2_hat_AssemblyOn P Bs T pad Cf cf a χ
      (fun F L Z y _ A _ S₀ S => HatMatrixPrior F L Z y κ A S₀ S) :=
    w2_hat_assembly_map h (by
      intro N F L Z y Λ A c S₀ S hN hOut H
      obtain ⟨⟨⟨An,cn,hAn,_,hn⟩,Ap,cp,hAp,_,hp⟩,Ar,cr,hAr,_,hr⟩ := H
      have hh : 0 ≤ L.I.h := by rw [hOut.1]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hq : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hR : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
      exact ⟨fun z hz => (hn z hz).trans (mul_le_mul_of_nonneg_right hAn (by positivity)),
        fun z hz => (hp z hz).trans (mul_le_mul_of_nonneg_right hAp (sq_nonneg _)),
        fun z hz => (hr z hz).trans (mul_le_mul_of_nonneg_right hAr (by positivity))⟩)
  intro Cl ml
  obtain ⟨C,c,hC,hc,m,N₀,H⟩ := h' Cl ml 1 0
  exact ⟨C,hC,m,N₀,H⟩

/-- The translated matrix field now uses the exact near, partner and
repeated inputs already needed by the common assembly. -/
theorem w2_hat_matrix_field (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hNear : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_propNear κ χ))
    (hPartner : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_propPartner κ χ))
    (hRepeated : ∀ b > 0, w2_hat_AssemblyOn P Bs T pad Cf cf b χ (w2_hat_propRepeated κ χ)) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ (w2_hat_propMat κ χ) := by
  intro Cl ml Ct mt
  exact hat_matrix_mat_of_prior P hP Bs T pad Cf cf κ a Cl Ct ml mt hκ ha χ hχ
    (w2_hat_matrix_prior P Bs T pad Cf cf κ (a+1) (by linarith) χ hNear hPartner hRepeated Cl ml)

end ChaosF.Proofs
