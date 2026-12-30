module

public import ChaosF.Section7.Proofs.HatTestsAssembly

/-! # Combining independent witnesses for the translated exterior error -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

def w2_hat_outTail (κ : ℝ) (χ : ℝ → ℝ) : arr_hat_Query :=
  fun {N} F L Z y _ _ c _ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N *
      ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (max 0 (‖jimp F L χ L.I.a Z i‖ - T0 L) +
           max 0 (‖jimp F L χ L.I.a Z k‖ - T0 L) +
           Drow F L false Z i + Drow F L false Z k) ≤ tiny L c

def w2_hat_outConst (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y _ _ c _ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N *
      ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (L.I.h * scRf N) ≤ tiny L c

def w2_hat_outNear (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ _ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N *
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
        Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E false (Z i) (Z l) ≤ Λ * rr L),
            bn F L false Z S₀ i l +
           ∑ l ∈ (S₀.erase k).filter (fun l => L.I.pr F.E false (Z k) (Z l) ≤ Λ * rr L),
            bn F L false Z S₀ k l) ≤ tiny L c

def w2_hat_outMat (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ _ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ sl : Fin N → ℝ, DevBound F L false Z Λ S₀ sl →
      scTau N *
        ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
          Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
            (matT F L false Z (rr L) S₀ sl i + matT F L false Z (rr L) S₀ sl k) ≤ tiny L c

/-- The four translated exterior-error clauses may have separate deletion sets,
decay constants and confidence losses. This is precisely the witness required
by the common `hat_tests` assembly. -/
theorem w2_hat_out_assemble {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a κ : ℝ} {χ : ℝ → ℝ}
    (ht : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1+1) χ (w2_hat_outTail κ χ))
    (hc : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1+1) χ (w2_hat_outConst κ))
    (hn : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1+1) χ (w2_hat_outNear κ))
    (hm : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1+1) χ (w2_hat_outMat κ)) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ fun F L Z y Λ _ c S₀ S =>
      OutTests F L χ false Z y κ Λ c S₀ S := by
  have hleft := w2_hat_assembly_join_budgeted (a := a+1)
    (w2_hat_assembly_budget ht) (w2_hat_assembly_budget hc)
  have hright := w2_hat_assembly_join_budgeted (a := a+1)
    (w2_hat_assembly_budget hn) (w2_hat_assembly_budget hm)
  have hall := w2_hat_assembly_join_budgeted (a := a)
    (w2_hat_assembly_budget hleft) (w2_hat_assembly_budget hright)
  refine w2_hat_assembly_map hall ?_
  intro N F L Z y Λ B c S₀ S hN hO H
  obtain ⟨⟨Bl,cl,_,hcl,⟨At,ct,_,hct,Ht⟩,⟨Ac,cc,_,hcc,Hc⟩⟩,
    ⟨Br,cr,_,hcr,⟨An,cn,_,hcn,Hn⟩,⟨Am,cm,_,hcm,Hm⟩⟩⟩ := H
  have hh : 0 ≤ L.I.h := by rw [hO.1]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨fun z hz => (Ht z hz).trans (pth_tiny_mono hN hh (hcl.trans hct)),
    fun z hz => (Hc z hz).trans (pth_tiny_mono hN hh (hcl.trans hcc)),
    fun z hz => (Hn z hz).trans (pth_tiny_mono hN hh (hcr.trans hcn)),
    fun z hz sl hs => (Hm z hz sl hs).trans (pth_tiny_mono hN hh (hcr.trans hcm))⟩

end ChaosF.Proofs
