module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSuffixGate
public import ChaosF.Section7.Proofs.SignedIncrRestoreChangedSum
public import ChaosF.Section7.Proofs.SignedIncrOffsets

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The suffix shift changes by the displacement price of the restored
sources, not by the full displacement price of the tested edge. -/
theorem signed_restore_suffix_compare {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
    {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
    (Zh : Config N) (ξ₀ : Fin N → Pos) (hξ₀ : ∀ k, ‖ξ₀ k‖ ≤ 1)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (e : Fin n) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂)
    (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hΓ : 250/gz 2 N ≤ 1)
    (hsmall : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
    (hm : 0<F.mult L.I.a (shift Zh ξ₀) (M e).1 (M e).2)
    (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
    let Z₁ := shift Zh (freeze M C₁ e (glue M ξ ω))
    let Z₂ := shift Zh (freeze M C₂ e (glue M ξ ω))
    let A := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
    ‖Qhat F L χ Zh Z₁ (M e).1 (M e).2 t-Qhat F L χ Zh Z₂ (M e).1 (M e).2 t‖ ≤
      2*A*(∑ d ∈ (C₂ \ C₁).erase e, cpair F L χ Zh M e d) := by
  let η₁ := freeze M C₁ e (glue M ξ ω)
  let η₂ := freeze M C₂ e (glue M ξ ω)
  let Z₁ := shift Zh η₁
  let Z₂ := shift Zh η₂
  let U := signedRestoreChanged M C₁ C₂ e
  let i := (M e).1
  let j := (M e).2
  let A := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
  have hA : 0 ≤ A := by unfold A; positivity
  have hη₁ : ∀ k, ‖η₁ k‖ ≤ 1 := signed_incr_frozen_unit M ξ C₁ ω e
  have hη₂ : ∀ k, ‖η₂ k‖ ≤ 1 := signed_incr_frozen_unit M ξ C₂ ω e
  have hz₁ := signed_restore_freeze_ends M hM C₁ e (glue M ξ ω)
  have hz₂ := signed_restore_freeze_ends M hM C₂ e (glue M ξ ω)
  have hi : Z₁ i=Z₂ i := by simp [Z₁,Z₂,η₁,η₂,shift,i,hz₁.1,hz₂.1]
  have hj : Z₁ j=Z₂ j := by simp [Z₁,Z₂,η₁,η₂,shift,j,hz₁.2,hz₂.2]
  have hU k (hk : k ∉ U) : Z₁ k=Z₂ k := by
    simp only [Z₁,Z₂,shift]
    have he : η₁ k=η₂ k := signed_restore_freeze_eq_off_changed M C₁ C₂ hC e (glue M ξ ω) k hk
    rw [he]
  have hm' : 0<F.mult L.I.a (shift Zh ξ₀) j i := by rwa [cap_mult_symm]
  have hrow (a b : Fin N) (hab : Z₁ a=Z₂ a) (hGate : 0<F.mult L.I.a (shift Zh ξ₀) a b) :=
    signed_restore_suffix_row_difference L χ Zh Z₁ Z₂ a b t U hab hU A hA
      (fun k hk => ⟨
        signed_restore_suffix_gated_source L χ P Bs T pad Cf cf h hP hL hOut Zh ξ₀ η₁ hξ₀ hη₁
          hexp hΓ hsmall a b hGate t ht k (Finset.mem_inter.mp hk).2,
        signed_restore_suffix_gated_source L χ P Bs T pad Cf cf h hP hL hOut Zh ξ₀ η₂ hξ₀ hη₂
          hexp hΓ hsmall a b hGate t ht k (Finset.mem_inter.mp hk).2⟩)
  have hsub₁ : U ⊆ (Finset.univ.erase i).erase j := signed_restore_changed_subset M hM C₁ C₂ e
  have hsub₂ : U ⊆ (Finset.univ.erase j).erase i := by
    intro k hk
    simpa only [Finset.mem_erase,and_left_comm] using hsub₁ hk
  have hI := hrow i j hi hm
  have hJ := hrow j i hj hm'
  rw [Finset.inter_eq_left.mpr hsub₁] at hI
  rw [Finset.inter_eq_left.mpr hsub₂] at hJ
  let a := shiftQ F L (Uhat F L χ Zh Z₁) Z₁ i j t
  let b := shiftQ F L (Uhat F L χ Zh Z₁) Z₁ j i t
  let c := shiftQ F L (Uhat F L χ Zh Z₂) Z₂ i j t
  let d := shiftQ F L (Uhat F L χ Zh Z₂) Z₂ j i t
  change ‖(a-b)-(c-d)‖ ≤ _
  rw [show (a-b)-(c-d)=(a-c)-(b-d) by abel]
  refine ((norm_sub_le _ _).trans (add_le_add hI hJ)).trans_eq ?_
  rw [←mul_add,←Finset.sum_add_distrib,signed_restore_changed_suffix_price L χ Zh M hM C₁ C₂ e]

end ChaosF.S7
