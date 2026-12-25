module

public import ChaosF.Section7.Proofs.SignedIncrRestoreBaseCompare
public import ChaosF.Section7.Proofs.SignedIncrRestoreSuffixCompare
public import ChaosF.Section7.Proofs.SignedIncrRestoreRowPrice
public import ChaosF.Section7.Proofs.SignedIncrRestoreProbeRows
public import ChaosF.Section7.Proofs.SignedIncrRestorePrice
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- All actual nested-array differences are paid by the defined
coarse prices, uniformly in the unconditioned offset array. -/
theorem signed_restore_pair_bounds {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
    (A : ℝ) (hA : 8 ≤ A) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (hNA : NonAdj F L.I.a A Zh M)
    (ξ₀ : Fin N → Pos) (hξ₀ : ∀ k, ‖ξ₀ k‖ ≤ 1)
    (e : Fin n) (hm : 0 < F.mult L.I.a (shift Zh ξ₀) (M e).1 (M e).2)
    (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂)
    (h₁ : (∑ k ∈ (Finset.univ.erase (M e).1).erase (M e).2,
      F.Bw L.I.a Zh (Icc F.α F.θ) (M e).1 k) ≤ 1)
    (h₂ : (∑ k ∈ (Finset.univ.erase (M e).2).erase (M e).1,
      F.Bw L.I.a Zh (Icc F.α F.θ) (M e).2 k) ≤ 1)
    (hEm : ∀ t, L.Em t ∈ Icc (0:ℝ) 1)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hΓ : 250/gz 2 N ≤ 1)
    (hsmall : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
    (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N)
    (Lφ Lχ : ℝ≥0) (hφ : LipschitzWith Lφ F.P.φ) (hχ : LipschitzWith Lχ F.P.χ) :
    let s := L.I.a
    let i := (M e).1
    let j := (M e).2
    let E := (C₂ \ C₁).erase e
    let D := dpair F L χ Zh M e
    let Δ := ∑ d ∈ E, cpair F L χ Zh M e d
    let B := ∑ d ∈ E, bpair F s Zh M e d
    let Q := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
    let R := 3000*max 0 (Bs 1)+728
    let V := (Lχ:ℝ)*(162000+8400*(Lφ:ℝ))
    0 ≤ Δ ∧ Δ ≤ D ∧ 0 ≤ B ∧ B ≤ 2 ∧
    ∀ (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos),
      let Z := shift Zh (freeze M C₁ e (glue M ξ ω))
      let Z' := shift Zh (freeze M C₂ e (glue M ξ ω))
      let a := F.mult s Z i j * F.mark s Z L.Em i j
      let b := F.mult s Z' i j * F.mark s Z' L.Em i j
      a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 ∧ |a-b| ≤ V*gz 2 N*B ∧
      ∀ t ∈ Icc L.I.b L.T',
        F.coef s Z i j t = F.coef s Z' i j t ∧
        ‖(F.dz s Z i j t).1-(F.dz s Z' i j t).1‖ ≤ R*scRf N*B ∧
        ‖Qhat F L χ Zh Z i j t‖ ≤ Q*D ∧
        ‖Qhat F L χ Zh Z' i j t‖ ≤ Q*D ∧
        ‖Qhat F L χ Zh Z i j t-Qhat F L χ Zh Z' i j t‖ ≤ 2*Q*Δ := by
  dsimp only
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let E := (C₂ \ C₁).erase e
  obtain ⟨hprice,hB⟩ := signed_restore_row_price s Zh M hM e C₁ C₂ h₁ h₂
  have hΔ : 0 ≤ ∑ d ∈ E, cpair F L χ Zh M e d :=
    Finset.sum_nonneg fun d hd => (signed_cpair_bounds F L χ Zh M hM (Finset.ne_of_mem_erase hd).symm).1
  have hD := signed_incr_cpair_sum_le F L χ Zh M hM e E (by simp [E])
  have hB₀ : 0 ≤ ∑ d ∈ E, bpair F s Zh M e d :=
    Finset.sum_nonneg fun d _ => signed_bpair_nonneg F s Zh M e d
  refine ⟨hΔ,hD,hB₀,hB,?_⟩
  intro ξ ω
  have hUnit (Z : Config N) :
      F.mult s Z i j*F.mark s Z L.Em i j ∈ Icc (0:ℝ) 1 := by
    have hm' := cap_mult_unit s Z hP i j
    have hk := pi_mark_unit s Z hP L.Em hEm i j
    exact ⟨mul_nonneg hm'.1 hk.1, (mul_le_of_le_one_right hm'.1 hk.2).trans hm'.2⟩
  have ht' (t : ℝ) (ht : t∈Icc L.I.b L.T') : t ∈ Icc s F.θ :=
    ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have hBase (t : ℝ) (ht : t∈Icc s F.θ) := signed_restore_base_compare P Bs T pad Cf cf L h hP A hA
    Zh M hM hNA e C₁ C₂ hC ξ ω hEm hR hτ hexp hRf hRv hVU Lφ Lχ hφ hχ t ht
  have hBase' (t : ℝ) (ht : t∈Icc s F.θ) := hBase t ht
  have hAb := (hBase' L.I.b (ht' L.I.b ⟨le_rfl,hL.suffix⟩)).2
  try dsimp only at hAb hprice
  rw [hprice] at hAb
  refine ⟨hUnit _,hUnit _,hAb,?_⟩
  intro t ht
  have hPos := (hBase' t (ht' t ht)).1
  try dsimp only at hPos
  rw [hprice] at hPos
  have hQ (C : Finset (Fin n)) := (signed_incr_Q_row_bound L χ P Bs T pad Cf cf h hP hL hOut
    Zh ξ₀ (freeze M C e (glue M ξ ω)) hξ₀ (signed_incr_frozen_unit M ξ C ω e)
    hexp hΓ hsmall i j hm t ht).2.2
  exact ⟨signed_restore_coef_freeze s Zh M hM C₁ C₂ e (glue M ξ ω) t, hPos, hQ C₁, hQ C₂,
    signed_restore_suffix_compare L χ P Bs T pad Cf cf h hP hL hOut Zh ξ₀ hξ₀
      M hM e C₁ C₂ hC ξ ω hexp hΓ hsmall hm t ht⟩

end ChaosF.S7
