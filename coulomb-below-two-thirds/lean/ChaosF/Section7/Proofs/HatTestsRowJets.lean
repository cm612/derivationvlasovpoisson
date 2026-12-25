module

public import ChaosF.Section7.Proofs.HatTestsPairJets

/-! # The numeric row guard alone suffices for the time-geometry budgets -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

/-- This version needs no measurable selection of a coarse survivor.
The scalar row condition is checked directly on the hatted array. -/
theorem hat_tests_row_jets {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
    (hτ : 0 < scTau N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hΓ : 250/gz 2 N ≤ 1)
    (hsmall : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (e : Fin n) :
    let i := (M e).1
    let j := (M e).2
    let C := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
    (∑ k ∈ (Finset.univ.erase i).erase j,
      (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1 →
    C*2*(scTau N*T0 L) ≤ scRf N/2 → C*2*T0 L ≤ scBf N/4 →
    scBf N/4 ≤ spd F L false Zh i j →
    (∃ ξ₀ : Fin N → Pos, (∀ k, ‖ξ₀ k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh ξ₀) i j ≠ 0) →
    ∀ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
      ‖Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤ scRf N/2 ∧
      ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ spd F L false Zh i j := by
  intro i j C hr hpos hvel hfast he ξ hξ t ht
  obtain ⟨ξ₀,hξ₀,hm⟩ := he
  have hP' : F.P.Ok := h.prof.symm ▸ hP
  have hm' := lt_of_le_of_ne (cap_mult_unit L.I.a _ hP' i j).1 (Ne.symm hm)
  have hT : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have H := signed_restore_dpair_row (F:=F) L χ Zh M e
  have H' : (dprime F L χ Zh i j + dprime F L χ Zh j i) ≤ 2*(scTau N*T0 L) :=
    H.trans (mul_le_of_le_one_right (by positivity) hr)
  have hb := (signed_incr_Q_row_bound L χ P Bs T pad Cf cf h hP' hL hOut Zh ξ₀ ξ hξ₀ hξ
    hexp hΓ hsmall i j hm' t ht).2.2
  have hv := (signed_incr_Q_velocity_bound L χ P Bs T pad Cf cf h hP' hL hOut Zh ξ₀ ξ hξ₀ hξ
    hexp hΓ hsmall i j hm' t ht).2.2
  have hb' : C*(dprime F L χ Zh i j+dprime F L χ Zh j i) ≤ C*2*(scTau N*T0 L) :=
    (mul_le_mul_of_nonneg_left H' hC).trans_eq (by ring)
  refine ⟨hb.trans (hb'.trans hpos), ?_⟩
  have hd := q_derivative_time L P Bs T pad Cf cf _ h hL χ Zh (shift Zh ξ) i j t ht
  rw [hd.deriv]
  apply le_of_mul_le_mul_left _ hτ
  exact (hv.trans hb').trans ((show C*2*(scTau N*T0 L) = scTau N*(C*2*T0 L) by ring).le.trans
    (mul_le_mul_of_nonneg_left (hvel.trans hfast) hτ.le))

end ChaosF.Proofs
