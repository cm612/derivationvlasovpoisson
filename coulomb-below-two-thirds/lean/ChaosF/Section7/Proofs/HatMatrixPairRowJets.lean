module

public import ChaosF.Section7.Proofs.HatMatrixRowJets
public import ChaosF.Section7.Proofs.HatTestsRowGuard

/-! # Uniform size and derivative budgets for eligible translated pairs -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

/-- Extract the exact positional and velocity budgets needed by the
conditional visit theorem, simultaneously for all offset arrays. -/
theorem hat_matrix_pair_row_jets (P : Prof) (hP : P.Ok) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      ∀ (Zh : Config N) (i j : Fin N),
      (∑ k∈(Finset.univ.erase i).erase j,F.Bw L.I.a Zh (Icc F.α F.θ) i k) ≤
        (125000/gz 2 N)*(C*logScale N^m) →
      (∑ k∈(Finset.univ.erase j).erase i,F.Bw L.I.a Zh (Icc F.α F.θ) j k) ≤
        (125000/gz 2 N)*(C*logScale N^m) →
       scBf N/4 ≤ spd F L false Zh i j →
      (∃ ξ₀ : Fin N → Pos, (∀ k, ‖ξ₀ k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh ξ₀) i j ≠ 0) →
      ∀ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
        ‖Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤ scRf N/2 ∧
        ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ spd F L false Zh i j := by
  obtain ⟨D,hD,N₁,h⟩ := hat_matrix_q_row_jets P hP χ hχ Bs T pad Cf cf A hA C m Cl ml
  obtain ⟨N₂,h₂⟩ := signed_incr_suffix_scales (2*D^2) 0
  refine ⟨max N₁ N₂, ?_⟩
  intro F N L hn hF hOut Zh i j hrow hrow' hfast hgate ξ hξ t ht
  obtain ⟨ξ₀,hξ₀,hm⟩ := hgate
  have hm' : 0 < F.mult L.I.a (shift Zh ξ₀) i j :=
    lt_of_le_of_ne (cap_mult_unit L.I.a _ (hF.prof.symm ▸ hP) i j).1 (Ne.symm hm)
  have hm'' : 0 < F.mult L.I.a (shift Zh ξ₀) j i := by rwa [cap_mult_symm]
  obtain ⟨hd, hjet, hv⟩ := h F N L (by omega) hF hOut Zh i j hrow ξ₀ hξ₀ hm' ξ hξ t ht
  have hd' := (h F N L (by omega) hF hOut Zh j i hrow' ξ₀ hξ₀ hm'' ξ hξ t ht).1
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) hF.two)
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) hF.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn0 _
  have hT : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hgz : gz (-1) N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hpair : D*(dprime F L χ Zh i j+dprime F L χ Zh j i) ≤
      (2*D^2)*(scTau N*T0 L) := by
    have H := mul_le_mul_of_nonneg_left (add_le_add hd hd') hD.le
    refine H.trans ?_
    have h' := mul_le_mul_of_nonneg_right hgz (mul_nonneg hτ.le hT)
    nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*D^2)]
  have H := h₂ N (by omega) L hOut.2.1
  simp only [pow_zero,mul_one] at H
  have hpos := hjet 0 (by decide)
  rw [norm_iteratedFDeriv_zero] at hpos
  simp only [Function.update_eq_self] at hpos
  refine ⟨hpos.trans (hpair.trans (H.1.trans (by linarith))), ?_⟩
  have hvel : ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ (2*D^2)*T0 L := by
    apply le_of_mul_le_mul_left _ hτ
    exact (hv.trans hpair).trans_eq (by ring)
  exact hvel.trans (H.2.1.trans ((show scBf N/16 ≤ scBf N/4 by linarith).trans hfast))

end ChaosF.Proofs
