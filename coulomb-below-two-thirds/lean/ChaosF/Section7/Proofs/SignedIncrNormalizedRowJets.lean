module

public import ChaosF.Section7.Proofs.SignedIncrPsiJets
public import ChaosF.Section7.Proofs.SignedIncrSoftDecay
public import ChaosF.Section7.Proofs.SignedIncrSoftScale

@[expose] public section
namespace ChaosF.S7
open Set
open scoped ContDiff

/-- After freezing the velocity, each positive derivative of the entire
selector row costs its inverse-cube majorant; the inverse-square
zero-order term does not enter the jet sum. -/
theorem signed_incr_normalized_row_jets (φ : ℝ → ℝ) (hφ : RadialCutoff φ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ rf rv v : ℝ, 1 ≤ rf → 1 ≤ rv → v ∈ Icc (0:ℝ) 1 →
      let Ψ := fun z : Pos => φ (‖z‖/rf)+(1-φ (‖z‖/rf))*φ (‖z‖/rv)*v
      let K := fun z : Pos => (1+‖z‖^2)^(-(3/2:ℝ))+Ψ z*(1+‖z‖^2)^(-(1:ℝ))
      ContDiff ℝ 2 K ∧ ∀ (x X : Pos), ‖x-X‖ ≤ B → ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        ‖iteratedFDeriv ℝ j K x‖ ≤ C*(1+‖X‖)^(-(3:ℝ)) := by
  obtain ⟨C,hC,hΨ⟩ := signed_incr_psi_jets φ hφ B hB
  let c₂ := (2*(1+B)^2)^(1:ℝ)
  let c₃ := (2*(1+B)^2)^(3/2:ℝ)
  have hc₂ : 0 ≤ c₂ := by unfold c₂; positivity
  have hc₃ : 0 ≤ c₃ := by unfold c₃; positivity
  let L := 18*c₃+10*c₃+20*C*c₃+C*c₂
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro rf rv v hrf hrv hv
  let Ψ := fun z : Pos => φ (‖z‖/rf)+(1-φ (‖z‖/rf))*φ (‖z‖/rv)*v
  let H := fun z : Pos => (1+‖z‖^2)^(-(3/2:ℝ))
  let G := fun z : Pos => (1+‖z‖^2)^(-(1:ℝ))
  let P := fun z => Ψ z*G z
  let K := fun z => H z+P z
  obtain ⟨hΨc,hΨ₀,hΨ'⟩ := hΨ rf rv v hrf hrv hv
  have hHc : ContDiff ℝ 2 H := (signed_incr_soft_radial_jets (3/2) (by norm_num)).1
  have hGc : ContDiff ℝ 2 G := (signed_incr_soft_radial_decay 1 (by norm_num)).1
  have hPc : ContDiff ℝ 2 P := hΨc.mul hGc
  refine ⟨hHc.add hPc,?_⟩
  intro x X hx j hj hj'
  let W := 1+‖X‖
  let w := W^(-(3:ℝ))
  let w₂ := W^(-(2:ℝ))
  have hW : 0<W := by unfold W; positivity
  have hW₁ : 1 ≤ W := by unfold W; linarith [norm_nonneg X]
  have hw : 0 ≤ w := by unfold w; positivity
  have hw₂ : 0 ≤ w₂ := by unfold w₂; positivity
  obtain ⟨hH₀,hH₁,hH₂⟩ := signed_incr_soft_radial_near (3/2) B (by norm_num) hB x X hx
  obtain ⟨hG₀,_,_⟩ := signed_incr_soft_radial_near 1 B (by norm_num) hB x X hx
  obtain ⟨hG₁,hG₂⟩ := (signed_incr_soft_radial_decay 1 (by norm_num)).2 x
  have e₃ : -(2*(3/2:ℝ)) = -(3:ℝ) := by norm_num
  have e₂ : -(2*(1:ℝ)) = -(2:ℝ) := by norm_num
  rw [e₃] at hH₀ hH₁ hH₂
  rw [e₂] at hG₀
  have hn₀ : ‖G x‖ ≤ c₂*w₂ := by
    rw [Real.norm_of_nonneg (by unfold G; positivity)]
    exact hG₀
  have hwG : (1+‖x‖^2)^(-(1:ℝ)-1/2) ≤ c₃*w := by
    rw [show (-(1:ℝ)-1/2)=-(3/2:ℝ) by norm_num]
    exact hH₀
  have hn₁ : ‖iteratedFDeriv ℝ 1 G x‖ ≤ 2*c₃*w := by
    rw [norm_iteratedFDeriv_one]
    exact hG₁.trans (by nlinarith)
  have hn₂ : ‖iteratedFDeriv ℝ 2 G x‖ ≤ 10*c₃*w := hG₂.trans (by nlinarith)
  have hHX : ‖iteratedFDeriv ℝ j H x‖ ≤ 18*c₃*w := by
    interval_cases j
    · have ha : ‖fderiv ℝ H x‖ ≤ (2*(3/2:ℝ))*c₃*w := hH₁
      rw [norm_iteratedFDeriv_one]
      exact ha.trans (by nlinarith [mul_nonneg hc₃ hw])
    · have ha : ‖iteratedFDeriv ℝ 2 H x‖ ≤ (2*(3/2:ℝ)+4*(3/2)*(3/2+1))*c₃*w := hH₂
      exact ha.trans (by norm_num)
  have hΨn : ‖Ψ x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hΨ₀ x).1]; exact (hΨ₀ x).2
  have hΨ₁ := hΨ' x X hx 1 (by norm_num) (by norm_num)
  have hΨ₂ := hΨ' x X hx 2 (by norm_num) (by norm_num)
  obtain ⟨hP₁,hP₂⟩ := signed_incr_twojet_product Ψ G hΨc hGc x 1 (C/W) (C/W)
    (c₂*w₂) (2*c₃*w) (10*c₃*w) hΨn hΨ₁ hΨ₂ hn₀ hn₁ hn₂
  have hCdiv : C/W ≤ C := div_le_self hC hW₁
  have hwrel : (C/W)*(c₂*w₂) = C*c₂*w := by
    unfold w₂ w
    rw [div_eq_mul_inv,←Real.rpow_neg_one,show C*W^(-1:ℝ)*(c₂*W^(-2:ℝ))=
      C*c₂*(W^(-1:ℝ)*W^(-2:ℝ)) by ring,←Real.rpow_add hW]
    norm_num
  have hPX : ‖iteratedFDeriv ℝ j P x‖ ≤ (10*c₃+20*C*c₃+C*c₂)*w := by
    interval_cases j
    · refine hP₁.trans ?_
      rw [hwrel]
      nlinarith [mul_nonneg hc₃ hw,mul_nonneg hC (mul_nonneg hc₃ hw)]
    · refine hP₂.trans ?_
      rw [hwrel]
      have hh := mul_le_mul_of_nonneg_right hCdiv (show 0 ≤ c₃*w by positivity)
      nlinarith [mul_nonneg hC (mul_nonneg hc₃ hw)]
  have hcast : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj'
  change ‖iteratedFDeriv ℝ j K x‖ ≤ L*w
  change ‖iteratedFDeriv ℝ j (H+P) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hHc.of_le hcast).contDiffAt (hPc.of_le hcast).contDiffAt]
  exact (norm_add_le _ _).trans ((add_le_add hHX hPX).trans_eq (by unfold L; ring))

end ChaosF.S7
