module
public import ChaosF.Section6.Proofs.FrozenMeanBaseDerivative
public import ChaosF.Section6.Proofs.FrozenMeanReferenceJets

@[expose] public section
namespace ChaosF.Proofs
open Set Metric ChaosF.S6

/-- Vlasov position jets for the current offset. The fixed auxiliary
lag v is independent of the microscopic cutoff, preserving the full
R² bound on the second derivative. -/
theorem current_signed_reference_jets (T pad Cf cf : ℝ) (hCf : 0≤Cf)
    (v : ℝ) (hv : 0<v) (hv1 : v≤1) (hvpad : v≤pad/2) :
    ∃ H : ℝ,0≤H ∧ ∀ {F : Pred} {N : ℕ} (s : ℝ)
      (P : Prof) (Bs : ℕ→ℝ),F.Setup s P Bs T pad Cf cf N→
      scTau N≤v→scTau N≤1/32→Real.exp (max 1 Cf*scTau N)≤2→0<scRf N→
      ∀ z : Phase,∀ t∈Icc s F.θ,
      let X := frozenLeftPath F (N:=N) s z t
      ContDiff ℝ 2 X ∧ (∀ x,‖iteratedFDeriv ℝ 2 X x‖≤H*scRf N^2) ∧
        ∀ x,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16 := by
  obtain ⟨B,hB,hjets⟩ := frozen_reference_jets Cf hCf
  let H := B/v
  refine ⟨H,by positivity,?_⟩
  intro F N s P Bs hs hτv hτsmall hexp hr z t ht X
  have hsT : s∈Icc 0 T := ⟨hs.ok.start.trans hs.mem.1,by rw [←hs.time]; exact hs.mem.2.trans hs.ok.stop⟩
  have hsW : s∈paddedWindow T pad := by
    exact ⟨by linarith [hsT.1,hs.env.data.pad_pos],by linarith [hsT.2,hs.env.data.pad_pos]⟩
  have hW (σ : ℝ) (hσ : σ∈Icc (0:ℝ) 1) : s+v*σ∈Icc (-pad/2) (T+pad/2) := by
    have h₁ := mul_nonneg hv.le hσ.1
    have h₂ := mul_le_mul_of_nonneg_left hσ.2 hv.le
    exact ⟨by linarith [hsT.1,hs.env.data.pad_pos],by linarith [hsT.2]⟩
  have hlen : t-s≤scTau N := by linarith [ht.2,hs.mem.1,hs.ok.length]
  have ha : t-s∈Icc (0:ℝ) v := ⟨sub_nonneg.mpr ht.1,hlen.trans hτv⟩
  have hData := hs.env.data
  rw [hs.time] at hData
  have hFlow := hs.env.flow
  rw [hs.time] at hFlow
  obtain ⟨hj,hjB⟩ := hjets hData hFlow hv hv1 hr.le hsW hW z (t-s) ha
  have he : s+(t-s)=t := by ring
  simp only [he] at hj hjB
  have hX : ContDiff ℝ 2 X := hj.of_le (by norm_num)
  have hτ : 0≤scTau N := by unfold scTau powScale; positivity
  refine ⟨hX,?_ ,?_⟩
  · intro x
    have h := hjB 2 (by norm_num) (by norm_num) x
    exact h.trans_eq (by unfold H; field_simp <;> ring)
  · intro x
    refine (frozen_base_derivative_close s P Bs T pad Cf cf hs hexp hr hτ z t ht x
      (hX.differentiable (by norm_num) x)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hτsmall (show 0≤2*scRf N by positivity)]

end ChaosF.Proofs
