module

public import ChaosF.Section6.Proofs.OffsetDensity

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6 ChaosF.Proofs

/-- The actual conditional law has a uniformly bounded density supported
in the unit ball, with its pointwise error relative to the fixed bump. -/
theorem signed_incr_offset_density (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C B : ℝ, 0<C ∧ 0≤B ∧ ∃ N₀ : ℕ, ∀ {F : Pred} {N : ℕ} {s : ℝ}, N₀≤N →
      F.Setup s P Bs T pad Cf cf N → ∀ z : Phase,
      let p := F.offDens N s z
      IsProbabilityMeasure (F.offLaw N s z) ∧ Measurable p ∧
      (∀ x, 0 ≤ p x ∧ p x ≤ B) ∧ (∀ x, 1<‖x‖ → p x=0) ∧
      (∀ x, |p x-P.ψ x| ≤ C*scRf N*P.ψ x) := by
  obtain ⟨C,hC,N₀,hden⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:Pos) 1).exists_bound_of_continuousOn hP.ψ.smooth.continuous.continuousOn
  let A' := max 0 A
  have hA' : 0≤A' := le_max_left _ _
  have hψ (x : Pos) : P.ψ x ≤ A' := by
    by_cases hx : x∈closedBall (0:Pos) 1
    · exact (le_abs_self _).trans ((hA x hx).trans (le_max_right _ _))
    · rw [hP.ψ.support x (by simpa [mem_closedBall,dist_zero_right] using hx)]
      exact hA'
  refine ⟨C,(1+C)*A',hC,by positivity,N₀,?_⟩
  intro F N s hn h z
  have hm := hden F N s hn h
  have hz := hm.2.2.2 z
  have hp : F.P.ψ = P.ψ := congrArg Prof.ψ h.prof
  have hs : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],
      by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hgc := od_slice_cont h.env.data hs
  have hcn : Continuous (F.offDens N s z) := by
    unfold Pred.offDens
    rw [hp]
    exact (hP.ψ.smooth.continuous.mul (od_shift_cont hgc _ z)).div_const _
  have hpos (x : Pos) : 0≤F.offDens N s z x := by
    unfold Pred.offDens
    rw [hp]
    exact div_nonneg (mul_nonneg (hP.ψ.nonneg _) (h.env.data.positive s hs _).le) hz.1.le
  have hR : scRf N≤1 := (od_scRf_bounds (show 1≤N by have := h.two; omega)).2
  refine ⟨hm.2.1 z,hcn.measurable,fun x => ⟨hpos x,?_⟩,?_,hz.2.2.2⟩
  · have hx := (le_abs_self _).trans (hz.2.2.2 x)
    have hh : C*scRf N*P.ψ x ≤ C*P.ψ x :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hR) (hP.ψ.nonneg x)
    calc
      F.offDens N s z x ≤ (1+C)*P.ψ x := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hψ x) (by positivity)
  · intro x hx
    unfold Pred.offDens
    rw [hp,hP.ψ.support x hx,zero_mul,zero_div]

end ChaosF.S7
