module
public import ChaosF.Section5.Proofs.FuturePriceBinHit

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3

/-- An issuing relative-speed cutoff on the measurable visit kernel.
It preserves symmetry and makes the mixed velocity-bin tests applicable. -/
noncomputable def futureVisitMask (E : Env) (t₀ H r v b U : ℝ) (x y : Phase) : ℝ :=
  if max b ‖x.2-y.2‖≤U then futureOneKernel E t₀ H r v false false x y else 0

theorem future_visit_mask_facts {E : Env} {pad Cf cf t₀ H : ℝ} (hE : E.Good pad Cf cf)
    (ht₀ : t₀∈paddedWindow E.T pad) (hH : 0≤H)
    (hW : ∀ w∈Icc (-H) H,t₀+w∈paddedWindow E.T pad) (r v b U : ℝ) :
    Measurable (Function.uncurry (futureVisitMask E t₀ H r v b U)) ∧
      (∀ x y,futureVisitMask E t₀ H r v b U x y=futureVisitMask E t₀ H r v b U y x) ∧
      (∀ x y,0≤futureVisitMask E t₀ H r v b U x y ∧ futureVisitMask E t₀ H r v b U x y≤futureOneKernel E t₀ H r v false false x y) ∧
      ∀ x y,U<max b ‖x.2-y.2‖ → futureVisitMask E t₀ H r v b U x y=0 := by
  have h := future_one_kernel_facts hE ht₀ hH hW r v false false
  refine ⟨?_,?_,?_,?_⟩
  · exact Measurable.ite (measurableSet_le (measurable_const.max (measurable_fst.snd.sub measurable_snd.snd).norm) measurable_const)
      h.1 measurable_const
  · intro x y
    unfold futureVisitMask
    rw [norm_sub_rev x.2 y.2,h.2.1 x y]
  · intro x y
    unfold futureVisitMask
    split
    · exact ⟨(h.2.2 _ _).1,le_rfl⟩
    · exact ⟨le_rfl,(h.2.2 _ _).1⟩
  · intro x y hxy
    exact if_neg (not_le.mpr hxy)

/-- Domination of the nonconstant part of the actual visit weight.
The bound uses enlarged time window 2τ so genuine hits at its original
end τ have room to dwell. -/
theorem future_visit_dom {E : Env} {pad Cf cf t₀ τ r v b U A v₀ v₁ C : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hτ : 0<τ) (hr : 0<r) (hv : 0<v) (hA : 1≤A)
    (hW : ∀ w∈Icc (-(2*τ)) (2*τ),t₀+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(2*τ)≤1/21) (hrv : A*r≤v) (hroom : A*r/(4*v)≤τ)
    (hv₀ : 0≤v₀) (hv₁ : v₀≤v₁) (hvτ : v₁≤τ) (hC : 0≤C)
    (x y : Phase) (hcap : max b ‖x.2-y.2‖≤U)
    (hspeed : ∀ t∈Icc 0 τ,‖(ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2‖≤v) :
    let I := τ*r^2+r⁻¹*∫ t in v₀..v₁,if ‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t y).1‖≤A*r then
      min 1 (r/v₁)+min 1 (r+‖(ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2‖) else 0
    I≤C →
    I≤τ*r^2+C*futureVisitMask E t₀ (2*τ) (A*r) v b U x y := by
  intro I hI
  by_cases hhit : ∃ s∈Icc v₀ v₁,‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s y).1‖≤A*r
  · obtain ⟨s,hs,hxs⟩ := hhit
    have hs' : s∈Icc 0 τ := Icc_subset_Icc hv₀ hvτ hs
    have hj := future_one_hit hE ht₀ (by positivity : 0≤2*τ) hW hsm (by positivity : 0<A*r) hv hrv hs'.1
      (by linarith [hs'.2,hroom]) false false x y (by simpa using hxs) (by simpa using hspeed s hs')
    unfold futureVisitMask
    rw [if_pos hcap,hj,mul_one]
    exact hI.trans (le_add_of_nonneg_left (by positivity))
  · have hNo (t : ℝ) (ht : t∈Icc v₀ v₁) : ¬ ‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t y).1‖≤A*r :=
      fun hh=>hhit ⟨t,ht,hh⟩
    have hz : (∫ t in v₀..v₁,if ‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t y).1‖≤A*r then
      min 1 (r/v₁)+min 1 (r+‖(ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2‖) else 0)=0 := by
      calc
        _ = ∫ _ in v₀..v₁,(0:ℝ) := by
          apply intervalIntegral.integral_congr; intro t ht
          rw [uIcc_of_le hv₁] at ht
          exact if_neg (hNo t ht)
        _ = _ := by simp
    unfold I
    rw [hz,mul_zero,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hC (by unfold futureVisitMask futureOneKernel; split <;> first | positivity | (split <;> norm_num)))

end ChaosF.Proofs
