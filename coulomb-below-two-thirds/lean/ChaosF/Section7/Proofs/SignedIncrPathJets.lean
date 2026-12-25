module
public import ChaosF.Section6.Proofs.FrozenMeanConcreteJets
public import ChaosF.Section7.Proofs.SignedIncrRawSuffixRows

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs
open scoped ContDiff

/-- For a fixed launch coordinate, changing an offset moves just one
reference path. Derivatives of order j retain R^j. -/
theorem signed_incr_reference_probe_jets (Cf pad : ℝ) (hCf : 0 ≤ Cf) (hpad : 0<pad) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ}
    {T cf : ℝ}, F.Setup s P Bs T pad Cf cf N → scTau N ≤ min 1 (pad/2) →
    0 ≤ scRf N → ∀ (Zh : Config N) (ξ : Fin N → Pos) (e k : Fin N)
    (t : ℝ), t ∈ Icc s F.θ →
    let X := fun x => (F.path s (signedIncrRawProbe Zh ξ e x) k t).1
    ContDiff ℝ 2 X ∧ ∀ x, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      ‖iteratedFDeriv ℝ j X x‖  ≤  C*scRf N^j := by
  obtain ⟨D,hD,hJets⟩ := frozen_reference_jets Cf hCf
  let v := min 1 (pad/2)
  have hv : 0<v := lt_min zero_lt_one (by positivity)
  let C := max 1 (D*(1+v⁻¹))
  refine ⟨C,le_max_left _ _,?_⟩
  intro F N s P Bs T cf h hτ hR Zh ξ e k t ht
  by_cases he : k=e
  swap
  · have hEq : (fun x => (F.path s (signedIncrRawProbe Zh ξ e x) k t).1) =
        fun _ : Pos => (F.path s (shift Zh ξ) k t).1 := by
      funext x
      simp [Pred.path,signedIncrRawProbe,shift,Function.update_of_ne he]
    simp only [hEq]
    refine ⟨contDiff_const,fun x j hj _ => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply,norm_zero]
    unfold C
    positivity
  subst k
  have hs : s ∈ RepulsiveChaos.paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 1) :
      s+v*σ ∈ Icc (-pad/2) (F.E.T+pad/2) := by
    have h₀ := mul_nonneg hv.le hσ.1
    have h₁ := (mul_le_of_le_one_right hv.le hσ.2).trans (min_le_right (1:ℝ) (pad/2))
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hu : t-s ∈ Icc (0:ℝ) v := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2,h.mem.1,h.ok.length]⟩
  obtain ⟨hc,hj⟩ := hJets h.env.data h.env.flow hv (min_le_left _ _) hR hs hwin (Zh e) (t-s) hu
  rw [show s+(t-s)=t by ring] at hc hj
  simp only [Pred.path,signedIncrRawProbe,shift,Function.update_self]
  refine ⟨hc.of_le (by norm_num),?_⟩
  intro x j hj₁ hj₂
  refine (hj j hj₁ (by omega) x).trans ?_
  interval_cases j
  · rw [pow_one,pow_one,show D*v*(scRf N/v)=D*scRf N by field_simp [hv.ne']]
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right hD (le_add_of_nonneg_right (inv_nonneg.mpr hv.le))).trans (le_max_right _ _)) hR
  · rw [show D*v*(scRf N/v)^2=D*v⁻¹*scRf N^2 by field_simp [hv.ne']]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD).trans (le_max_right _ _)) (sq_nonneg _)

end ChaosF.S7
