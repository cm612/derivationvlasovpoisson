module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryChart
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryInitialDensity

/-! # Transport preserves a frequency-uniform lower density on a fixed compact -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric CoulombCutoff

theorem fixed_oscillatory_density_on {T K L c F R : ℝ} {g : Phase→ℝ}
    (hT : 0≤T) (hT₁ : T≤1) (hK : 0≤K) (hc : 0<c) (hF : 0≤F)
    (P : FiniteOscillatoryChart T K L g)
    (hG : ∀ z,c*Real.exp (-japaneseBracket z)≤g z∧g z≤F*Real.exp (-japaneseBracket z)) :
    (∀ z,g z≤F) ∧
      ∀ t∈fixedTimeInterval T,∀ z∈closedBall (0:Phase) R,
        c*Real.exp (-(1+4*vlasovRadius 1 K R))≤P.f t z := by
  refine ⟨fun z=>(hG z).2.trans ?_,?_⟩
  · exact mul_le_of_le_one_right hF (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (japaneseBracket_pos z).le))
  intro t ht z hz
  have hz' : ‖z‖≤R := (mem_closedBall_zero_iff.mp hz)
  have hFlow := (isVlasovCharacteristic_iff 1 P.f P.φ).mp P.characteristic
  have hAt : ∀ r∈Icc (-(1:ℝ)) 1,HasDerivAt (fun u=>P.φ u t z)
      ((P.φ r t z).2,selfField 1 P.f r ((P.φ r t z).1)) r :=
    fun r _=>hFlow.deriv t z r
  have hRadius := norm_le_vlasovRadius (T:=1) (ρ:=R) (s:=t) (t:=0) (by norm_num) hK hAt
    (fun r _=>by rw [←w1_riesz_coulomb_field]; exact (P.caps r _).2.1)
    ⟨by linarith [ht.1],ht.2.trans hT₁⟩ (by norm_num) (by rw [hFlow.self]; exact hz')
  have hJ : japaneseBracket (P.φ 0 t z)≤1+4*vlasovRadius 1 K R := by
    have hf := (w1_jb_norm_comparison (P.φ 0 t z)).2
    have hr : 0≤vlasovRadius 1 K R := (norm_nonneg _).trans hRadius
    linarith
  rw [P.transport t ht z]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hJ)) hc.le).trans (hG _).1

end RieszChaos.ProofsB
