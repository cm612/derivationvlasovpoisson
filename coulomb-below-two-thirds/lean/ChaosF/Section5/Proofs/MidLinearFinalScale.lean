module
public import ChaosF.Section5.Proofs.MidLinearTailScale

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

theorem mid_linear_final_absorb (Cg Cw d₀ : ℝ) (hCg : 0≤Cg) (hCw : 0≤Cw) (hd₀ : 0<d₀) :
    ∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      let L := (likelihoodScale N*scH N)*(N:ℝ)^(-1000*eta)
      let ε := (N:ℝ)^(-100:ℤ)
      let T := 40*(1+Cg)*(1+Cw)*(N:ℝ)^4
      let δ := (N:ℝ)^(-d₀)*(likelihoodScale N*scH N)
      8*(L+2*ε*T)+Cg*δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧
      8*L+16*ε*T+2*δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧
      δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  let d := min d₀ (1000*eta)/2
  have hd : 0<d := div_pos (lt_min hd₀ (by norm_num [eta])) (by norm_num)
  let D := 40*(1+Cg)*(1+Cw)
  let C := 10+16*D+Cg
  have hC : 0<C := by unfold C D; positivity
  obtain ⟨Na,hNa⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C d 1 0 hd one_pos)
  refine ⟨d,hd,Na,?_⟩
  intro N hNN hN L ε T δ
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  let E := (likelihoodScale N*scH N)*(N:ℝ)^(-(2*d))
  have hE : 0≤E := by unfold E; positivity
  have hd₀' : 2*d≤d₀ := by unfold d; linarith [min_le_left d₀ (1000*eta)]
  have hη : 2*d≤1000*eta := by unfold d; linarith [min_le_right d₀ (1000*eta)]
  have hL : L≤E := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
  have hδ : δ≤E := by
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (show -d₀≤-(2*d) by linarith)) (by positivity)).trans_eq (by unfold E; ring)
  have hε : ε*T≤D*E := by
    have he : ε*T=D*(N:ℝ)^(-96:ℤ) := by
      unfold ε T D
      calc
        _ = 40*(1+Cg)*(1+Cw)*((N:ℝ)^(-100:ℤ)*(N:ℝ)^(4:ℤ)) := by ring_nf; rfl
        _ = _ := by rw [←zpow_add₀ hn.ne']; norm_num
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by unfold D; positivity)
    unfold E likelihoodScale scH powScale
    rw [←Real.rpow_intCast,←Real.rpow_add hn,←Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta] at hη ⊢
    linarith only [hη]
  have hAbs : C*E≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
    have h := hNa N hNN
    simp only [pow_zero,mul_one] at h
    unfold E
    rw [show (N:ℝ)^(-(2*d))=(N:ℝ)^(-d)*(N:ℝ)^(-d) from by rw [←Real.rpow_add hn]; congr 1; ring]
    calc _ = (C*(N:ℝ)^(-d))*((N:ℝ)^(-d)*(likelihoodScale N*scH N)) := by ring
         _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (show 0≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) by positivity)
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ hAbs
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0≤(8:ℝ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hε (show 0≤(16:ℝ) by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left hδ hCg
    unfold C
    nlinarith only [h₁,h₂,h₃,hE]
  · apply le_trans _ hAbs
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0≤(8:ℝ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hε (show 0≤(16:ℝ) by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left hδ (show 0≤(2:ℝ) by norm_num)
    unfold C
    nlinarith only [h₁,h₂,h₃,mul_nonneg hCg hE]
  · have hC1 : 1≤C := by unfold C D; nlinarith [mul_nonneg (show 0≤1+Cg by linarith) (show 0≤1+Cw by linarith)]
    exact hδ.trans ((le_mul_of_one_le_left hE hC1).trans hAbs)

end ChaosF.Proofs
