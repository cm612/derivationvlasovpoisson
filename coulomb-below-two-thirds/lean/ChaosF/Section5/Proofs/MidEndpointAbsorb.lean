module
public import ChaosF.Section5.Proofs.MidEndpointErrorPrice
public import ChaosF.Section5.Proofs.MidEndpointRefDefs

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

/-- Two absorptions: first unify the reference and weighted-error
budgets, including the quadratic backward transfer, then pay the
logarithmic shell constant. -/
theorem mid_endpoint_absorb (Cr Cl CB Cs dr dw : ℝ) (kr ml ms : ℕ)
    (hCr : 0<Cr) (hCB : 0<CB) (hCs : 0<Cs) (hdr : 0<dr) (hdw : 0<dw) :
    ∃ d₀ d : ℝ,0<d₀ ∧ 0<d ∧ d₀≤dr ∧ d₀≤dw ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      let δ₀ := (N:ℝ)^(-d₀)*(likelihoodScale N*scH N)
      CB*((N:ℝ)^(-dw)*(likelihoodScale N*scH N)+4*(Cr*logScale N^kr)*(max 1 Cl*logScale N^ml)*(likelihoodScale N*scH N)*(N:ℝ)^(-1/60:ℝ))≤δ₀ ∧
      Cs*((1+Cr)*logScale N^kr)^ms*δ₀≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  let d₀ := min dr (min dw (1/60))/2
  have hd₀ : 0<d₀ := div_pos (lt_min hdr (lt_min hdw (by norm_num))) (by norm_num)
  have h₁ : 2*d₀≤dr := by unfold d₀; linarith [min_le_left dr (min dw (1/60))]
  have h₂ : 2*d₀≤dw := by unfold d₀; linarith [(min_le_left dw (1/60:ℝ)),min_le_right dr (min dw (1/60))]
  have h₃ : 2*d₀≤1/60 := by unfold d₀; linarith [(min_le_right dw (1/60:ℝ)),min_le_right dr (min dw (1/60))]
  let d := d₀/2
  have hd : 0<d := by unfold d; positivity
  obtain ⟨Ne,hNe⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (CB*(1+4*Cr*max 1 Cl)) d₀ 1 (kr+ml) hd₀ one_pos)
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (Cs*(1+Cr)^ms) d 1 (kr*ms) hd one_pos)
  refine ⟨d₀,d,hd₀,hd,by linarith,by linarith,Ne+Ns,?_⟩
  intro N hNN hN δ₀
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hl := mid_logScale_one_le N hN
  let p := likelihoodScale N*scH N
  have hp : 0≤p := by unfold p likelihoodScale scH powScale; positivity
  have hW : (N:ℝ)^(-dw)≤(N:ℝ)^(-(2*d₀)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hT : (N:ℝ)^(-1/60:ℝ)≤(N:ℝ)^(-(2*d₀)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hl' : 1≤logScale N^(kr+ml) := one_le_pow₀ hl
  have hA : CB*(1+4*Cr*max 1 Cl)*logScale N^(kr+ml)*(N:ℝ)^(-d₀)≤1 := by
    simpa only [logScale,mul_assoc,neg_mul] using hNe N (by omega)
  have hB : Cs*(1+Cr)^ms*logScale N^(kr*ms)*(N:ℝ)^(-d)≤1 := by
    simpa only [logScale,mul_assoc,neg_mul] using hNs N (by omega)
  constructor
  · calc
      _ ≤ CB*((N:ℝ)^(-(2*d₀))*p+4*(Cr*logScale N^kr)*(max 1 Cl*logScale N^ml)*p*(N:ℝ)^(-(2*d₀))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hW hp) (mul_le_mul_of_nonneg_left hT (by positivity))) hCB.le
      _ ≤ CB*(1+4*Cr*max 1 Cl)*logScale N^(kr+ml)*(N:ℝ)^(-(2*d₀))*p := by
        rw [pow_add]
        have h := mul_le_mul_of_nonneg_right hl' (show 0≤CB*(N:ℝ)^(-(2*d₀))*p by positivity)
        rw [pow_add] at h
        nlinarith only [h]
      _ = (CB*(1+4*Cr*max 1 Cl)*logScale N^(kr+ml)*(N:ℝ)^(-d₀))*δ₀ := by
        unfold δ₀ p
        rw [show (N:ℝ)^(-(2*d₀))=(N:ℝ)^(-d₀)*(N:ℝ)^(-d₀) from by rw [←Real.rpow_add hn]; congr 1; ring]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by unfold δ₀; positivity) hA
  · calc
      _ = (Cs*(1+Cr)^ms*logScale N^(kr*ms)*(N:ℝ)^(-d))*((N:ℝ)^(-d)*p) := by
        unfold δ₀
        rw [mul_pow,←pow_mul,show (N:ℝ)^(-d₀)=(N:ℝ)^(-d)*(N:ℝ)^(-d) from by rw [←Real.rpow_add hn]; congr 1; unfold d; ring]
        unfold p
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hB

end ChaosF.Proofs
