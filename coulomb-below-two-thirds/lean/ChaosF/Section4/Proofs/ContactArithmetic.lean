module
public import ChaosF.Section3.WorkDefs
public import ChaosF.Section4.Proofs.BlockCountScales
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- The two small factors in the signed scalar estimate have margins
66.5 eta and 133 eta at the largest allowed core exponent. -/
theorem contact_gain_small (N : ℕ) (hN : 1≤N) (β : ℝ) (hβ : BetaRange β) :
    likelihoodScale N ^ (1/2:ℝ) * Real.sqrt (charge N / coreRadius β N) / scW N ≤
      (N:ℝ)^(-(665:ℝ)/10000000) ∧
    likelihoodScale N * (charge N / coreRadius β N / scW N^2) ≤
      (N:ℝ)^(-(133:ℝ)/1000000) := by
  let n : ℝ := N
  have hn : 1≤n := by dsimp [n]; exact_mod_cast hN
  have hn0 : 0<n := by linarith
  have hp : likelihoodScale N=n^(100315/1000000:ℝ) := by unfold likelihoodScale eta; dsimp [n]; norm_num
  have hW : scW N=n^(-(80276:ℝ)/1000000) := by unfold scW powScale eta; dsimp [n]; norm_num
  have hq : charge N=n^(-(1:ℝ)) := by unfold RepulsiveChaos.charge; rw [Real.rpow_neg hn0.le,Real.rpow_one]
  have he : coreRadius β N=n^(-β) := rfl
  rw [hp,hW,hq,he]
  constructor
  · rw [Real.sqrt_eq_rpow,← Real.rpow_sub hn0,← Real.rpow_mul hn0.le,← Real.rpow_mul hn0.le,
      ← Real.rpow_add hn0,← Real.rpow_sub hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn
    rcases hβ with ⟨hβ1,hβ2⟩
    norm_num at *
    linarith
  · rw [← Real.rpow_sub hn0,← Real.rpow_natCast _ 2,← Real.rpow_mul hn0.le,
      ← Real.rpow_sub hn0,← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn
    rcases hβ with ⟨hβ1,hβ2⟩
    norm_num at *
    linarith

/-- The small parameter for absorption in the jump contribution, uniform
over the allowed range of core exponents and sizes of the set. -/
theorem contact_jump_small (CR : ℝ) (hCR : 1≤CR) (N : ℕ) (hN : 1≤N)
    (β k : ℝ) (hβ : BetaRange β) (hk : k≤CR*likelihoodScale N) :
    k*(charge N/coreRadius β N/scW N^2) ≤ CR*(N:ℝ)^(-(133:ℝ)/1000000) := by
  have hq : 0≤charge N := by unfold RepulsiveChaos.charge; positivity
  have he : 0≤coreRadius β N := by unfold coreRadius; positivity
  calc
    _ ≤ (CR*likelihoodScale N)*(charge N/coreRadius β N/scW N^2) :=
      mul_le_mul_of_nonneg_right hk (div_nonneg (div_nonneg hq he) (sq_nonneg _))
    _ = CR*(likelihoodScale N*(charge N/coreRadius β N/scW N^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (contact_gain_small N hN β hβ).2 (by linarith)

/-- Generic absorption of the combined, possibly simultaneous, insertion
and removal charges. -/
theorem contact_absorb (Qplus Qminus E lam : ℝ) (hplus : 0≤Qplus) (hminus : 0≤Qminus)
    (hlam : lam≤1/2) (h : Qminus ≤ Qplus + E + lam*(Qplus+Qminus)) :
    Qminus ≤ 3*Qplus+2*E := by
  have h' := mul_le_mul_of_nonneg_right hlam (add_nonneg hplus hminus)
  linarith

end ChaosF.Proofs
