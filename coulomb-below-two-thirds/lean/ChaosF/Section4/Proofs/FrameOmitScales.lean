module
public import ChaosF.Section9.LongDefs
public import ChaosF.Section4.Proofs.TrpPassN
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S9
open scoped Topology

/-- The far and projection allowances leave a strict polynomial
margin with the *single-step* pPlus budget. The stronger aggregate
contact_count is needed for regular close pairs, already in their
frozen input, not for these far rows. -/
theorem frame_omit_scales (N : ℕ) (hN : 2≤N) :
    dm N≤scd N ∧ dm N≤scTau N ∧ scd N≤2*scTau N ∧
    (N:ℝ)^(-10:ℝ)≤scH N ∧
    pPlus (scH N) N*scTau N≤3*likelihoodScale N*powScale (-80000) N ∧
    pPlus (scH N) N*(scTau N+likelihoodScale N*charge N/dm N^2)≤
      6*likelihoodScale N*powScale (-80000) N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hdm : dm N=(N:ℝ)^(-(391223*eta)) := by
    unfold dm
    rw [min_eq_right]
    · unfold S3.sc S3.eb
      congr 1
      ring
    · unfold S3.sc S3.eb scd powScale
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hτ : scTau N=(N:ℝ)^(-(100194*eta)) := by unfold scTau powScale; congr 1; norm_num [eta]
  have hq : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge; rw [Real.rpow_neg_one]
  have hrat : likelihoodScale N*charge N/dm N^2=(N:ℝ)^(-(117239*eta)) := by
    rw [trp_LS_eq,hq,hdm,←Real.rpow_add hn,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
    congr 1
    norm_num [eta] <;> ring
  obtain ⟨hplus₀,hplus⟩ := trp_pPlus_le N hN
  have htarget : 3*likelihoodScale N*powScale (-80000) N=3*(N:ℝ)^((20315:ℝ)*eta) := by
    rw [trp_LS_eq,mul_assoc]
    unfold powScale
    rw [←Real.rpow_add hn]
    congr 2
    norm_num [eta]
  have h₁ : pPlus (scH N) N*scTau N≤3*likelihoodScale N*powScale (-80000) N := by
    rw [hτ,htarget]
    calc
      _ ≤ (3*(N:ℝ)^(119251*eta))*(N:ℝ)^(-(100194*eta)) :=
        mul_le_mul_of_nonneg_right hplus (by positivity)
      _ = 3*(N:ℝ)^(19057*eta) := by rw [mul_assoc,←Real.rpow_add hn]; congr 2; norm_num [eta]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)
  have h₂ : pPlus (scH N) N*(likelihoodScale N*charge N/dm N^2)≤3*likelihoodScale N*powScale (-80000) N := by
    rw [hrat,htarget]
    calc
      _ ≤ (3*(N:ℝ)^(119251*eta))*(N:ℝ)^(-(117239*eta)) :=
        mul_le_mul_of_nonneg_right hplus (by positivity)
      _ = 3*(N:ℝ)^(2012*eta) := by rw [mul_assoc,←Real.rpow_add hn]; congr 2; norm_num [eta]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)
  have hdt : scd N≤scTau N := by unfold scd scTau powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hdmD : dm N≤scd N := min_le_left _ _
  have hτ0 : 0≤scTau N := by unfold scTau powScale; positivity
  refine ⟨hdmD,hdmD.trans hdt,hdt.trans (by linarith),?_,h₁,?_⟩
  · unfold scH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [mul_add]
    exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem frame_omit_log_absorb (K : ℝ) (hK : 0≤K) (m : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→K*logScale N^m*powScale (-80000) N≤powScale (-40000) N := by
  obtain ⟨N₀,h⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small K (40000*eta) 1 m
    (by norm_num [eta]) one_pos)
  refine ⟨N₀,?_⟩
  intro N hn h2
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : powScale (-80000) N=(N:ℝ)^(-(40000*eta))*powScale (-40000) N := by
    unfold powScale
    rw [←Real.rpow_add hp]
    congr 1
    norm_num [eta]
  rw [he,←mul_assoc]
  unfold logScale
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (h N hn) (show 0≤powScale (-40000) N by unfold powScale; positivity)

end ChaosF.Proofs
