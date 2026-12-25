module
public import ChaosF.Setting.Scales
public import RepulsiveChaos.Step.Rest.Scales
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs
open Filter Classical
open scoped Topology

noncomputable def frameOmitHC (h : ℝ) (N : ℕ) : ℝ :=
  min h (scD N * scW N ^ (-(2/3:ℝ)))
noncomputable def frameOmitMuPlus (h : ℝ) (N : ℕ) : ℝ := 1+h/frameOmitHC h N
noncomputable def frameOmitPPlus (h : ℝ) (N : ℕ) : ℝ := likelihoodScale N*frameOmitMuPlus h N
noncomputable def frameOmitDm (N : ℕ) : ℝ := min (scd N) ((N:ℝ)^(-391223*eta))

/- The step allowance is a numerical estimate. Keep the direct proof
here to avoid importing the whole triple-sum probability chain. -/
theorem frame_omit_h_eq (N : ℕ) : scH N = (N : ℝ) ^ (-(260880 * eta)) := by
  unfold scH powScale; congr 1; push_cast; ring

theorem frame_omit_p_eq (N : ℕ) : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := by
  rw [likelihoodScale_eq]; unfold powScale; norm_num

theorem frame_omit_eta_pos : 0 < eta := by norm_num [eta]

/-- `p_+ ≤ 2 N^{119251 η}` and `p_+ ≥ 0` at the height `h = scH N`. -/
theorem frame_omit_pplus_num_le (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ frameOmitPPlus (scH N) N ∧ frameOmitPPlus (scH N) N ≤ 3 * (N : ℝ) ^ (119251 * eta) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hxdef
  have hH : scH N = x ^ (-(260880 * eta)) := frame_omit_h_eq N
  have hXe : scD N * scW N ^ (-(2 / 3 : ℝ)) = x ^ (-(1 / 3 : ℝ) + (2 / 3) * (80276 * eta)) := by
    unfold scD scW powScale
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1; push_cast; ring
  have hratio : scH N / (scD N * scW N ^ (-(2 / 3 : ℝ))) = x ^ (18936 * eta) := by
    rw [hH, hXe, ← Real.rpow_sub hx0]
    congr 1; norm_num [eta]
  have hHpos : 0 < scH N := by rw [hH]; exact Real.rpow_pos_of_pos hx0 _
  have hXpos : 0 < scD N * scW N ^ (-(2 / 3 : ℝ)) := by
    unfold scD scW powScale; positivity
  have hLpos : 0 < likelihoodScale N := by rw [frame_omit_p_eq]; exact Real.rpow_pos_of_pos hx0 _
  have hone : 1 ≤ x ^ (18936 * eta) := Real.one_le_rpow hx1 (by have := frame_omit_eta_pos; positivity)
  have hhc : 0 < frameOmitHC (scH N) N := lt_min hHpos hXpos
  have hmu0 : 0 ≤ frameOmitMuPlus (scH N) N := by
    unfold frameOmitMuPlus; have : 0 ≤ scH N / frameOmitHC (scH N) N := div_nonneg hHpos.le hhc.le
    linarith
  have hmu : frameOmitMuPlus (scH N) N ≤ 3 * x ^ (18936 * eta) := by
    unfold frameOmitMuPlus frameOmitHC
    have hr : scH N / min (scH N) (scD N * scW N ^ (-(2 / 3 : ℝ))) ≤
        1 + scH N / (scD N * scW N ^ (-(2 / 3 : ℝ))) := by
      rcases min_cases (scH N) (scD N * scW N ^ (-(2 / 3 : ℝ))) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · rw [div_self hHpos.ne']
        have : 0 ≤ scH N / (scD N * scW N ^ (-(2 / 3 : ℝ))) := div_nonneg hHpos.le hXpos.le
        linarith
      · linarith
    rw [hratio] at hr
    linarith
  have hp : likelihoodScale N = x ^ (100315 * eta) := frame_omit_p_eq N
  constructor
  · unfold frameOmitPPlus; exact mul_nonneg hLpos.le hmu0
  · unfold frameOmitPPlus
    rw [hp]
    calc x ^ (100315 * eta) * frameOmitMuPlus (scH N) N ≤ x ^ (100315 * eta) * (3 * x ^ (18936 * eta)) :=
          mul_le_mul_of_nonneg_left hmu (Real.rpow_nonneg hx0.le _)
      _ = 3 * (x ^ (100315 * eta) * x ^ (18936 * eta)) := by ring
      _ = 3 * x ^ (119251 * eta) := by
          rw [← Real.rpow_add hx0, show 100315 * eta + 18936 * eta = 119251 * eta by ring]

/-- The far and projection allowances leave a strict polynomial
margin with the *single-step* frameOmitPPlus budget. The stronger aggregate
contact_count is needed for regular close pairs, already in their
frozen input, not for these far rows. -/
theorem frame_omit_scales_num (N : ℕ) (hN : 2≤N) :
    frameOmitDm N≤scd N ∧ frameOmitDm N≤scTau N ∧ scd N≤2*scTau N ∧
    (N:ℝ)^(-10:ℝ)≤scH N ∧
    frameOmitPPlus (scH N) N*scTau N≤3*likelihoodScale N*powScale (-80000) N ∧
    frameOmitPPlus (scH N) N*(scTau N+likelihoodScale N*charge N/frameOmitDm N^2)≤
      6*likelihoodScale N*powScale (-80000) N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hdm : frameOmitDm N=(N:ℝ)^(-(391223*eta)) := by
    unfold frameOmitDm
    rw [min_eq_right]
    · congr 1
      ring
    · unfold scd powScale
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hτ : scTau N=(N:ℝ)^(-(100194*eta)) := by unfold scTau powScale; congr 1; norm_num [eta]
  have hq : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge; rw [Real.rpow_neg_one]
  have hrat : likelihoodScale N*charge N/frameOmitDm N^2=(N:ℝ)^(-(117239*eta)) := by
    rw [frame_omit_p_eq,hq,hdm,←Real.rpow_add hn,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
    congr 1
    norm_num [eta]
  obtain ⟨hplus₀,hplus⟩ := frame_omit_pplus_num_le N hN
  have htarget : 3*likelihoodScale N*powScale (-80000) N=3*(N:ℝ)^((20315:ℝ)*eta) := by
    rw [frame_omit_p_eq,mul_assoc]
    unfold powScale
    rw [←Real.rpow_add hn]
    congr 2
    norm_num [eta]
  have h₁ : frameOmitPPlus (scH N) N*scTau N≤3*likelihoodScale N*powScale (-80000) N := by
    rw [hτ,htarget]
    calc
      _ ≤ (3*(N:ℝ)^(119251*eta))*(N:ℝ)^(-(100194*eta)) :=
        mul_le_mul_of_nonneg_right hplus (by positivity)
      _ = 3*(N:ℝ)^(19057*eta) := by rw [mul_assoc,←Real.rpow_add hn]; congr 2; norm_num [eta]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)
  have h₂ : frameOmitPPlus (scH N) N*(likelihoodScale N*charge N/frameOmitDm N^2)≤3*likelihoodScale N*powScale (-80000) N := by
    rw [hrat,htarget]
    calc
      _ ≤ (3*(N:ℝ)^(119251*eta))*(N:ℝ)^(-(117239*eta)) :=
        mul_le_mul_of_nonneg_right hplus (by positivity)
      _ = 3*(N:ℝ)^(2012*eta) := by rw [mul_assoc,←Real.rpow_add hn]; congr 2; norm_num [eta]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)
  have hdt : scd N≤scTau N := by unfold scd scTau powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hdmD : frameOmitDm N≤scd N := min_le_left _ _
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
