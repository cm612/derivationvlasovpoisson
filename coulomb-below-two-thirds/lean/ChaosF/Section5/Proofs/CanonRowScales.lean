module
public import ChaosF.Section5.Proofs.AvgScaleArithmetic
public import ChaosF.Section5.Proofs.AvgShellMoments

@[expose] public section
namespace ChaosF.Proofs
open Set Filter CoulombCutoff RepulsiveChaos

noncomputable def canonR (N : ℕ) : ℝ := (N:ℝ)^(-(1/5:ℝ))

/-- The small/large split lies strictly between the smoothing radius and
the top averaging scale. -/
theorem canonR_window : ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
    scRho N≤canonR N ∧ 2*canonR N≤scTau N := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 2 (99806*eta) 1 0 (by norm_num [eta]) one_pos)
  refine ⟨N₀,?_⟩
  intro N hN h2
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [scRho,powScale,canonR,eta]),?_⟩
  have h := hN₀ N hN
  simp only [pow_zero,mul_one] at h
  have h' := mul_le_mul_of_nonneg_right h (show 0≤scTau N by unfold scTau powScale; positivity)
  have he : (N:ℝ)^(-(99806*eta))*scTau N=canonR N := by
    unfold scTau powScale canonR
    rw [← Real.rpow_add hn]
    congr 1
    norm_num [eta]
  rw [mul_assoc,he,one_mul] at h'
  exact h'

lemma canon_hc_exact (N : ℕ) (hN : 2≤N) :
    hc (scH N) N= (N:ℝ)^(-279816*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  unfold hc scD scW scH powScale
  rw [← Real.rpow_mul hn.le,← Real.rpow_add hn]
  have he : -(1/3:ℝ)+((-80276:ℤ):ℝ)*eta* (-(2/3:ℝ)) = -279816*eta := by norm_num [eta]
  rw [he,min_eq_right]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

theorem canon_row_scales (N : ℕ) (hN : 2≤N) :
    let p := likelihoodScale N
    let q := charge N
    let τ := scTau N
    let h := scH N
    let ρ := scRho N
    let R := canonR N
    let μ := muPlus h N
    (1/2:ℝ)*(N:ℝ)^(-279816*eta)≤h/μ ∧
      pPlus h N≤2*(N:ℝ)^(119251*eta) ∧
      q/ρ+τ*R≤2*(N:ℝ)^(-300194*eta) ∧
      Real.sqrt (p*q*τ)≤(N:ℝ)^(-400000*eta) ∧
      pPlus h N*q/R≤2*(N:ℝ)^(-400000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have he := canon_hc_exact N hN
  have hquot : scH N/hc (scH N) N=(N:ℝ)^(18936*eta) := by
    rw [he,scH,powScale,← Real.rpow_sub hn]
    congr 1
    norm_num [eta]
  have hμ : muPlus (scH N) N≤2*(N:ℝ)^(18936*eta) := by
    unfold muPlus
    rw [hquot]
    linarith [Real.one_le_rpow hn1 (by norm_num [eta] : 0≤18936*eta)]
  have hμp : 0<muPlus (scH N) N := by unfold muPlus; rw [hquot]; positivity
  have h1 : (1/2:ℝ)*(N:ℝ)^(-279816*eta)≤scH N/muPlus (scH N) N := by
    calc
      _ = scH N/(2*(N:ℝ)^(18936*eta)) := by
        rw [show scH N/(2*(N:ℝ)^(18936*eta)) = (1/2:ℝ)*(scH N/(N:ℝ)^(18936*eta)) by ring,scH,powScale,← Real.rpow_sub hn]
        congr 2
        norm_num [eta]
      _ ≤ _ := div_le_div_of_nonneg_left (by unfold scH powScale; positivity) hμp hμ
  have h2 : pPlus (scH N) N≤2*(N:ℝ)^(119251*eta) := by
    unfold pPlus
    refine (mul_le_mul_of_nonneg_left hμ (by unfold likelihoodScale; positivity)).trans_eq ?_
    rw [likelihoodScale_eq,powScale]
    push_cast
    rw [show (N:ℝ)^(100315*eta)*(2*(N:ℝ)^(18936*eta)) =
      2*((N:ℝ)^(100315*eta)*(N:ℝ)^(18936*eta)) by ring,← Real.rpow_add hn]
    congr 2
    norm_num [eta]
  refine ⟨h1,h2,?_,?_,?_⟩
  ·
    have hq : charge N/scRho N≤(N:ℝ)^(-300194*eta) := by
      rw [charge,scRho,powScale,← Real.rpow_neg_one,← Real.rpow_sub hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hτR : scTau N*canonR N=(N:ℝ)^(-300194*eta) := by
      unfold scTau canonR powScale
      rw [← Real.rpow_add hn]
      congr 1
      norm_num [eta]
    rw [hτR]
    linarith
  ·
    rw [likelihoodScale_eq,charge,scTau,powScale,powScale,← Real.rpow_neg_one,← Real.rpow_add hn,← Real.rpow_add hn,
      Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  ·
    have hp := mul_le_mul_of_nonneg_right h2 (show 0≤charge N by unfold charge; positivity)
    have hR : 0<canonR N := Real.rpow_pos_of_pos hn _
    refine (div_le_div_of_nonneg_right hp hR.le).trans ?_
    rw [charge,canonR,← Real.rpow_neg_one,show 2*(N:ℝ)^(119251*eta)*(N:ℝ)^(-1:ℝ)=
      2*((N:ℝ)^(119251*eta)*(N:ℝ)^(-1:ℝ)) by ring,← Real.rpow_add hn, mul_div_assoc,← Real.rpow_sub hn]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)

/-- All fixed polynomial-log factors can be absorbed in the gaps between
the row scales and h/μ₊. -/
theorem canon_scale_absorb (D : ℝ) (m : ℕ) (hD : 0≤D) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      D*logScale N^m*(charge N/scRho N+scTau N*canonR N)≤
        (N:ℝ)^(-1000*eta)*(scH N/muPlus (scH N) N) ∧
      D*logScale N^m*(Real.sqrt (likelihoodScale N*charge N*scTau N)+pPlus (scH N) N*charge N/canonR N)≤
        (N:ℝ)^(-1000*eta)*(scH N/muPlus (scH N) N) := by
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (4*D) (19378*eta) 1 m
    (by norm_num [eta]) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (6*D) (119184*eta) 1 m
    (by norm_num [eta]) one_pos)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hμ,_,hSm,hLg,hDel⟩ := canon_row_scales N h2
  have he : (N:ℝ)^(-1000*eta)*((1/2:ℝ)*(N:ℝ)^(-279816*eta))=(1/2:ℝ)*(N:ℝ)^(-280816*eta) := by
    rw [show (N:ℝ)^(-1000*eta)*(1/2*(N:ℝ)^(-279816*eta))=1/2*((N:ℝ)^(-1000*eta)*(N:ℝ)^(-279816*eta)) by ring,← Real.rpow_add hn]
    congr 2
    ring
  have hTarget := mul_le_mul_of_nonneg_left hμ (by positivity : 0≤(N:ℝ)^(-1000*eta))
  rw [he] at hTarget
  have hL : 0≤logScale N := (by linarith [mid_logScale_one_le N h2])
  constructor
  · refine (mul_le_mul_of_nonneg_left hSm (by positivity)).trans ?_
    have h := hN₁ N (by omega)
    have h' := mul_le_mul_of_nonneg_right h (show 0≤(N:ℝ)^(-280816*eta) by positivity)
    have heq : (N:ℝ)^(-(19378*eta))*(N:ℝ)^(-280816*eta)=(N:ℝ)^(-300194*eta) := by rw [← Real.rpow_add hn]; congr 1; ring
    change 4*D*logScale N^m*(N:ℝ)^(-(19378*eta))*(N:ℝ)^(-280816*eta)≤_ at h'
    rw [mul_assoc,heq,one_mul] at h'
    exact (by nlinarith only [h'] : D*logScale N^m*(2*(N:ℝ)^(-300194*eta))≤(1/2:ℝ)*(N:ℝ)^(-280816*eta)).trans hTarget
  · refine (mul_le_mul_of_nonneg_left (add_le_add hLg hDel) (by positivity)).trans ?_
    have h := hN₂ N (by omega)
    have h' := mul_le_mul_of_nonneg_right h (show 0≤(N:ℝ)^(-280816*eta) by positivity)
    have heq : (N:ℝ)^(-(119184*eta))*(N:ℝ)^(-280816*eta)=(N:ℝ)^(-400000*eta) := by rw [← Real.rpow_add hn]; congr 1; ring
    change 6*D*logScale N^m*(N:ℝ)^(-(119184*eta))*(N:ℝ)^(-280816*eta)≤_ at h'
    rw [mul_assoc,heq,one_mul] at h'
    exact (by nlinarith only [h'] : D*logScale N^m*((N:ℝ)^(-400000*eta)+2*(N:ℝ)^(-400000*eta))≤(1/2:ℝ)*(N:ℝ)^(-280816*eta)).trans hTarget

end ChaosF.Proofs
