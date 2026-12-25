module
public import ChaosF.Section4.Proofs.TrpBounds
public import ChaosF.Section4.Proofs.TrpExtA

/-! # `trp_pass_stmt`: numerical bounds and the sample intersection (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter Topology

theorem trp_scH_eq (N : ℕ) : scH N = (N : ℝ) ^ (-(260880 * eta)) := by
  unfold scH powScale; congr 1; push_cast; try ring

theorem trp_LS_eq (N : ℕ) : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := by
  rw [likelihoodScale_eq]; unfold powScale; norm_num

theorem trp_eta_pos : 0 < eta := by norm_num [eta]

/-- `p_+ ≤ 2 N^{119251 η}` and `p_+ ≥ 0` at the height `h = scH N`. -/
theorem trp_pPlus_le (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ pPlus (scH N) N ∧ pPlus (scH N) N ≤ 3 * (N : ℝ) ^ (119251 * eta) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hxdef
  have hH : scH N = x ^ (-(260880 * eta)) := trp_scH_eq N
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
  have hLpos : 0 < likelihoodScale N := by rw [trp_LS_eq]; exact Real.rpow_pos_of_pos hx0 _
  have hone : 1 ≤ x ^ (18936 * eta) := Real.one_le_rpow hx1 (by have := trp_eta_pos; positivity)
  have hhc : 0 < hc (scH N) N := lt_min hHpos hXpos
  have hmu0 : 0 ≤ muPlus (scH N) N := by
    unfold muPlus; have : 0 ≤ scH N / hc (scH N) N := div_nonneg hHpos.le hhc.le
    linarith
  have hmu : muPlus (scH N) N ≤ 3 * x ^ (18936 * eta) := by
    unfold muPlus hc
    have hr : scH N / min (scH N) (scD N * scW N ^ (-(2 / 3 : ℝ))) ≤
        1 + scH N / (scD N * scW N ^ (-(2 / 3 : ℝ))) := by
      rcases min_cases (scH N) (scD N * scW N ^ (-(2 / 3 : ℝ))) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · rw [div_self hHpos.ne']
        have : 0 ≤ scH N / (scD N * scW N ^ (-(2 / 3 : ℝ))) := div_nonneg hHpos.le hXpos.le
        linarith
      · linarith
    rw [hratio] at hr
    linarith
  have hp : likelihoodScale N = x ^ (100315 * eta) := trp_LS_eq N
  constructor
  · unfold pPlus; exact mul_nonneg hLpos.le hmu0
  · unfold pPlus
    rw [hp]
    calc x ^ (100315 * eta) * muPlus (scH N) N ≤ x ^ (100315 * eta) * (3 * x ^ (18936 * eta)) :=
          mul_le_mul_of_nonneg_left hmu (Real.rpow_nonneg hx0.le _)
      _ = 3 * (x ^ (100315 * eta) * x ^ (18936 * eta)) := by ring
      _ = 3 * x ^ (119251 * eta) := by
          rw [← Real.rpow_add hx0, show 100315 * eta + 18936 * eta = 119251 * eta by ring]

/-- `a₀(d♭) ≤ 2 N^{-242882 η}`. -/
theorem trp_a0_le (N : ℕ) (hN : 2 ≤ N) :
    a0 (Step.dFlat N) N ≤ 2 * (N : ℝ) ^ (-(242882 * eta)) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  have hd : Step.dFlat N = (N : ℝ) ^ (-(378559 * eta)) := trp_dflat_eq (by omega)
  have hq : charge N = (N : ℝ) ^ (-(1 : ℝ)) := by
    unfold charge; rw [Real.rpow_neg_one]
  have h1 : charge N / (Step.dFlat N) ^ 2 = (N : ℝ) ^ (-(242882 * eta)) := by
    rw [hq, hd, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_sub hx0]
    congr 1; norm_num [eta]
  have h2 : scD N * likelihoodScale N ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (-(242882 * eta)) := by
    unfold scD
    rw [trp_LS_eq, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [eta])
  unfold a0
  rw [h1]
  linarith

/-- The position bound `trpW ≤ N^{217121 η}`. -/
theorem trp_W_le {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 2 ≤ N) (I : Step N) (hI : I.h = scH N) :
    trpW I E ≤ (N : ℝ) ^ (217121 * eta) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  have hβ2 : E.β ≤ 739 / 1000 := hβ.2
  have hε : E.ε N = (N : ℝ) ^ (-E.β) := rfl
  have hps : powScale (-10350) N = (N : ℝ) ^ (-(10350 * eta)) := by
    unfold powScale; congr 1; push_cast; ring
  have hεpos : 0 < E.ε N := by rw [hε]; exact Real.rpow_pos_of_pos hx0 _
  have hrs : trpRs E N = E.ε N * (N : ℝ) ^ (-(10350 * eta)) := by
    unfold trpRs; rw [hps]
  have hq : |charge N| = (N : ℝ) ^ (-(1 : ℝ)) := by
    unfold charge; rw [abs_of_pos (by positivity), Real.rpow_neg_one]
  have hsq : (E.ε N ^ 2)⁻¹ = (N : ℝ) ^ (2 * E.β) := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_neg hx0.le]
    congr 1; push_cast; ring
  have hratio : E.ε N / trpRs E N = (N : ℝ) ^ (10350 * eta) := by
    rw [hrs, ← div_div, div_self hεpos.ne', one_div, ← Real.rpow_neg hx0.le]
    congr 1; ring
  have hσ : (E.ε N / trpRs E N) ^ sigmaStar = (N : ℝ) ^ (10350 * eta * eta) := by
    rw [hratio, sigmaStar, ← Real.rpow_mul hx0.le]
  unfold trpW
  rw [hI, hq, hsq, hσ, trp_scH_eq, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have he : eta ≤ 1 / 1000000 := le_refl _
  norm_num [eta] at hβ2 ⊢
  nlinarith [hβ2]

/-- The polylogarithmic factor is absorbed: `K L^J ≤ N^{2δ}` for large `N`. -/
theorem trp_L_pow (J : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K * logScale N ^ J ≤ (N : ℝ) ^ (2 * δ) := by
  set ε : ℝ := δ / ((J : ℝ) + 1) with hεdef
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hJ1
  have hεJ : ε * (J : ℝ) ≤ δ := by
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ hJ1]
    nlinarith
  have hεJpos : 0 < ε ^ J := pow_pos hε J
  have hA : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (hA.eventually_ge_atTop (2 * |K| / ε ^ J))
  refine ⟨max N₀ 2, fun N hN hN2 => ?_⟩
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNδ : 2 * |K| / ε ^ J ≤ (N : ℝ) ^ δ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hx0 : (0 : ℝ) < N := by linarith
  have hL0 : 0 ≤ logScale N := by
    have : logScale N = Real.log (2 * N) := rfl
    rw [this]
    exact Real.log_nonneg (by linarith)
  have hLb : logScale N ≤ (2 * (N : ℝ)) ^ ε / ε := by
    have : logScale N = Real.log (2 * N) := rfl
    rw [this]
    exact Real.log_le_rpow_div (by positivity) hε
  have hLJ : logScale N ^ J ≤ 2 * (N : ℝ) ^ δ / ε ^ J := by
    have h1 : logScale N ^ J ≤ ((2 * (N : ℝ)) ^ ε / ε) ^ J := pow_le_pow_left₀ hL0 hLb J
    have h2 : ((2 * (N : ℝ)) ^ ε / ε) ^ J = (2 * (N : ℝ)) ^ (ε * (J : ℝ)) / ε ^ J := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm ε]
    have h3 : (2 * (N : ℝ)) ^ (ε * (J : ℝ)) ≤ (2 * (N : ℝ)) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hεJ
    have h4 : (2 * (N : ℝ)) ^ δ = (2 : ℝ) ^ δ * (N : ℝ) ^ δ := Real.mul_rpow (by norm_num) hx0.le
    have h5 : (2 : ℝ) ^ δ ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ1
      simpa using this
    have hNδpos : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hx0.le _
    have h6 : (2 : ℝ) ^ δ * (N : ℝ) ^ δ ≤ 2 * (N : ℝ) ^ δ := mul_le_mul_of_nonneg_right h5 hNδpos
    refine le_trans h1 ?_
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ hεJpos.le
    linarith
  have hK : K * logScale N ^ J ≤ |K| * logScale N ^ J :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hL0 J)
  have hfin : |K| * logScale N ^ J ≤ (N : ℝ) ^ δ * (N : ℝ) ^ δ := by
    calc |K| * logScale N ^ J ≤ |K| * (2 * (N : ℝ) ^ δ / ε ^ J) :=
          mul_le_mul_of_nonneg_left hLJ (abs_nonneg K)
      _ = (2 * |K| / ε ^ J) * (N : ℝ) ^ δ := by ring
      _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ δ := mul_le_mul_of_nonneg_right hNδ (Real.rpow_nonneg hx0.le _)
  have h2δ : (N : ℝ) ^ (2 * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ δ := by
    rw [two_mul, Real.rpow_add hx0]
  rw [h2δ]
  linarith

/-- The final polylogarithmic absorption with the exponent `3825 η`. -/
theorem trp_num_final (J : ℕ) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K * logScale N ^ J ≤ (N : ℝ) ^ (3825 * eta) := by
  obtain ⟨N₀, h⟩ := trp_L_pow J (3825 * eta / 2) (by have := trp_eta_pos; positivity)
    (by norm_num [eta]) K
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have := h N hN hN2
  rwa [show 2 * (3825 * eta / 2) = 3825 * eta by ring] at this

/-- Intersection of two events of confidence `a + 1` is an event of confidence `a`. -/
theorem trp_sample_inter {N : ℕ} (a : ℝ) {μ : Measure (Config N)} {G1 G2 : Set (Config N)}
    (h1 : SampleGood (a + 1) 1 μ G1) (h2 : SampleGood (a + 1) 1 μ G2)
    (hp : 1 ≤ likelihoodScale N) : SampleGood a 1 μ (G1 ∩ G2) := by
  refine ⟨h1.1.inter h2.1, ?_⟩
  set p := likelihoodScale N with hpdef
  have hsplit : Real.exp (-(a + 1) * p) = Real.exp (-a * p) * Real.exp (-p) := by
    rw [← Real.exp_add]; congr 1; ring
  have hep : 2 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hinv : Real.exp (-p) * Real.exp p = 1 := by rw [← Real.exp_add]; simp
  have key : Real.exp (-p) * 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-p), hinv, hep]
  have hE0 : 0 ≤ Real.exp (-(a + 1) * p) := (Real.exp_pos _).le
  rw [compl_inter]
  calc μ (G1ᶜ ∪ G2ᶜ) ≤ μ G1ᶜ + μ G2ᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 * Real.exp (-(a + 1) * p)) + ENNReal.ofReal (1 * Real.exp (-(a + 1) * p)) :=
        add_le_add h1.2 h2.2
    _ = ENNReal.ofReal (2 * Real.exp (-(a + 1) * p)) := by
        rw [← ENNReal.ofReal_add (by simpa using hE0) (by simpa using hE0)]; ring_nf
    _ ≤ ENNReal.ofReal (1 * Real.exp (-a * p)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [one_mul, hsplit]
        have : 0 < Real.exp (-a * p) := Real.exp_pos _
        nlinarith [Real.exp_pos (-p)]

end ChaosF.Proofs
