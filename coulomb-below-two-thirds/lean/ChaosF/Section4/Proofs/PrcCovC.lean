module

public import ChaosF.Section4.Proofs.PrcCov
public import ChaosF.Section4.Proofs.PrcCovB
public import ChaosF.Section4.Proofs.PrcCovers
public import ChaosF.Section4.Proofs.PrcInnerA
public import ChaosF.Section4.Proofs.MissPath
public import RepulsiveChaos.Restart.Pure.Canon

/-! # Part F, Section 4: the pair and triple coverings (P1, P2)

The dyadic grid: for a radius `r` in `[ε, 1/2]` and a speed `u ≥ r/h`, the index `α = prcIdx ε r`
gives `R = ε 2^α ∈ [r, 2r)`, and `β = prcIdx (ε/h) u` with `U = max((ε/h) 2^β, R/h) ∈ [u, 2u]`.
The one-index statements (`prc_pair_index`, `prc_triple_index`) are applied at the grid quadruples
`(R, U)`, the grid indices lie in `range (4N)`, and the events of the grid indices are intersected:
their complements have total probability at most `(16N²)² e^{-(a+2)p} ≤ e^{-ap}`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset
open scoped ENNReal
open ChaosF

/-- The grid value of the radius: `ε 2^α`. -/
noncomputable def prcR (ε : ℝ) (α : ℕ) : ℝ := ε * 2 ^ α

/-- The grid value of the relative speed, at least `R/h`: `max((ε/h) 2^β, R/h)`. -/
noncomputable def prcU (ε h : ℝ) (α β : ℕ) : ℝ := max ((ε / h) * 2 ^ β) (prcR ε α / h)

/-- The hypotheses of the one-index lemmas at the grid pair `(α, β)`. -/
abbrev prcHyp (ε h L : ℝ) (α β : ℕ) : Prop :=
  ε ≤ prcR ε α ∧ prcR ε α ≤ 1 ∧ prcR ε α / h ≤ prcU ε h α β ∧ prcU ε h α β ≤ 4 * L ^ 2

/-- Polynomials in `N` are eventually below `exp p` (as `fdiff_poly_times_exp`). -/
theorem prc_exp_poly (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → (N : ℝ) ^ m ≤ Real.exp (likelihoodScale N) := by
  obtain ⟨n, hn⟩ := RepulsiveChaos.polylog_le_rpow 0.05 (m : ℝ) (by norm_num) 1 (by positivity)
  refine ⟨n, ?_⟩
  intro N hN hN2
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : Real.log (N : ℝ) ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have he : (N : ℝ) ^ (0.05 : ℝ) ≤ likelihoodScale N :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
      (by norm_num [likelihoodScale, eta])
  have hb : (m : ℝ) * logScale N ≤ (N : ℝ) ^ (0.05 : ℝ) := by simpa [logScale] using hn N hN
  rw [← Real.exp_log hn0, ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hL (by positivity)).trans (hb.trans he))

/-- The slow-label step bound `ε ≥ N⁻¹`, from `β ≤ 1`. -/
theorem prc_eps_ge {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ ≤ E.ε N := by
  obtain ⟨-, hβ2⟩ := hE.beta
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.rpow_le_rpow_of_exponent_le hN1 (show (-1 : ℝ) ≤ -E.β by linarith)
  rw [Real.rpow_neg_one] at h
  exact h

/-- `logScale N = log(2N) ≤ 2N`. -/
theorem prc_log_le {N : ℕ} (hN : 1 ≤ N) : logScale N ≤ 2 * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < 2 * N := by linarith
  have h := Real.log_le_sub_one_of_pos hpos
  have hl : logScale N = Real.log (2 * (N : ℝ)) := rfl
  linarith

/-- `16 N³ ≤ 2^{4N}` for `N ≥ 4`. -/
theorem prc_pow16 {N : ℕ} (hN : 4 ≤ N) : 16 * (N : ℝ) ^ 3 ≤ (2 : ℝ) ^ (4 * N) := by
  have h2 : N < 2 ^ N := Nat.lt_two_pow_self
  have h2' : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast h2.le
  have h3 : (N : ℝ) ^ 3 ≤ ((2 : ℝ) ^ N) ^ 3 := pow_le_pow_left₀ (by positivity) h2' 3
  have h4 : ((2 : ℝ) ^ N) ^ 3 = 2 ^ (N * 3) := by rw [← pow_mul]
  have h5 : (2 : ℝ) ^ (N * 3 + 4) ≤ 2 ^ (4 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h6 : (2 : ℝ) ^ (N * 3 + 4) = 16 * 2 ^ (N * 3) := by rw [pow_add]; ring
  have h7 : 16 * (N : ℝ) ^ 3 ≤ 16 * 2 ^ (N * 3) := by
    rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  linarith

/-- The radius index: `prcIdx ε r < 4N` when `ε ≥ N⁻¹`. -/
theorem prc_idx_lt_r {N : ℕ} (hN : 4 ≤ N) {ε r : ℝ} (hεN : (N : ℝ)⁻¹ ≤ ε) (hε : 0 < ε)
    (hεr : ε ≤ r) (hr : r ≤ 1 / 2) : prcIdx ε r < 4 * N := by
  refine prc_idx_lt hε hεr hr ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : (N : ℝ) ≤ 2 ^ (4 * N) := by
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ N ≤ 2 ^ (4 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (N : ℝ) < 2 ^ N := by exact_mod_cast h2
    linarith
  have h5 : 1 ≤ ε * N := by
    have := mul_le_mul_of_nonneg_right hεN hNpos.le
    rwa [inv_mul_cancel₀ hNpos.ne'] at this
  have h6 : ε * N ≤ ε * 2 ^ (4 * N) := mul_le_mul_of_nonneg_left h1 hε.le
  linarith

/-- The speed index: `prcIdx (ε/h) u < 4N` when `ε ≥ N⁻¹`, `h ≤ 1` and `u ≤ 2L²`, `L ≤ 2N`. -/
theorem prc_idx_lt_u {N : ℕ} (hN : 4 ≤ N) {ε h u L : ℝ} (hεN : (N : ℝ)⁻¹ ≤ ε) (hε : 0 < ε)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hεu : ε / h ≤ u) (hL : L ≤ 2 * N) (hL0 : 0 ≤ L)
    (hu : u ≤ 2 * L ^ 2) : prcIdx (ε / h) u < 4 * N := by
  refine prc_idx_lt (div_pos hε hh0) hεu hu ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hεh : ε ≤ ε / h := (le_div_iff₀ hh0).2 (by nlinarith)
  have hεN' : (N : ℝ)⁻¹ ≤ ε / h := hεN.trans hεh
  have hp := prc_pow16 hN
  have hL2 : L ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    calc L ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := pow_le_pow_left₀ hL0 hL 2
      _ = 4 * (N : ℝ) ^ 2 := by ring
  have h1 : (N : ℝ)⁻¹ * (16 * (N : ℝ) ^ 3) ≤ (ε / h) * 2 ^ (4 * N) :=
    mul_le_mul hεN' hp (by positivity) (le_trans (inv_nonneg.2 hNpos.le) hεN')
  have h2 : (N : ℝ)⁻¹ * (16 * (N : ℝ) ^ 3) = 16 * (N : ℝ) ^ 2 := by
    rw [inv_mul_eq_iff_eq_mul₀ hN0]; ring
  linarith

/-- The grid facts for one pair `(r, u)`: `(R, U)` is in the range of the one-index lemma. -/
theorem prc_grid_hyp {ε h r u L : ℝ} (hε : 0 < ε) (hh0 : 0 < h) (hεr : ε ≤ r) (hr : r ≤ 1 / 2)
    (hru : r / h ≤ u) (hu : u ≤ 2 * L ^ 2) :
    prcHyp ε h L (prcIdx ε r) (prcIdx (ε / h) u) ∧ r ≤ prcR ε (prcIdx ε r) ∧
      prcR ε (prcIdx ε r) ≤ 2 * r ∧ u ≤ prcU ε h (prcIdx ε r) (prcIdx (ε / h) u) ∧
      prcU ε h (prcIdx ε r) (prcIdx (ε / h) u) ≤ 2 * u := by
  have hεh : ε / h ≤ u := (div_le_div_of_nonneg_right hεr hh0.le).trans hru
  obtain ⟨hα1, hα2⟩ := prc_idx_spec hε hεr
  obtain ⟨hβ1, hβ2⟩ := prc_idx_spec (div_pos hε hh0) hεh
  have hR0 : 0 ≤ prcR ε (prcIdx ε r) := mul_nonneg hε.le (by positivity)
  have hR1 : prcR ε (prcIdx ε r) ≤ 1 := by
    have : prcR ε (prcIdx ε r) < 2 * r := hα2
    linarith
  have hRh : prcR ε (prcIdx ε r) / h ≤ 2 * u := by
    calc prcR ε (prcIdx ε r) / h ≤ (2 * r) / h :=
          div_le_div_of_nonneg_right (le_of_lt hα2) hh0.le
      _ = 2 * (r / h) := by ring
      _ ≤ 2 * u := by linarith
  have hUu : prcU ε h (prcIdx ε r) (prcIdx (ε / h) u) ≤ 2 * u :=
    max_le (le_of_lt hβ2) hRh
  have hUL : prcU ε h (prcIdx ε r) (prcIdx (ε / h) u) ≤ 4 * L ^ 2 := by linarith
  exact ⟨⟨le_trans hεr hα1, hR1, le_max_right _ _, hUL⟩, hα1, hα2.le, le_max_of_le_left hβ1, hUu⟩

/-- Monotonicity of `h R² U⁴` in `(R, U)`, for `R ≤ 2r`, `U ≤ 2u`. -/
theorem prc_pow_le {R r U u h : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2 * r) (hU0 : 0 ≤ U) (hU : U ≤ 2 * u)
    (hh : 0 ≤ h) : h * R ^ 2 * U ^ 4 ≤ 64 * (h * r ^ 2 * u ^ 4) := by
  have a1 : R ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hR0 hR 2
  have a2 : U ^ 4 ≤ (2 * u) ^ 4 := pow_le_pow_left₀ hU0 hU 4
  have a3 : h * R ^ 2 ≤ h * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left a1 hh
  have a4 : h * R ^ 2 * U ^ 4 ≤ h * (2 * r) ^ 2 * (2 * u) ^ 4 :=
    mul_le_mul a3 a2 (by positivity) (mul_nonneg hh (sq_nonneg _))
  calc h * R ^ 2 * U ^ 4 ≤ h * (2 * r) ^ 2 * (2 * u) ^ 4 := a4
    _ = 64 * (h * r ^ 2 * u ^ 4) := by ring

/-- The product form of `prc_pow_le`, for two grid pairs. -/
theorem prc_pow_le_two {R r U u R' r' U' u' h : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2 * r) (hU0 : 0 ≤ U)
    (hU : U ≤ 2 * u) (hR0' : 0 ≤ R') (hR' : R' ≤ 2 * r') (hU0' : 0 ≤ U') (hU' : U' ≤ 2 * u')
    (hh : 0 ≤ h) :
    (h * R ^ 2 * U ^ 4) * (h * R' ^ 2 * U' ^ 4) ≤ 4096 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) := by
  have h1 := prc_pow_le hR0 hR hU0 hU hh
  have h2 := prc_pow_le hR0' hR' hU0' hU' hh
  have hnn1 : 0 ≤ h * R' ^ 2 * U' ^ 4 := mul_nonneg (mul_nonneg hh (sq_nonneg _)) (by positivity)
  have hnn2 : 0 ≤ 64 * (h * r ^ 2 * u ^ 4) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hh (sq_nonneg _)) (by positivity))
  calc (h * R ^ 2 * U ^ 4) * (h * R' ^ 2 * U' ^ 4)
      ≤ (64 * (h * r ^ 2 * u ^ 4)) * (64 * (h * r' ^ 2 * u' ^ 4)) := mul_le_mul h1 h2 hnn1 hnn2
    _ = 4096 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) := by ring

/-- Absorbing the constant: `C₁ K (X' + p) ≤ c C₁ K (X + p)` when `X' ≤ c X`, `c ≥ 1`. -/
theorem prc_bound_scale {C₁ K X X' p c : ℝ} (hC : 0 ≤ C₁) (hK : 0 ≤ K) (hp : 0 ≤ p) (hX : 0 ≤ X)
    (hc : 1 ≤ c) (hX' : X' ≤ c * X) : C₁ * K * (X' + p) ≤ c * C₁ * K * (X + p) := by
  have h1 : C₁ * K * X' ≤ C₁ * K * (c * X) := mul_le_mul_of_nonneg_left hX' (mul_nonneg hC hK)
  have hCKp : 0 ≤ C₁ * K * p := mul_nonneg (mul_nonneg hC hK) hp
  have h2 : C₁ * K * p ≤ c * C₁ * K * p := by
    have := mul_le_mul_of_nonneg_left hc hCKp
    linarith
  linarith

/-- The union bound over a finite family of events: the complement of the intersection has
measure at most `#S · c`. -/
theorem prc_union_bound {N : ℕ} {ι : Type*} (μ : Measure (Config N)) (S : Finset ι)
    (G : ι → Set (Config N)) {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ q ∈ S, μ (G q)ᶜ ≤ ENNReal.ofReal c) :
    μ (⋂ q ∈ S, G q)ᶜ ≤ ENNReal.ofReal (S.card * c) := by
  rw [Set.compl_iInter₂]
  refine (measure_biUnion_finset_le S (fun q => (G q)ᶜ)).trans ?_
  refine (Finset.sum_le_sum hμ).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]

/-- **Pair covering** (P1): the slow pairs with `pr ≤ r`, `pu ≤ u` are covered, simultaneously for all
`(r, u)`, by a set of size `C L^m (N² h r² u⁴ + p)`, outside an event of probability `e^{-ap}`. -/
theorem prc_pairCover_of {T pad Cf cf a : ℝ} (ha : 0 < a) (h : PrcPairProb T pad Cf cf) :
    PrcPairCover T pad Cf cf a := by
  obtain ⟨C₁, hC₁, m, N₀, hidx⟩ := prc_pair_index h a ha
  obtain ⟨N₁, hN₁⟩ := prc_exp_poly 8
  refine ⟨64 * C₁, by linarith, m, max (max N₀ N₁) 4, ?_⟩
  intro E hE hT N hN hN2 I hsc hI back
  subst hT
  have hNN₀ : N₀ ≤ N := le_trans (le_trans (le_max_left N₀ N₁) (le_max_left _ 4)) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_right N₀ N₁) (le_max_left _ 4)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ 4) hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hεN := prc_eps_ge hE hN1
  set ε := E.ε N with hεdef
  have hε : 0 < ε := lt_of_lt_of_le (inv_pos.2 (by linarith)) hεN
  obtain ⟨hh0, hh1, -, -, -⟩ := miss_step_scales I hN2 hsc
  have hL : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have key : ∀ q : ℕ × ℕ, ∃ G : Set (Config N), MeasurableSet G ∧
      productLaw E.f (I.from' back) N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 2) * likelihoodScale N)) ∧
      (prcHyp ε I.h (logScale N) q.1 q.2 → ∀ Z ∈ G, ∃ O : Finset (Fin N),
        (O.card : ℝ) ≤ C₁ * logScale N ^ m *
          ((N : ℝ) ^ 2 * (I.h * prcR ε q.1 ^ 2 * prcU ε I.h q.1 q.2 ^ 4) + likelihoodScale N) ∧
        ∀ i j : Fin N, i ≠ j → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 →
          I.pr E back (Z i) (Z j) ≤ prcR ε q.1 → I.pu E back (Z i) (Z j) ≤ prcU ε I.h q.1 q.2 →
          i ∈ O ∨ j ∈ O) := by
    intro q
    by_cases hq : prcHyp ε I.h (logScale N) q.1 q.2
    · obtain ⟨G, hGm, hGμ, hGO⟩ := hidx E hE rfl N hNN₀ hN2 I hsc hI back (prcR ε q.1)
        (prcU ε I.h q.1 q.2) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
      exact ⟨G, hGm, hGμ, fun _ => hGO⟩
    · exact ⟨univ, MeasurableSet.univ, by rw [compl_univ, measure_empty]; exact zero_le,
        fun h' => absurd h' hq⟩
  choose Gq hGm hGμ hGO using key
  set P : Finset (ℕ × ℕ) := Finset.range (4 * N) ×ˢ Finset.range (4 * N) with hP
  have hPc : (P.card : ℝ) = 16 * (N : ℝ) ^ 2 := by
    rw [hP, Finset.card_product, Finset.card_range]; push_cast; ring
  refine ⟨⋂ q ∈ P, Gq q, ⟨Finset.measurableSet_biInter P (fun q _ => hGm q), ?_⟩, ?_⟩
  · refine (prc_union_bound _ P Gq (Real.exp_pos _).le (fun q _ => hGμ q)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hPc, one_mul]
    have hpoly : (N : ℝ) ^ 8 ≤ Real.exp (likelihoodScale N) := hN₁ N hNN₁ hN2
    have h6 : (4 : ℝ) ^ 6 ≤ (N : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hNr 6
    have h16 : 16 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 8 := by
      have h6' : (16 : ℝ) ≤ (N : ℝ) ^ 6 := by norm_num at h6; linarith
      calc 16 * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 16 := by ring
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 6 := mul_le_mul_of_nonneg_left h6' (sq_nonneg _)
        _ = (N : ℝ) ^ 8 := by ring
    calc (16 * (N : ℝ) ^ 2) * Real.exp (-(a + 2) * likelihoodScale N)
        ≤ Real.exp (likelihoodScale N) * Real.exp (-(a + 2) * likelihoodScale N) :=
          mul_le_mul_of_nonneg_right (h16.trans hpoly) (Real.exp_pos _).le
      _ = Real.exp (-a * likelihoodScale N - likelihoodScale N) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-a * likelihoodScale N) := Real.exp_le_exp.mpr (by linarith)
  · intro Z hZ r u hεr hr hru hu
    have hεu : ε / I.h ≤ u := (div_le_div_of_nonneg_right hεr hh0.le).trans hru
    obtain ⟨⟨H1, H2, H3, H4⟩, hr1, hr2, hu1, hu2⟩ := prc_grid_hyp hε hh0 hεr hr hru hu
    have hα := prc_idx_lt_r hN4 hεN hε hεr hr
    have hβ := prc_idx_lt_u hN4 hεN hε hh0 hh1 hεu (prc_log_le hN1)
      (by linarith) hu
    have hmem : (prcIdx ε r, prcIdx (ε / I.h) u) ∈ P :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 hα, Finset.mem_range.2 hβ⟩
    have hZG : Z ∈ Gq (prcIdx ε r, prcIdx (ε / I.h) u) := Set.mem_iInter₂.1 hZ _ hmem
    obtain ⟨O, hOc, hOP⟩ := hGO _ ⟨H1, H2, H3, H4⟩ Z hZG
    refine ⟨O, ?_, ?_⟩
    · have hR0 : 0 ≤ prcR ε (prcIdx ε r) := mul_nonneg hε.le (by positivity)
      have hU0 : 0 ≤ prcU ε I.h (prcIdx ε r) (prcIdx (ε / I.h) u) :=
        le_trans (div_nonneg hR0 hh0.le) H3
      have hX' : (N : ℝ) ^ 2 * (I.h * prcR ε (prcIdx ε r) ^ 2 *
            prcU ε I.h (prcIdx ε r) (prcIdx (ε / I.h) u) ^ 4) ≤
          64 * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) := by
        calc (N : ℝ) ^ 2 * (I.h * prcR ε (prcIdx ε r) ^ 2 *
              prcU ε I.h (prcIdx ε r) (prcIdx (ε / I.h) u) ^ 4)
            ≤ (N : ℝ) ^ 2 * (64 * (I.h * r ^ 2 * u ^ 4)) :=
              mul_le_mul_of_nonneg_left (prc_pow_le hR0 hr2 hU0 hu2 hh0.le) (sq_nonneg _)
          _ = 64 * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) := by ring
      have hbs := prc_bound_scale (C₁ := C₁) (K := logScale N ^ m)
        (X := (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) (p := likelihoodScale N) (c := 64)
        hC₁.le (by positivity) hp0 (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hh0.le (sq_nonneg _)) (by positivity)))
        (by norm_num) hX'
      exact hOc.trans hbs
    · intro i j hij hi hj hpr hpu
      exact hOP i j hij hi hj (hpr.trans hr1) (hpu.trans hu1)

/-- **Triple covering** (P2): the slow triples with `pr(i,j) ≤ r`, `pu(i,j) ≤ u`, `pr(i,k) ≤ r'`,
`pu(i,k) ≤ u'` are covered, simultaneously for all four speeds, outside an event of probability
`e^{-ap}`. -/
theorem prc_tripleCover_of {T pad Cf cf a : ℝ} (ha : 0 < a) (h : PrcPairProb T pad Cf cf) :
    PrcTripleCover T pad Cf cf a := by
  obtain ⟨C₁, hC₁, m, N₀, hidx⟩ := prc_triple_index h a ha
  obtain ⟨N₁, hN₁⟩ := prc_exp_poly 8
  refine ⟨4096 * C₁, by linarith, m, max (max N₀ N₁) 4, ?_⟩
  intro E hE hT N hN hN2 I hsc hI back
  subst hT
  have hNN₀ : N₀ ≤ N := le_trans (le_trans (le_max_left N₀ N₁) (le_max_left _ 4)) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_right N₀ N₁) (le_max_left _ 4)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ 4) hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hεN := prc_eps_ge hE hN1
  set ε := E.ε N with hεdef
  have hε : 0 < ε := lt_of_lt_of_le (inv_pos.2 (by linarith)) hεN
  obtain ⟨hh0, hh1, -, -, -⟩ := miss_step_scales I hN2 hsc
  have hL : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have key : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), ∃ G : Set (Config N), MeasurableSet G ∧
      productLaw E.f (I.from' back) N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 2) * likelihoodScale N)) ∧
      ((prcHyp ε I.h (logScale N) q.1.1 q.1.2 ∧ prcHyp ε I.h (logScale N) q.2.1 q.2.2) →
        ∀ Z ∈ G, ∃ O : Finset (Fin N),
          (O.card : ℝ) ≤ C₁ * logScale N ^ m *
            ((N : ℝ) ^ 3 * ((I.h * prcR ε q.1.1 ^ 2 * prcU ε I.h q.1.1 q.1.2 ^ 4) *
              (I.h * prcR ε q.2.1 ^ 2 * prcU ε I.h q.2.1 q.2.2 ^ 4)) + likelihoodScale N) ∧
          ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ‖(Z i).2‖ ≤ logScale N ^ 2 →
            ‖(Z j).2‖ ≤ logScale N ^ 2 → ‖(Z k).2‖ ≤ logScale N ^ 2 →
            I.pr E back (Z i) (Z j) ≤ prcR ε q.1.1 → I.pu E back (Z i) (Z j) ≤ prcU ε I.h q.1.1 q.1.2 →
            I.pr E back (Z i) (Z k) ≤ prcR ε q.2.1 → I.pu E back (Z i) (Z k) ≤ prcU ε I.h q.2.1 q.2.2 →
            i ∈ O ∨ j ∈ O ∨ k ∈ O) := by
    intro q
    by_cases hq : prcHyp ε I.h (logScale N) q.1.1 q.1.2 ∧ prcHyp ε I.h (logScale N) q.2.1 q.2.2
    · obtain ⟨G, hGm, hGμ, hGO⟩ := hidx E hE rfl N hNN₀ hN2 I hsc hI back
        (prcR ε q.1.1) (prcU ε I.h q.1.1 q.1.2) (prcR ε q.2.1) (prcU ε I.h q.2.1 q.2.2)
        hq.1.1 hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
      exact ⟨G, hGm, hGμ, fun _ => hGO⟩
    · exact ⟨univ, MeasurableSet.univ, by rw [compl_univ, measure_empty]; exact zero_le,
        fun h' => absurd h' hq⟩
  choose Gq hGm hGμ hGO using key
  set P : Finset (ℕ × ℕ) := Finset.range (4 * N) ×ˢ Finset.range (4 * N) with hP
  have hPc : (P.card : ℝ) = 16 * (N : ℝ) ^ 2 := by
    rw [hP, Finset.card_product, Finset.card_range]; push_cast; ring
  have hPPc : ((P ×ˢ P).card : ℝ) = 256 * (N : ℝ) ^ 4 := by
    rw [Finset.card_product]; push_cast; rw [hPc]; ring
  refine ⟨⋂ q ∈ P ×ˢ P, Gq q, ⟨Finset.measurableSet_biInter (P ×ˢ P) (fun q _ => hGm q), ?_⟩, ?_⟩
  · refine (prc_union_bound _ (P ×ˢ P) Gq (Real.exp_pos _).le (fun q _ => hGμ q)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hPPc, one_mul]
    have hpoly : (N : ℝ) ^ 8 ≤ Real.exp (likelihoodScale N) := hN₁ N hNN₁ hN2
    have h4 : (4 : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hNr 4
    have h256 : 256 * (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 8 := by
      have h4' : (256 : ℝ) ≤ (N : ℝ) ^ 4 := by norm_num at h4; linarith
      calc 256 * (N : ℝ) ^ 4 = (N : ℝ) ^ 4 * 256 := by ring
        _ ≤ (N : ℝ) ^ 4 * (N : ℝ) ^ 4 := mul_le_mul_of_nonneg_left h4' (by positivity)
        _ = (N : ℝ) ^ 8 := by ring
    calc (256 * (N : ℝ) ^ 4) * Real.exp (-(a + 2) * likelihoodScale N)
        ≤ Real.exp (likelihoodScale N) * Real.exp (-(a + 2) * likelihoodScale N) :=
          mul_le_mul_of_nonneg_right (h256.trans hpoly) (Real.exp_pos _).le
      _ = Real.exp (-a * likelihoodScale N - likelihoodScale N) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-a * likelihoodScale N) := Real.exp_le_exp.mpr (by linarith)
  · intro Z hZ r u r' u' hεr hr hru hu hεr' hr' hru' hu'
    have hεu : ε / I.h ≤ u := (div_le_div_of_nonneg_right hεr hh0.le).trans hru
    have hεu' : ε / I.h ≤ u' := (div_le_div_of_nonneg_right hεr' hh0.le).trans hru'
    obtain ⟨⟨H1, H2, H3, H4⟩, hr1, hr2, hu1, hu2⟩ := prc_grid_hyp hε hh0 hεr hr hru hu
    obtain ⟨⟨H1', H2', H3', H4'⟩, hr1', hr2', hu1', hu2'⟩ := prc_grid_hyp hε hh0 hεr' hr' hru' hu'
    have hα := prc_idx_lt_r hN4 hεN hε hεr hr
    have hβ := prc_idx_lt_u hN4 hεN hε hh0 hh1 hεu (prc_log_le hN1) (by linarith) hu
    have hα' := prc_idx_lt_r hN4 hεN hε hεr' hr'
    have hβ' := prc_idx_lt_u hN4 hεN hε hh0 hh1 hεu' (prc_log_le hN1) (by linarith) hu'
    have hmem1 : (prcIdx ε r, prcIdx (ε / I.h) u) ∈ P :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 hα, Finset.mem_range.2 hβ⟩
    have hmem2 : (prcIdx ε r', prcIdx (ε / I.h) u') ∈ P :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 hα', Finset.mem_range.2 hβ'⟩
    have hmem : ((prcIdx ε r, prcIdx (ε / I.h) u), (prcIdx ε r', prcIdx (ε / I.h) u')) ∈ P ×ˢ P :=
      Finset.mem_product.2 ⟨hmem1, hmem2⟩
    have hZG := Set.mem_iInter₂.1 hZ _ hmem
    obtain ⟨O, hOc, hOP⟩ := hGO _ ⟨⟨H1, H2, H3, H4⟩, ⟨H1', H2', H3', H4'⟩⟩ Z hZG
    refine ⟨O, ?_, ?_⟩
    · have hR0 : 0 ≤ prcR ε (prcIdx ε r) := mul_nonneg hε.le (by positivity)
      have hU0 : 0 ≤ prcU ε I.h (prcIdx ε r) (prcIdx (ε / I.h) u) :=
        le_trans (div_nonneg hR0 hh0.le) H3
      have hR0' : 0 ≤ prcR ε (prcIdx ε r') := mul_nonneg hε.le (by positivity)
      have hU0' : 0 ≤ prcU ε I.h (prcIdx ε r') (prcIdx (ε / I.h) u') :=
        le_trans (div_nonneg hR0' hh0.le) H3'
      have hA := prc_pow_le_two hR0 hr2 hU0 hu2 hR0' hr2' hU0' hu2' hh0.le
      have hX' : (N : ℝ) ^ 3 * ((I.h * prcR ε (prcIdx ε r) ^ 2 *
            prcU ε I.h (prcIdx ε r) (prcIdx (ε / I.h) u) ^ 4) *
            (I.h * prcR ε (prcIdx ε r') ^ 2 * prcU ε I.h (prcIdx ε r') (prcIdx (ε / I.h) u') ^ 4)) ≤
          4096 * ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) := by
        calc (N : ℝ) ^ 3 * ((I.h * prcR ε (prcIdx ε r) ^ 2 *
              prcU ε I.h (prcIdx ε r) (prcIdx (ε / I.h) u) ^ 4) *
              (I.h * prcR ε (prcIdx ε r') ^ 2 * prcU ε I.h (prcIdx ε r') (prcIdx (ε / I.h) u') ^ 4))
            ≤ (N : ℝ) ^ 3 * (4096 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) :=
              mul_le_mul_of_nonneg_left hA (by positivity)
          _ = 4096 * ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) := by ring
      have hbs := prc_bound_scale (C₁ := C₁) (K := logScale N ^ m)
        (X := (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)))
        (p := likelihoodScale N) (c := 4096) hC₁.le (by positivity) hp0
        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hh0.le (sq_nonneg _)) (by positivity))
          (mul_nonneg (mul_nonneg hh0.le (sq_nonneg _)) (by positivity))))
        (by norm_num) hX'
      exact hOc.trans hbs
    · intro i j k hij hik hjk hi hj hk hpr hpu hpr' hpu'
      exact hOP i j k hij hik hjk hi hj hk (hpr.trans hr1) (hpu.trans hu1)
        (hpr'.trans hr1') (hpu'.trans hu1')

end ChaosF.Proofs
