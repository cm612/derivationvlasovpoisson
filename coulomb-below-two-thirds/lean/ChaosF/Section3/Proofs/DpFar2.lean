module

public import ChaosF.Section3.Proofs.DpFar
public import ChaosF.Section3.Proofs.DpFarCount

/-! # Part F, Section 3: helpers of the far contribution `dp_far` (prefix `dpFar_`, `dp_`)

`dpFar_hsm`, `dpFar_small`, `dpFar_num`: exponent bounds, uniform in `β ∈ BetaRange`; `dpFar_dyadic`, `dpFar_geom`,
`dpFar_top`: the dyadic classes of the initial relative speeds; `dp_far_count` (in DpFarCount): the number of labels of one class
(counting lemma of `VisitOK`, proved in `DpFarCount.lean`). The assembly is in `DpFar3.lean`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

/-- `b₁ = sc (eb − rr)`, `rr = ed0 − 2 es β`: the lower cut of the far part. -/
noncomputable def dpFar_b1 (n : ℕ) (β : ℝ) : ℝ := sc (eb - (ed0 - 2 * es β)) n

/-- The smallness hypothesis `hsm` of `dp_far_label`, for large `N`. -/
lemma dpFar_hsm (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    8 * sc eds N + 4 * max Cf 0 * sc eH N ≤ 1 / 100 * sc eUm N := by
  have h1 : eds - eUm < 0 := by unfold eds eUm eU eP lStar eta; norm_num
  have h2 : eH - eUm < 0 := by unfold eH eUm eU eP lStar eta; norm_num
  obtain ⟨A, hA⟩ := dpo_pow_small 1600 (eds - eUm) h1
  obtain ⟨B, hB⟩ := dpo_pow_small (800 * max Cf 0) (eH - eUm) h2
  refine ⟨max (max A B) 1, fun N hN => ?_⟩
  have hNA : A ≤ N := le_trans (le_trans (le_max_left A B) (le_max_left _ 1)) hN
  have hNB : B ≤ N := le_trans (le_trans (le_max_right A B) (le_max_left _ 1)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ 1) hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 < sc eUm N := Real.rpow_pos_of_pos hNR _
  have ha : 1600 * sc (eds - eUm) N ≤ 1 := hA N hNA
  have hb : 800 * max Cf 0 * sc (eH - eUm) N ≤ 1 := hB N hNB
  have e1 : sc eds N = sc (eds - eUm) N * sc eUm N := by
    rw [← dps_sc_add hN1]; congr 1; ring
  have e2 : sc eH N = sc (eH - eUm) N * sc eUm N := by
    rw [← dps_sc_add hN1]; congr 1; ring
  rw [e1, e2]
  have ha' := mul_le_mul_of_nonneg_right ha hX.le
  have hb' := mul_le_mul_of_nonneg_right hb hX.le
  nlinarith

/-- A constant times `logScale ^ k` times a negative power is at most `1/4` for large `N`. -/
lemma dpFar_small (k : ℕ) (c e : ℝ) (he : e < 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * logScale N ^ k * sc e N ≤ 1 / 4 := by
  obtain ⟨N₀, h⟩ := dpo_log_pow k (4 * c) e he
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := h N hN
  have h4 : 4 * c * logScale N ^ k * (N : ℝ) ^ e = 4 * (c * logScale N ^ k * sc e N) := by
    unfold sc; ring
  show c * logScale N ^ k * (N : ℝ) ^ e ≤ 1 / 4
  linarith

/-- The numerics of `dp_far`: uniformly for `β ∈ BetaRange`, the two terms are at most `sc ed0/4` each.
The exponents are `-β - eb - eU` and `1 - β - eb + eH + 2 eB`, decreasing in `β`. -/
lemma dpFar_num (c₀ c₁ : ℝ) (h0 : 0 ≤ c₀) (h1 : 0 ≤ c₁) : ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ N : ℕ, N₀ ≤ N →
    c₀ * logScale N ^ 5 * (charge N / dpFar_b1 N β) * sc (-eU) N +
      c₁ * logScale N ^ 5 * (charge N / dpFar_b1 N β) * (N * sc eH N * sc (2 * eB EStar) N) ≤ sc ed0 N / 2 := by
  have n1 : -(7 / 10 : ℝ) - eb - eU < 0 := by unfold eb eU eta; norm_num
  have n2 : 1 - (7 / 10 : ℝ) - eb + eH + 2 * eB EStar < 0 := by
    unfold eB eb eH EStar eP eta; norm_num
  obtain ⟨A₀, hA₀⟩ := dpFar_small 5 c₀ _ n1
  obtain ⟨A₁, hA₁⟩ := dpFar_small 5 c₁ _ n2
  refine ⟨max (max A₀ A₁) 3, fun β hβ N hN => ?_⟩
  have hNA₀ : A₀ ≤ N := le_trans (le_trans (le_max_left A₀ A₁) (le_max_left _ 3)) hN
  have hNA₁ : A₁ ≤ N := le_trans (le_trans (le_max_right A₀ A₁) (le_max_left _ 3)) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ 3) hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL1 : 1 ≤ logScale N := dps_logScale_ge hN3
  have hsc0 : 0 ≤ sc ed0 N := (dps_sc_pos hN2 _).le
  have hβ1 : (7 / 10 : ℝ) ≤ β := hβ.1
  set x : ℝ := eb - (ed0 - 2 * es β) with hx
  have hinv : charge N / dpFar_b1 N β = sc (-1) N * sc (-x) N := by
    have h1 : sc (-1) N = charge N := by
      have hc : charge N = (N : ℝ)⁻¹ := rfl
      rw [hc]; unfold sc; rw [Real.rpow_neg_one]
    have h2 : sc (-x) N = (dpFar_b1 N β)⁻¹ := by
      unfold sc dpFar_b1; exact Real.rpow_neg (by positivity) _
    rw [h1, h2, div_eq_mul_inv]
  have hN1s : (N : ℝ) = sc 1 N := by unfold sc; rw [Real.rpow_one]
  set g1 : ℝ := -β - eb - eU with hg1
  set g2 : ℝ := 1 - β - eb + eH + 2 * eB EStar with hg2
  have E1 : sc ed0 N * sc g1 N = sc (-1) N * sc (-x) N * sc (-eU) N := by
    rw [← dps_sc_add hN1 ed0 g1, ← dps_sc_add hN1 (-1) (-x), ← dps_sc_add hN1 (-1 + -x) (-eU)]
    congr 1; rw [hg1, hx]; unfold es; ring
  have E2 : sc ed0 N * sc g2 N = sc (-1) N * sc (-x) N * sc 1 N * sc eH N * sc (2 * eB EStar) N := by
    calc sc ed0 N * sc g2 N = sc (ed0 + g2) N := (dps_sc_add hN1 _ _).symm
      _ = sc ((-1) + -x + 1 + eH + 2 * eB EStar) N := by
          congr 1; rw [hg2, hx]; unfold es; ring
      _ = _ := by rw [dps_sc_add hN1, dps_sc_add hN1, dps_sc_add hN1, dps_sc_add hN1]
  have hT1 : charge N / dpFar_b1 N β * sc (-eU) N = sc ed0 N * sc g1 N := by
    rw [hinv, E1]
  have hT2 : charge N / dpFar_b1 N β * (N * sc eH N * sc (2 * eB EStar) N) = sc ed0 N * sc g2 N := by
    rw [hinv, hN1s, E2]; ring
  have hm1 : sc g1 N ≤ sc (-(7 / 10 : ℝ) - eb - eU) N := by
    unfold sc; exact Real.rpow_le_rpow_of_exponent_le hNR (by rw [hg1]; linarith)
  have hm2 : sc g2 N ≤ sc (1 - (7 / 10 : ℝ) - eb + eH + 2 * eB EStar) N := by
    unfold sc; exact Real.rpow_le_rpow_of_exponent_le hNR (by rw [hg2]; linarith)
  have k1 : c₀ * logScale N ^ 5 * sc g1 N ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hm1 (mul_nonneg h0 (pow_nonneg (by linarith) 5))) (hA₀ N hNA₀)
  have k2 : c₁ * logScale N ^ 5 * sc g2 N ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hm2 (mul_nonneg h1 (pow_nonneg (by linarith) 5))) (hA₁ N hNA₁)
  calc c₀ * logScale N ^ 5 * (charge N / dpFar_b1 N β) * sc (-eU) N +
        c₁ * logScale N ^ 5 * (charge N / dpFar_b1 N β) * (N * sc eH N * sc (2 * eB EStar) N)
      = c₀ * logScale N ^ 5 * (charge N / dpFar_b1 N β * sc (-eU) N) +
        c₁ * logScale N ^ 5 * (charge N / dpFar_b1 N β * (N * sc eH N * sc (2 * eB EStar) N)) := by ring
    _ = sc ed0 N * (c₀ * logScale N ^ 5 * sc g1 N) + sc ed0 N * (c₁ * logScale N ^ 5 * sc g2 N) := by
        rw [hT1, hT2]; ring
    _ ≤ sc ed0 N * (1 / 4) + sc ed0 N * (1 / 4) :=
        add_le_add (mul_le_mul_of_nonneg_left k1 hsc0) (mul_le_mul_of_nonneg_left k2 hsc0)
    _ = sc ed0 N / 2 := by ring

/-- Dyadic classes: the sum of `1/w` over a finite set of labels with `u0 ≤ w ≤ 2^M u0` is at most the sum over the
classes `[2^l u0, 2·2^l u0]` of (class count)/(2^l u0). -/
lemma dpFar_dyadic {ι : Type*} (S : Finset ι) (w : ι → ℝ) (u0 : ℝ) (hu0 : 0 < u0) (M : ℕ)
    (hw1 : ∀ i ∈ S, u0 ≤ w i) (hw2 : ∀ i ∈ S, w i ≤ 2 ^ M * u0) (cnt : ℕ → ℝ)
    (hcnt : ∀ l ∈ range (M + 1), ((S.filter fun i => 2 ^ l * u0 ≤ w i ∧ w i ≤ 2 * (2 ^ l * u0)).card : ℝ) ≤ cnt l) :
    ∑ i ∈ S, 1 / w i ≤ ∑ l ∈ range (M + 1), cnt l / (2 ^ l * u0) := by
  let P : ι → ℕ → Prop := fun i l => 2 ^ l * u0 ≤ w i ∧ w i ≤ 2 * (2 ^ l * u0)
  have hex : ∀ i ∈ S, ∃ l : ℕ, P i l := by
    intro i hi
    obtain ⟨l, h1, h2⟩ := dp_dyadic hu0 (hw1 i hi)
    refine ⟨l, h1, ?_⟩
    have e : (2 : ℝ) ^ (l + 1) * u0 = 2 * (2 ^ l * u0) := by ring
    rw [e] at h2; exact h2
  let g : ι → ℕ := fun i => Classical.epsilon (P i)
  have hgP : ∀ i ∈ S, P i (g i) := fun i hi => Classical.epsilon_spec (hex i hi)
  have hgM : ∀ i ∈ S, g i ∈ range (M + 1) := by
    intro i hi
    rw [Finset.mem_range]
    have h1 := (hgP i hi).1
    have h2 := hw2 i hi
    have h3 : (2 : ℝ) ^ (g i) ≤ 2 ^ M := le_of_mul_le_mul_right (h1.trans h2) hu0
    have h4 : g i ≤ M := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  calc ∑ i ∈ S, 1 / w i = ∑ l ∈ range (M + 1), ∑ i ∈ S with g i = l, 1 / w i :=
        (Finset.sum_fiberwise_of_maps_to hgM _).symm
    _ ≤ ∑ l ∈ range (M + 1), cnt l / (2 ^ l * u0) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hpos : 0 < 2 ^ l * u0 := by positivity
        have h1 : ∑ i ∈ S with g i = l, 1 / w i ≤ ∑ i ∈ S with g i = l, 1 / (2 ^ l * u0) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [mem_filter] at hi
          have h5 := (hgP i hi.1).1
          rw [hi.2] at h5
          exact one_div_le_one_div_of_le hpos h5
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 : ((S.filter fun i => g i = l).card : ℝ) ≤ ((S.filter fun i => P i l).card : ℝ) := by
          norm_cast
          apply Finset.card_le_card
          intro i hi
          rw [mem_filter] at hi ⊢
          refine ⟨hi.1, ?_⟩
          rw [← hi.2]; exact hgP i hi.1
        have h3 := hcnt l hl
        calc ∑ i ∈ S with g i = l, 1 / w i
            ≤ ((S.filter fun i => g i = l).card : ℝ) * (1 / (2 ^ l * u0)) := h1
          _ ≤ cnt l * (1 / (2 ^ l * u0)) := mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
          _ = cnt l / (2 ^ l * u0) := by ring

/-- `∑_{l<M+1} 1/(2^l u0) ≤ 2/u0`. -/
lemma dpFar_geom (u0 : ℝ) (hu0 : 0 < u0) (M : ℕ) :
    ∑ l ∈ range (M + 1), 1 / (2 ^ l * u0) ≤ 2 / u0 := by
  have e : ∀ l : ℕ, 1 / (2 ^ l * u0) = (1 / 2) ^ l * (1 / u0) := fun l => by
    rw [one_div_pow, one_div_mul_one_div]
  simp_rw [e]
  rw [← Finset.sum_mul]
  have h := sum_geometric_two_le (M + 1)
  calc (∑ l ∈ range (M + 1), (1 / 2 : ℝ) ^ l) * (1 / u0) ≤ 2 * (1 / u0) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 / u0 := by ring

/-- The top of the dyadic classes: `2N² ≤ 2^M · 10 sc eU N` for `M ≥ (4/log 2) logScale N`. -/
lemma dpFar_top (hN3 : 3 ≤ N) (M : ℕ) (hM : (4 / Real.log 2) * logScale N ≤ M) (x : ℝ)
    (hx : x ≤ 2 * (N : ℝ) ^ 2) : x ≤ 2 ^ M * (10 * sc eU N) := by
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : logScale N = Real.log (2 * N) := rfl
  have h1 : (2 : ℝ) ^ ((4 / Real.log 2) * logScale N) = (2 * (N : ℝ)) ^ 4 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hL]
    have e : Real.log 2 * (4 / Real.log 2 * Real.log (2 * N)) = Real.log ((2 * N) ^ 4) := by
      rw [Real.log_pow]; field_simp; push_cast; ring
    rw [e, Real.exp_log (by positivity)]
  have hpowM : (2 * (N : ℝ)) ^ 4 ≤ 2 ^ M := by
    have h2 : (2 : ℝ) ^ ((4 / Real.log 2) * logScale N) ≤ (2 : ℝ) ^ ((M : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hM
    rw [h1, Real.rpow_natCast] at h2
    exact h2
  have hsU : (N : ℝ)⁻¹ ≤ sc eU N := by
    have e1 : sc (-1) N = (N : ℝ)⁻¹ := by unfold sc; rw [Real.rpow_neg_one]
    rw [← e1]; unfold sc
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold eU eta; norm_num)
  have hpos : 0 < sc eU N := Real.rpow_pos_of_pos hNpos _
  have h3 : (2 * (N : ℝ)) ^ 4 * (10 * sc eU N) ≤ 2 ^ M * (10 * sc eU N) :=
    mul_le_mul_of_nonneg_right hpowM (by linarith)
  have h4 : (2 * (N : ℝ)) ^ 4 * (10 * (N : ℝ)⁻¹) ≤ (2 * (N : ℝ)) ^ 4 * (10 * sc eU N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : (2 * (N : ℝ)) ^ 4 * (10 * (N : ℝ)⁻¹) = 160 * (N : ℝ) ^ 3 := by
    field_simp; ring
  have h6 : 2 * (N : ℝ) ^ 2 ≤ 160 * (N : ℝ) ^ 3 := by nlinarith
  linarith

end ChaosF.Proofs

end
