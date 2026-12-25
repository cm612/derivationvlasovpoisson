module

public import ChaosF.Section3.Proofs.SparseSum

/-! # Part F, Section 3: the budgets of the cells of the first family (elementary bounds, `ss_E`, `ss_Dloc`, `ss_B`, `ss_loc`)

Elementary bounds on `min(u,V)/V²`, the level at the points of a cell, and the estimates of the exterior, the
D-part and the B-part of the budgets summed over the centres of one size. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `min(u,V)/V² ≤ 4L⁴ min(u,K)/K²` for `0 < K ≤ 2L²V`. -/
lemma ss_mint {u K V L : ℝ} (hK : 0 < K) (hKV : K ≤ 2 * L ^ 2 * V) (hV : 0 < V) (hu : 0 ≤ u) (hL : 1 ≤ L) :
    min u V / V ^ 2 ≤ 4 * L ^ 4 * (min u K / K ^ 2) := by
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hK2 : K ^ 2 ≤ 4 * L ^ 4 * V ^ 2 := by
    have h1 : K ^ 2 ≤ (2 * L ^ 2 * V) ^ 2 := by nlinarith
    nlinarith [h1]
  rcases le_total u K with huK | huK
  · rw [min_eq_left huK]
    calc min u V / V ^ 2 ≤ u / V ^ 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ 4 * L ^ 4 * (u / K ^ 2) := by
          rw [show 4 * L ^ 4 * (u / K ^ 2) = (4 * L ^ 4 * u) / K ^ 2 by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hK2 hu]
  · rw [min_eq_right huK]
    have hKle : K ≤ 4 * L ^ 4 * V := by nlinarith
    calc min u V / V ^ 2 ≤ V / V ^ 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 4 * L ^ 4 * (K / K ^ 2) := by
          rw [show 4 * L ^ 4 * (K / K ^ 2) = 4 * L ^ 4 * K / K ^ 2 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hKle (le_of_lt (mul_pos hK hV))]

/-- The first-family and second-family budgets `Φ` of the cells (`budget` with the cut-off times). -/
noncomputable def ssPhi1 (c₀ : ℝ) (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf V : ℝ) (c : Phase) : ℝ :=
  budget c₀ ζ P.ε A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c)

noncomputable def ssPhi2 (c₀ : ℝ) (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf V : ℝ) (n : ℕ) (c : Phase) : ℝ :=
  budget c₀ ζ P.ε A (P.HV N V) (n * P.HV N V) V c γ f (n * P.HV N V) (st_T2 P A entry γ tf V n c)

/-- Points of a first-family cell have level at most `2 L² V`. -/
lemma ss_K (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (c C₁ : ℝ) (m : ℕ)
    (hA : P.Admissible N c C₁ m) (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2) (tf V : ℝ) (q z : Phase) (t : ℝ)
    (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hV : 0 < V) (ht : t ∈ Ico 0 (st_T1 P A entry γ tf V q))
    (hz : ‖mark P.H 0 t z - q‖ ≤ bigRadius N V) :
    level P A entry γ t (mark P.H 0 t z) ≤ 2 * logScale N ^ 2 * V := by
  have hWr := hA.pos.2.2.2.2.1
  have hH := hA.pos.2.2.2.1
  have hR := R1_pos (N := N) P hN hA.pos.2.2.2.2.2
  have hlev := st_T1_lt P A entry γ tf V q h0 hWr hH hR ht
  have ht2 : t ≤ 2 * P.H := (ht.2.le.trans (st_T1_le P A entry γ tf V q h0)).trans htf
  have hlip := sl_lip P A entry γ c C₁ m hA hN hL t ht2 (mark P.H 0 t z) q
  have hdiv : ‖mark P.H 0 t z - q‖ / 1000 ≤ bigRadius N V / 1000 :=
    div_le_div_of_nonneg_right hz (by norm_num)
  unfold bigRadius at hdiv
  have hLV : 0 ≤ logScale N ^ 2 * V := by positivity
  have h1 := (le_abs_self _).trans hlip
  linarith

/-- Weighted overlap: `∑_c ∑_{i near c} g i ≤ K ∑_i g i` for `g ≥ 0`. -/
lemma sb_wsum {K : ℝ} (S : Finset Phase) (A : Finset (Fin N)) (z : Fin N → Phase) (R : ℝ)
    (hK : ∀ i, ((S.filter (fun c => ‖z i - c‖ ≤ R)).card : ℝ) ≤ K) (g : Fin N → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ c ∈ S, ∑ i ∈ A.filter (fun i => ‖z i - c‖ ≤ R), g i ≤ K * ∑ i ∈ A, g i := by
  have h1 : ∀ c ∈ S, ∑ i ∈ A.filter (fun i => ‖z i - c‖ ≤ R), g i =
      ∑ i ∈ A, if ‖z i - c‖ ≤ R then g i else 0 := fun c _ => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ c ∈ S, (if ‖z i - c‖ ≤ R then g i else 0)
      = ((S.filter (fun c => ‖z i - c‖ ≤ R)).card : ℝ) * g i := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * g i := mul_le_mul_of_nonneg_right (hK i) (hg i)

/-- The exterior part of the budgets `E_c`, summed over the centres of one size: `≤ C L¹² k`. -/
lemma ss_E (ζ : ℝ → ℝ) (C₀ C₁ c : ℝ) (m : ℕ) (hc : 0 < c) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (P : Params) (M₀ : ℕ) (tf : ℝ) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (V : ℝ),
      P.Admissible N c C₁ m → tf ∈ Icc (0 : ℝ) (2 * P.H) → Given ζ P A entry γ f tf C₀ m → P.IsSize N V →
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) ≤
        C * logScale N ^ 12 * P.k := by
  obtain ⟨Cs, hCs, hsb⟩ := sb_count
  refine ⟨Cs * 100 ^ 6 * (C₀ + 1), by positivity, ?_⟩
  intro N hN P M₀ tf A entry γ f V hA htf hG hV
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : 1 ≤ logScale N := st_logScale_one hN
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hk1 : 1 ≤ P.k := hA.pos.2.1
  have hVWr : P.Wr ≤ V := by
    obtain ⟨l, rfl, -⟩ := hV
    exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hNc : (N : ℝ) ^ (-c) ≤ 1 := sn_pow_le_one hN (by linarith)
  have hHV : P.H ≤ V := (hA.H_Wr.trans (mul_le_of_le_one_left hWr.le hNc)).trans hVWr
  have hV0 : 0 < V := lt_of_lt_of_le hWr hVWr
  have h0 : 0 ≤ tf := htf.1
  have hstl : ∀ q ∈ st_ctr V ((N : ℝ) ^ M₀), IsLattice V q := fun q hq => ((st_mem hV0 q).1 hq).1
  set K : ℝ := Cs * (100 * logScale N ^ 2) ^ 6 with hKdef
  have hKc : ∀ z : Phase, ((st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => ‖z - q‖ ≤ bigRadius N V)).card
      ≤ Cs * (100 * logScale N ^ 2) ^ 6 := by
    intro z
    exact hsb V (100 * logScale N ^ 2) _ hV0 (by nlinarith) hstl z
  have hK0 : 0 ≤ K := by
    rw [hKdef]; exact mul_nonneg hCs.le (by positivity)
  have hint : ∀ q, IntervalIntegrable (fun t => ∑ i ∈ near A P.H 0 t (bigRadius N V) q (γ t), ‖f t i‖ / V)
      volume 0 tf := fun q =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (sci_E_int hG.system P.H 0 V (bigRadius N V) q)
  have hTq : ∀ q, budgetE A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) ≤
      ∫ t in (0 : ℝ)..tf, ∑ i ∈ near A P.H 0 t (bigRadius N V) q (γ t), ‖f t i‖ / V := fun q =>
    intervalIntegral.integral_mono_interval (le_refl 0) (st_T1_nonneg P A entry γ tf V q h0)
      (st_T1_le P A entry γ tf V q h0)
      (ae_of_all _ fun t => Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) hV0.le) (hint q)
  have hIntL : IntegrableOn (fun t => ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      ∑ i ∈ near A P.H 0 t (bigRadius N V) q (γ t), ‖f t i‖ / V) (Icc 0 tf) :=
    by
      have := integrable_finsetSum' (μ := volume.restrict (Icc 0 tf)) (st_ctr V ((N : ℝ) ^ M₀))
        (f := fun q t => ∑ i ∈ near A P.H 0 t (bigRadius N V) q (γ t), ‖f t i‖ / V)
        (fun q _ => sci_E_int hG.system P.H 0 V (bigRadius N V) q)
      show Integrable _ (volume.restrict (Icc 0 tf))
      convert this using 1
      funext t
      simp only [Finset.sum_apply]
  have hIntR : IntervalIntegrable (fun t => K * ∑ i ∈ A, ‖f t i‖ / V) volume 0 tf := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h0]
    exact ContinuousOn.mul continuousOn_const
      (continuousOn_finsetSum _ fun i hi => ((hG.system.exterior i hi).norm).div_const V)
  have hmain : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) ≤
      ∫ t in (0 : ℝ)..tf, K * ∑ i ∈ A, ‖f t i‖ / V := by
    calc ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q)
        ≤ ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
            ∫ t in (0 : ℝ)..tf, ∑ i ∈ near A P.H 0 t (bigRadius N V) q (γ t), ‖f t i‖ / V :=
          Finset.sum_le_sum fun q _ => hTq q
      _ = ∫ t in (0 : ℝ)..tf, ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
            ∑ i ∈ near A P.H 0 t (bigRadius N V) q (γ t), ‖f t i‖ / V :=
          (intervalIntegral.integral_finsetSum fun q _ => hint q).symm
      _ ≤ ∫ t in (0 : ℝ)..tf, K * ∑ i ∈ A, ‖f t i‖ / V := by
          refine intervalIntegral.integral_mono_on h0 ?_ hIntR fun t _ => ?_
          · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr hIntL
          · exact sb_wsum (st_ctr V ((N : ℝ) ^ M₀)) A (fun i => mark P.H 0 t (γ t i)) (bigRadius N V)
              (fun i => hKc _) (fun i => ‖f t i‖ / V) (fun i => div_nonneg (norm_nonneg _) hV0.le)
  have hI : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ / V ≤ C₀ * P.k * P.H / V := by
    have e1 : (fun t => ∑ i ∈ A, ‖f t i‖ / V) = fun t => (∑ i ∈ A, ‖f t i‖) / V := by
      funext t; rw [Finset.sum_div]
    rw [e1, intervalIntegral.integral_div]
    exact div_le_div_of_nonneg_right hG.exterior hV0.le
  have hq : C₀ * P.k * P.H / V ≤ C₀ * P.k := by
    rw [div_le_iff₀ hV0]
    exact mul_le_mul_of_nonneg_left hHV (mul_nonneg hC₀ (by linarith))
  calc ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q)
      ≤ ∫ t in (0 : ℝ)..tf, K * ∑ i ∈ A, ‖f t i‖ / V := hmain
    _ = K * ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ / V := intervalIntegral.integral_const_mul _ _
    _ ≤ K * (C₀ * P.k) := mul_le_mul_of_nonneg_left (hI.trans hq) hK0
    _ = (Cs * 100 ^ 6 * logScale N ^ 12) * (C₀ * P.k) := by rw [hKdef]; ring
    _ ≤ (Cs * 100 ^ 6 * logScale N ^ 12) * ((C₀ + 1) * P.k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
            (mul_nonneg (mul_nonneg hCs.le (by norm_num)) (pow_nonneg (by linarith) 12))
    _ = Cs * 100 ^ 6 * (C₀ + 1) * logScale N ^ 12 * P.k := by ring

/-- Uniform overlap count of the centres of one size, with the radius `bigRadius N V`. -/
lemma ss_cnt : ∃ Cs : ℝ, 0 < Cs ∧ ∀ N : ℕ, 2 ≤ N → ∀ (M₀ : ℕ) (V : ℝ) (z : Phase), 0 < V →
    ((st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => ‖z - q‖ ≤ bigRadius N V)).card ≤
      Cs * (100 * logScale N ^ 2) ^ 6 := by
  obtain ⟨Cs, hCs, hsb⟩ := sb_count
  refine ⟨Cs, hCs, fun N hN M₀ V z hV0 => ?_⟩
  have hL1 : 1 ≤ logScale N := st_logScale_one hN
  have hstl : ∀ q ∈ st_ctr V ((N : ℝ) ^ M₀), IsLattice V q := fun q hq => ((st_mem hV0 q).1 hq).1
  exact hsb V (100 * logScale N ^ 2) _ hV0 (by nlinarith) hstl z

/-- The number of labels near the centres at time `0`, summed over the centres of one size. -/
lemma ss_card0 (ζ : ℝ → ℝ) (C₀ C₁ c : ℝ) (m : ℕ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (P : Params) (M₀ : ℕ) (tf : ℝ) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (V : ℝ),
      P.Admissible N c C₁ m → tf ∈ Icc (0 : ℝ) (2 * P.H) → Given ζ P A entry γ f tf C₀ m → P.IsSize N V →
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ((near A P.H 0 0 (bigRadius N V) q (γ 0)).card : ℝ) ≤
        C * logScale N ^ 12 * P.k := by
  obtain ⟨Cs, hCs, hcnt⟩ := ss_cnt
  refine ⟨Cs * 100 ^ 6, mul_pos hCs (by norm_num), ?_⟩
  intro N hN P M₀ tf A entry γ f V hA htf hG hV
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hVWr : P.Wr ≤ V := by
    obtain ⟨l, rfl, -⟩ := hV
    exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hV0 : 0 < V := lt_of_lt_of_le hWr hVWr
  have hL1 : 1 ≤ logScale N := st_logScale_one hN
  have hsum := sb_sum (st_ctr V ((N : ℝ) ^ M₀)) A (fun i => mark P.H 0 0 (γ 0 i)) (bigRadius N V)
    (fun i => hcnt N hN M₀ V _ hV0)
  have hK0 : 0 ≤ Cs * (100 * logScale N ^ 2) ^ 6 := mul_nonneg hCs.le (by positivity)
  calc ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ((near A P.H 0 0 (bigRadius N V) q (γ 0)).card : ℝ)
      ≤ Cs * (100 * logScale N ^ 2) ^ 6 * A.card := hsum
    _ ≤ Cs * (100 * logScale N ^ 2) ^ 6 * P.k := mul_le_mul_of_nonneg_left hG.card hK0
    _ = Cs * 100 ^ 6 * logScale N ^ 12 * P.k := by ring

/-- `2 L² V ≤ L⁴ V` once `3 ≤ L²`. -/
lemma ss_L4 {L V : ℝ} (hL : 3 ≤ L ^ 2) (hV : 0 < V) : 2 * L ^ 2 * V ≤ L ^ 4 * V := by
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2) hV.le) (show (0 : ℝ) ≤ L ^ 2 - 2 by linarith)]

/-- One pair: the D-term of the cell with size `V` is at most `4L⁴` times the term at the level `Pl ≤ 2L²V`. -/
lemma ss_pair_bound {pF u Pl V L : ℝ} (hpF : 0 ≤ pF) (hu : 0 ≤ u) (hPl : 0 < Pl) (hPlV : Pl ≤ 2 * L ^ 2 * V)
    (hV : 0 < V) (hL : 1 ≤ L) :
    pF * min u V / V ^ 2 ≤ 4 * L ^ 4 * (pF * min u Pl / Pl ^ 2) := by
  have := mul_le_mul_of_nonneg_left (ss_mint hPl hPlV hV hu hL) hpF
  calc pF * min u V / V ^ 2 = pF * (min u V / V ^ 2) := by ring
    _ ≤ pF * (4 * L ^ 4 * (min u Pl / Pl ^ 2)) := this
    _ = 4 * L ^ 4 * (pF * min u Pl / Pl ^ 2) := by ring

/-- Overlap for pairs touching a centre (one endpoint near it): `∑_c ∑_{i<j, i or j near c} g ≤ 2K ∑_{i<j} g`. -/
lemma ss_or {K : ℝ} (S : Finset Phase) (A : Finset (Fin N)) (T : Phase → Finset (Fin N))
    (hK : ∀ i ∈ A, ((S.filter (fun c => i ∈ T c)).card : ℝ) ≤ K) (g : Fin N → Fin N → ℝ)
    (hg : ∀ i j, 0 ≤ g i j) :
    ∑ c ∈ S, ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ (i ∈ T c ∨ j ∈ T c) then g i j else 0) ≤
      2 * K * ∑ i ∈ A, ∑ j ∈ A, (if i < j then g i j else 0) := by
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hij : i < j
  · simp only [hij, true_and, if_true]
    have h1 : ∀ c ∈ S, (if i ∈ T c ∨ j ∈ T c then g i j else 0) ≤
        (if i ∈ T c then g i j else 0) + (if j ∈ T c then g i j else 0) := by
      intro c _
      by_cases h1 : i ∈ T c <;> by_cases h2 : j ∈ T c <;> simp [h1, h2, hg i j]
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [Finset.sum_add_distrib]
    have hc1 : ∑ c ∈ S, (if i ∈ T c then g i j else 0) = ((S.filter (fun c => i ∈ T c)).card : ℝ) * g i j := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc2 : ∑ c ∈ S, (if j ∈ T c then g i j else 0) = ((S.filter (fun c => j ∈ T c)).card : ℝ) * g i j := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hc1, hc2]
    have e1 := mul_le_mul_of_nonneg_right (hK i hi) (hg i j)
    have e2 := mul_le_mul_of_nonneg_right (hK j hj) (hg i j)
    linarith
  · simp [hij]

end ChaosF.Proofs
