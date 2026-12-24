module

public import ChaosF.Section3.Proofs.SparseSum5

/-! # Part F, Section 3: the second-family bound (`ss_glob2`)

Continues `SparseSum5`: the budgets `Φ` of the second-family cells (slabs of length `HV`) of one size
`V` with `R1 / L⁵ < V ≤ 2 R0` are summed over the slabs and the centres. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- **Item 10, `ss_glob2`**: the budgets of the second-family cells of one size, summed over the slabs and the
centres, are bounded by `L^(m+17) (k H/HV + k² W s / V²)`. -/
lemma ss_glob2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (C₀ C₁ c c₀ : ℝ) (m M₀ : ℕ) (hc : 0 < c) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hC₁ : 1 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, 0 ≤ P.ν → P.Admissible N c C₁ m →
      ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
        (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m → ∀ V : ℝ, P.IsSize N V →
        P.R1 N / logScale N ^ 5 < V → V ≤ 2 * P.R0 N →
        ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
          ssPhi2 c₀ ζ P A entry γ f tf V n q ≤
        C * logScale N ^ (m + 17) * (P.k * (P.H / P.HV N V) +
          P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) := by
  obtain ⟨Cs, hCs, hcnt⟩ := ss_cnt
  obtain ⟨N₁, hX⟩ := ss_exp c₀ hc₀ M₀ m
  obtain ⟨CD, hCD, hD⟩ := ss_Dglob ζ hζ M₀
  have hC1' : 0 ≤ C₁ := by linarith
  have hK0 : 0 ≤ Cs * 100 ^ 6 := mul_nonneg hCs.le (by norm_num)
  have hC6 : 0 ≤ C₁ + 2 * C₁ * (1 + C₁) := by
    have := mul_nonneg (mul_nonneg two_pos.le hC1') (by linarith : (0 : ℝ) ≤ 1 + C₁)
    linarith
  have hconst : 0 ≤ 3 * (Cs * 100 ^ 6 + 1) + Cs * 100 ^ 6 * C₀ + CD * (C₀ + 4 * (C₁ + 2 * C₁ * (1 + C₁))) +
      2 * (Cs * 100 ^ 6) * C₀ * C₁ := by
    have h1 : 0 ≤ CD * (C₀ + 4 * (C₁ + 2 * C₁ * (1 + C₁))) := mul_nonneg hCD.le (by linarith)
    have h2 : 0 ≤ Cs * 100 ^ 6 * C₀ := mul_nonneg hK0 hC₀
    have h3 : 0 ≤ 2 * (Cs * 100 ^ 6) * C₀ * C₁ := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hK0) hC₀) hC1'
    have h4 : 0 ≤ 3 * (Cs * 100 ^ 6 + 1) := by linarith
    linarith
  refine ⟨3 * (Cs * 100 ^ 6 + 1) + Cs * 100 ^ 6 * C₀ + CD * (C₀ + 4 * (C₁ + 2 * C₁ * (1 + C₁))) +
      2 * (Cs * 100 ^ 6) * C₀ * C₁ + 1, by linarith [hconst], N₁ + 4,
    fun N hN hN4 P hν hA tf htf A entry γ f G V hV hLV hVR0 => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN' : N₁ ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have h0 : 0 ≤ tf := htf.1
  have htf2 : tf ≤ 2 * P.H := htf.2
  have hk1 : 1 ≤ P.k := hA.pos.2.1
  have hk0 : 0 ≤ P.k := by linarith
  have hVWr : P.Wr ≤ V := by
    obtain ⟨l, rfl, -⟩ := hV
    exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hV0 : 0 < V := lt_of_lt_of_le hWr hVWr
  have hHV : P.H ≤ V := by
    have hN0 : (N : ℝ) ^ (-c) ≤ 1 := sn_pow_le_one hN2 (by linarith)
    calc P.H ≤ (N : ℝ) ^ (-c) * P.Wr := hA.H_Wr
      _ ≤ 1 * P.Wr := mul_le_mul_of_nonneg_right hN0 hWr.le
      _ ≤ V := by linarith
  have hWrN : (N : ℝ) ^ (-(m : ℝ)) ≤ P.Wr := (hA.poly P.Wr (by simp)).1
  have hs0 : 0 ≤ Real.sqrt (charge N / P.ε) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (charge N / P.ε) ^ 2 = charge N / P.ε :=
    Real.sq_sqrt (div_nonneg (st_charge_nonneg N) hε.le)
  set s := Real.sqrt (charge N / P.ε) with hsdef
  have hR1pos : 0 < P.R1 N := by
    unfold Params.R1
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hW
  have hL5 : 0 < logScale N ^ 5 := pow_pos (by linarith) 5
  have hR1V : P.R1 N < logScale N ^ 5 * V := by
    have := (div_lt_iff₀ hL5).1 hLV
    linarith
  have hHVpos : 0 < P.HV N V := by
    unfold Params.HV
    exact mul_pos hH (lt_min one_pos (div_pos hR1pos hV0))
  have hHVle : P.HV N V ≤ P.H := by
    unfold Params.HV
    exact mul_le_of_le_one_right hH.le (min_le_left _ _)
  have hX1 : 1 ≤ P.H / P.HV N V := (one_le_div hHVpos).2 hHVle
  have hHVV : P.HV N V ≤ V := hHVle.trans hHV
  have hRflat : P.Rflat N ≤ P.R1 N := by
    unfold Params.Rflat
    have hp : (N : ℝ) ^ (-P.ν / 4) ≤ 1 := sn_pow_le_one hN2 (by linarith)
    exact mul_le_of_le_one_left hR1pos.le hp
  have hsW : s ≤ C₁ * P.W := sn_s_W P N hN2 hν hA
  have hsR : s ≤ C₁ * P.Rflat N := sn_s_Rflat P N hN2 hν hA
  have hsL : s ≤ C₁ * (logScale N ^ 5 * V) :=
    hsR.trans (mul_le_mul_of_nonneg_left (hRflat.trans hR1V.le) hC1')
  have hX6 : s * (P.H / P.HV N V) ≤ (C₁ + 2 * C₁ * (1 + C₁)) * P.W :=
    sn_6d P N hN2 hc.le hν hA hV0 hVR0
  -- the slabs
  have hnle : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), (n : ℝ) * P.HV N V ≤ tf := by
    intro n hn
    have h1 : n ≤ ⌊tf / P.HV N V⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have h2 : (n : ℝ) ≤ tf / P.HV N V :=
      (Nat.cast_le.2 h1).trans (Nat.floor_le (div_nonneg h0 hHVpos.le))
    rwa [le_div_iff₀ hHVpos] at h2
  have hMX : ((⌊tf / P.HV N V⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * (P.H / P.HV N V) := by
    have h1 : (⌊tf / P.HV N V⌋₊ : ℝ) ≤ tf / P.HV N V := Nat.floor_le (div_nonneg h0 hHVpos.le)
    have h2 : tf / P.HV N V ≤ 2 * (P.H / P.HV N V) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right htf2 hHVpos.le
    push_cast
    linarith
  have hsub : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      IsSystem ζ P.ε A ((n : ℝ) * P.HV N V) (min ((n : ℝ) * P.HV N V + P.HV N V) tf) γ f := fun n _ =>
    sc_isSystem_sub G.system (Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg n) hHVpos.le) (min_le_right _ _))
  have hlh : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      (n : ℝ) * P.HV N V ≤ min ((n : ℝ) * P.HV N V + P.HV N V) tf := fun n hn =>
    le_min (le_add_of_nonneg_right hHVpos.le) (hnle n hn)
  have hT2 : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∀ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      (n : ℝ) * P.HV N V ≤ st_T2 P A entry γ tf V n q ∧
        st_T2 P A entry γ tf V n q ≤ min ((n : ℝ) * P.HV N V + P.HV N V) tf := fun n hn q _ =>
    ⟨st_T2_ge P A entry γ tf V n q hHVpos.le, st_T2_le P A entry γ tf V n q hHVpos.le (hnle n hn)⟩
  have hKall : ∀ (a t : ℝ) (i : Fin N),
      (((st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => ‖mark (P.HV N V) a t (γ t i) - q‖ ≤ bigRadius N V)).card : ℝ)
        ≤ Cs * (100 * logScale N ^ 2) ^ 6 :=
    fun a t i => hcnt N hN2 M₀ V _ hV0
  have hK0' : 0 ≤ Cs * 100 ^ 6 * logScale N ^ 12 :=
    mul_nonneg (mul_nonneg hCs.le (by norm_num)) (pow_nonneg hL0 _)
  have hKall : ∀ (a t : ℝ) (i : Fin N),
      (((st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => ‖mark (P.HV N V) a t (γ t i) - q‖ ≤ bigRadius N V)).card : ℝ)
        ≤ Cs * 100 ^ 6 * logScale N ^ 12 := fun a t i =>
    (hcnt N hN2 M₀ V (mark (P.HV N V) a t (γ t i)) hV0).trans (le_of_eq (by ring))
  have hLm0 : 0 ≤ logScale N ^ m := pow_nonneg hL0 _
  have hLm1 : 1 ≤ logScale N ^ m := one_le_pow₀ hL1
  have hLz17 : 1 ≤ logScale N ^ 17 := one_le_pow₀ hL1
  have hLz12 : logScale N ^ 12 ≤ logScale N ^ 17 := pow_le_pow_right₀ hL1 (by norm_num)
  have h12 : logScale N ^ 12 ≤ logScale N ^ m * logScale N ^ 17 :=
    le_trans hLz12 (le_mul_of_one_le_left (pow_nonneg hL0 _) hLm1)
  have h12m : logScale N ^ 12 * logScale N ^ m ≤ logScale N ^ 17 * logScale N ^ m :=
    mul_le_mul_of_nonneg_right hLz12 hLm0
  have hM : 0 ≤ logScale N ^ m * logScale N ^ 17 := mul_nonneg hLm0 (pow_nonneg hL0 _)
  have hX0 : 0 ≤ P.H / P.HV N V := div_nonneg hH.le hHVpos.le
  have hkX : 0 ≤ P.k * (P.H / P.HV N V) := mul_nonneg hk0 hX0
  have hY : 0 ≤ P.k ^ 2 * P.W * s / V ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hW.le) hs0) (sq_nonneg V)
  have hDD0 : 0 ≤ CD * logScale N ^ 12 / V ^ 2 :=
    div_nonneg (mul_nonneg hCD.le (pow_nonneg hL0 _)) (sq_nonneg V)
  have hBB0 : 0 ≤ s ^ 2 / V ^ 3 := div_nonneg (sq_nonneg s) (pow_nonneg hV0.le 3)
  -- the slabs: cardinalities, exponential terms, and the three integral families
  have hcardS : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ((near A (P.HV N V) ((n : ℝ) * P.HV N V) ((n : ℝ) * P.HV N V)
        (bigRadius N V) q (γ ((n : ℝ) * P.HV N V))).card : ℝ) ≤ Cs * 100 ^ 6 * logScale N ^ 12 * P.k := by
    intro n _
    have h1 := sb_wsum (K := Cs * 100 ^ 6 * logScale N ^ 12) (st_ctr V ((N : ℝ) ^ M₀)) A
      (fun i => mark (P.HV N V) ((n : ℝ) * P.HV N V) ((n : ℝ) * P.HV N V) (γ ((n : ℝ) * P.HV N V) i))
      (bigRadius N V) (fun i => hKall _ _ i) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, near] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_left G.card hK0')
  have hA1 : ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      ((near A (P.HV N V) ((n : ℝ) * P.HV N V) ((n : ℝ) * P.HV N V)
        (bigRadius N V) q (γ ((n : ℝ) * P.HV N V))).card : ℝ) ≤
      ((⌊tf / P.HV N V⌋₊ + 1 : ℕ) : ℝ) * (Cs * 100 ^ 6 * logScale N ^ 12 * P.k) :=
    (Finset.sum_le_sum hcardS).trans
      (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
  have hexpS : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), Real.exp (-c₀ * logScale N ^ 2) ≤ 1 := fun _ _ =>
    hX N hN' hN2 P.Wr V hWr hWrN hVWr
  have hA2 : ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      Real.exp (-c₀ * logScale N ^ 2) ≤ ((⌊tf / P.HV N V⌋₊ + 1 : ℕ) : ℝ) :=
    (Finset.sum_le_sum hexpS).trans
      (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]))
  have hgcont : ContinuousOn (fun t => ∑ i ∈ A, ‖f t i‖ / V) (Icc 0 tf) :=
    continuousOn_finsetSum _ fun i hi' => ((G.system.exterior i hi').norm).div_const V
  have hgi : IntervalIntegrable (fun t => ∑ i ∈ A, ‖f t i‖ / V) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr hgcont.integrableOn_Icc
  have hEn : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A (P.HV N V) ((n : ℝ) * P.HV N V) V q γ f ((n : ℝ) * P.HV N V)
        (st_T2 P A entry γ tf V n q) ≤
      (Cs * 100 ^ 6 * logScale N ^ 12) * ∫ t in ((n : ℝ) * P.HV N V)..(min ((n : ℝ) * P.HV N V + P.HV N V) tf),
        ∑ i ∈ A, ‖f t i‖ / V :=
    fun n hn => sg_Eint A (st_ctr V ((N : ℝ) ^ M₀)) γ f (hsub n hn) (P.HV N V) ((n : ℝ) * P.HV N V) V hV0
      (Cs * 100 ^ 6 * logScale N ^ 12) (fun t _ i => hKall _ t i) (fun q => st_T2 P A entry γ tf V n q)
      (fun q hq => hT2 n hn q hq) (hlh n hn)
  have hEt : ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      (Cs * 100 ^ 6 * logScale N ^ 12) * ∫ t in ((n : ℝ) * P.HV N V)..(min ((n : ℝ) * P.HV N V + P.HV N V) tf),
        ∑ i ∈ A, ‖f t i‖ / V =
      (Cs * 100 ^ 6 * logScale N ^ 12) * ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ / V := by
    rw [← Finset.mul_sum, sg_tile h0 hHVpos hgi]
  have hE := (Finset.sum_le_sum hEn).trans_eq hEt
  have hgH : IntervalIntegrable (fun t => sgH ζ P.ε A (P.HV N V) γ t) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr
      (sg_H_cont ζ hζ hε A (P.HV N V) G.system).integrableOn_Icc
  have hDn : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A (P.HV N V) ((n : ℝ) * P.HV N V) V q γ
        ((n : ℝ) * P.HV N V) (st_T2 P A entry γ tf V n q) ≤
      (CD * logScale N ^ 12 / V ^ 2) * ∫ t in ((n : ℝ) * P.HV N V)..(min ((n : ℝ) * P.HV N V + P.HV N V) tf),
        sgH ζ P.ε A (P.HV N V) γ t :=
    fun n hn => hD N hN2 P A γ f ((n : ℝ) * P.HV N V) (min ((n : ℝ) * P.HV N V + P.HV N V) tf) (P.HV N V)
      ((n : ℝ) * P.HV N V) V (fun q => st_T2 P A entry γ tf V n q) hε hHVpos hV0 (hsub n hn) (hlh n hn)
      (hT2 n hn)
  have hDt : ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      (CD * logScale N ^ 12 / V ^ 2) * ∫ t in ((n : ℝ) * P.HV N V)..(min ((n : ℝ) * P.HV N V + P.HV N V) tf),
        sgH ζ P.ε A (P.HV N V) γ t =
      (CD * logScale N ^ 12 / V ^ 2) * ∫ t in (0 : ℝ)..tf, sgH ζ P.ε A (P.HV N V) γ t := by
    rw [← Finset.mul_sum, sg_tile h0 hHVpos hgH]
  have hD' := (Finset.sum_le_sum hDn).trans_eq hDt
  have hgB : IntervalIntegrable (fun t => sgBeta ζ P.ε A γ f t) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr
      (sg_beta_cont ζ hζ hε A G.system).integrableOn_Icc
  have hBn : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A (P.HV N V) ((n : ℝ) * P.HV N V) V q γ f
        ((n : ℝ) * P.HV N V) (st_T2 P A entry γ tf V n q) ≤
      charge N / P.ε / V ^ 3 * ((Cs * 100 ^ 6 * logScale N ^ 12) *
        ∫ t in ((n : ℝ) * P.HV N V)..(min ((n : ℝ) * P.HV N V + P.HV N V) tf), sgBeta ζ P.ε A γ f t) :=
    fun n hn => sg_Bint ζ hζ hε A (st_ctr V ((N : ℝ) ^ M₀)) γ f (hsub n hn) (P.HV N V) ((n : ℝ) * P.HV N V) V
      hV0 (Cs * 100 ^ 6 * logScale N ^ 12) (fun t _ i => hKall _ t i) (fun q => st_T2 P A entry γ tf V n q)
      (fun q hq => hT2 n hn q hq) (hlh n hn)
  have hBt : ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      charge N / P.ε / V ^ 3 * ((Cs * 100 ^ 6 * logScale N ^ 12) *
        ∫ t in ((n : ℝ) * P.HV N V)..(min ((n : ℝ) * P.HV N V + P.HV N V) tf), sgBeta ζ P.ε A γ f t) =
      charge N / P.ε / V ^ 3 * ((Cs * 100 ^ 6 * logScale N ^ 12) *
        ∫ t in (0 : ℝ)..tf, sgBeta ζ P.ε A γ f t) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sg_tile h0 hHVpos hgB]
  have hB' := (Finset.sum_le_sum hBn).trans_eq hBt
  rw [← hs2] at hB'
  -- the integrals
  have hIE : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ / V ≤ C₀ * P.k * (P.H / P.HV N V) := by
    have e : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ / V =
        (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖) / V := by
      rw [← intervalIntegral.integral_div]
      congr 1
      funext t
      rw [Finset.sum_div]
    rw [e]
    have h1 : (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖) / V ≤ (C₀ * P.k * P.H) / V :=
      div_le_div_of_nonneg_right G.exterior hV0.le
    have h2 : (C₀ * P.k * P.H) / V ≤ (C₀ * P.k * P.H) / P.HV N V :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC₀ hk0) hH.le) hHVpos hHVV
    have h3 : (C₀ * P.k * P.H) / P.HV N V = C₀ * P.k * (P.H / P.HV N V) := by ring
    linarith
  have hFr : ∀ t ∈ Icc (0 : ℝ) tf, ∀ i ∈ A, ∀ j ∈ A,
      pairF ζ P.ε (γ t) i j * ‖(γ t i).1 - (γ t j).1‖ ≤ 2 * (charge N / P.ε) := fun t _ i _ j _ => by
    unfold pairF
    exact sg_Fr ζ hζ N hε _
  have hH0 := sg_Hint ζ hζ hε A γ f h0 G.system (P.HV N V) hHVpos (2 * P.H) htf2 P.k G.card hk0
    (2 * (charge N / P.ε)) (C₀ * logScale N ^ m * P.k ^ 2 * P.W * s)
    (mul_nonneg two_pos.le (div_nonneg (st_charge_nonneg N) hε.le)) hFr G.work
  rw [← hs2] at hH0
  have hIDb : ∫ t in (0 : ℝ)..tf, sgH ζ P.ε A (P.HV N V) γ t ≤
      C₀ * logScale N ^ m * P.k ^ 2 * P.W * s + 4 * P.k ^ 2 * ((C₁ + 2 * C₁ * (1 + C₁)) * P.W * s) := by
    have hq : s ^ 2 * (P.H / P.HV N V) ≤ (C₁ + 2 * C₁ * (1 + C₁)) * P.W * s := by
      have := mul_le_mul_of_nonneg_left hX6 hs0
      linarith [this]
    have hw : 2 * P.H * (P.k ^ 2 * (2 * s ^ 2) / P.HV N V) =
        4 * P.k ^ 2 * (s ^ 2 * (P.H / P.HV N V)) := by ring
    have hw2 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 4 * P.k ^ 2)
    linarith [hH0, hw, hw2]
  have hIB : ∫ t in (0 : ℝ)..tf, sgBeta ζ P.ε A γ f t ≤
      C₀ * P.k ^ 2 * P.H + C₀ * logScale N ^ m * P.k ^ 2 * P.W := by
    have hbt := sg_beta_total ζ hζ hε A γ f h0 G.system P.k G.card
    have hex := mul_le_mul_of_nonneg_left G.exterior hk0
    have htri : ∫ t in (0 : ℝ)..tf, sgTri ζ P.ε A γ t ≤ C₀ * logScale N ^ m * P.k ^ 2 * P.W := G.triple
    have e : P.k * (C₀ * P.k * P.H) = C₀ * P.k ^ 2 * P.H := by ring
    linarith only [hbt, hex, htri, e]
  have hBk : s ^ 2 / V ^ 3 * (C₀ * P.k ^ 2 * P.H + C₀ * logScale N ^ m * P.k ^ 2 * P.W) ≤
      (C₀ * C₁ + C₀ * C₁ * (logScale N ^ m * logScale N ^ 5)) * (P.k ^ 2 * P.W * s / V ^ 2) := by
    have hq0 : 0 ≤ s / V ^ 2 := div_nonneg hs0 (sq_nonneg V)
    have hr0 : 0 ≤ s / V := div_nonneg hs0 hV0.le
    have hsv : s ^ 2 / V ^ 3 = (s / V ^ 2) * (s / V) := by ring
    have hrH : s / V * P.H ≤ C₁ * P.W := by
      calc s / V * P.H ≤ s / V * V := mul_le_mul_of_nonneg_left hHV hr0
        _ = s := div_mul_cancel₀ s hV0.ne'
        _ ≤ C₁ * P.W := hsW
    have hrL : s / V ≤ C₁ * logScale N ^ 5 := by
      rw [div_le_iff₀ hV0]
      linarith [hsL]
    have hC0k : 0 ≤ C₀ * P.k ^ 2 := mul_nonneg hC₀ (sq_nonneg _)
    have hC0Lk : 0 ≤ C₀ * logScale N ^ m * P.k ^ 2 * P.W :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₀ hLm0) (sq_nonneg _)) hW.le
    have h1 : (s / V ^ 2) * ((s / V) * P.H) ≤ (s / V ^ 2) * (C₁ * P.W) :=
      mul_le_mul_of_nonneg_left hrH hq0
    have h2 : (s / V ^ 2) * (s / V) ≤ (s / V ^ 2) * (C₁ * logScale N ^ 5) :=
      mul_le_mul_of_nonneg_left hrL hq0
    have h3 := mul_le_mul_of_nonneg_left h1 hC0k
    have h4 := mul_le_mul_of_nonneg_left h2 hC0Lk
    rw [hsv]
    calc (s / V ^ 2) * (s / V) * (C₀ * P.k ^ 2 * P.H + C₀ * logScale N ^ m * P.k ^ 2 * P.W)
        = C₀ * P.k ^ 2 * ((s / V ^ 2) * ((s / V) * P.H)) +
          C₀ * logScale N ^ m * P.k ^ 2 * P.W * ((s / V ^ 2) * (s / V)) := by ring
      _ ≤ C₀ * P.k ^ 2 * ((s / V ^ 2) * (C₁ * P.W)) +
          C₀ * logScale N ^ m * P.k ^ 2 * P.W * ((s / V ^ 2) * (C₁ * logScale N ^ 5)) := add_le_add h3 h4
      _ = (C₀ * C₁ + C₀ * C₁ * (logScale N ^ m * logScale N ^ 5)) * (P.k ^ 2 * P.W * s / V ^ 2) := by ring
  -- the four families, bounded by multiples of `M * Y1` (`Y1 = k X`) and `M * Y` (`Y = k² W s / V²`)
  have hq1 : P.H / P.HV N V ≤ P.k * (P.H / P.HV N V) := le_mul_of_one_le_left hX0 hk1
  have hq2 : P.k * (P.H / P.HV N V) ≤ (logScale N ^ m * logScale N ^ 17) * (P.k * (P.H / P.HV N V)) :=
    le_mul_of_one_le_left hkX (one_le_mul_of_one_le_of_one_le hLm1 hLz17)
  have hcoef : 0 ≤ Cs * 100 ^ 6 := mul_nonneg hCs.le (by norm_num)
  have hcoef2 : 0 ≤ Cs * 100 ^ 6 * C₀ := mul_nonneg hcoef hC₀
  have hcoef4 : 0 ≤ Cs * 100 ^ 6 * C₀ * C₁ := mul_nonneg hcoef2 hC1'
  have hz1 : logScale N ^ 17 ≤ logScale N ^ m * logScale N ^ 17 :=
    le_mul_of_one_le_left (pow_nonneg hL0 _) hLm1
  have hKk : 0 ≤ Cs * 100 ^ 6 * logScale N ^ 12 * P.k := mul_nonneg hK0' hk0
  have p1 := mul_le_mul_of_nonneg_right hMX hKk
  have p2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLz12 hcoef) hkX
  have p3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hcoef) hkX
  have F1 : ((⌊tf / P.HV N V⌋₊ + 1 : ℕ) : ℝ) * (Cs * 100 ^ 6 * logScale N ^ 12 * P.k) +
      ((⌊tf / P.HV N V⌋₊ + 1 : ℕ) : ℝ) ≤
      3 * (Cs * 100 ^ 6 + 1) * (logScale N ^ m * logScale N ^ 17) * (P.k * (P.H / P.HV N V)) := by
    linarith [p1, p2, p3, hMX, hq1, hq2]
  have f2a := mul_le_mul_of_nonneg_left hIE hK0'
  have f2b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLz12 hcoef2) hkX
  have f2c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hcoef2) hkX
  have F2 : (Cs * 100 ^ 6 * logScale N ^ 12) * ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ / V ≤
      Cs * 100 ^ 6 * C₀ * (logScale N ^ m * logScale N ^ 17) * (P.k * (P.H / P.HV N V)) := by
    linarith [f2a, f2b, f2c]
  have f3a := mul_le_mul_of_nonneg_left hIDb hDD0
  have f3b : CD * logScale N ^ 12 / V ^ 2 * (C₀ * logScale N ^ m * P.k ^ 2 * P.W * s +
      4 * P.k ^ 2 * ((C₁ + 2 * C₁ * (1 + C₁)) * P.W * s)) =
      CD * C₀ * (logScale N ^ 12 * logScale N ^ m) * (P.k ^ 2 * P.W * s / V ^ 2) +
      4 * CD * (C₁ + 2 * C₁ * (1 + C₁)) * logScale N ^ 12 * (P.k ^ 2 * P.W * s / V ^ 2) := by
    ring
  have hCC : 0 ≤ CD * C₀ := mul_nonneg hCD.le hC₀
  have hC4 : 0 ≤ 4 * CD * (C₁ + 2 * C₁ * (1 + C₁)) := mul_nonneg (mul_nonneg (by norm_num) hCD.le) hC6
  have f3c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12m hCC) hY
  have f3d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hC4) hY
  have F3 : CD * logScale N ^ 12 / V ^ 2 * ∫ t in (0 : ℝ)..tf, sgH ζ P.ε A (P.HV N V) γ t ≤
      CD * (C₀ + 4 * (C₁ + 2 * C₁ * (1 + C₁))) * (logScale N ^ m * logScale N ^ 17) *
        (P.k ^ 2 * P.W * s / V ^ 2) := by
    linarith [f3a, f3b, f3c, f3d]
  have BBK : 0 ≤ s ^ 2 / V ^ 3 * (Cs * 100 ^ 6 * logScale N ^ 12) := mul_nonneg hBB0 hK0'
  have f4a := mul_le_mul_of_nonneg_left hIB BBK
  have f4b := mul_le_mul_of_nonneg_left hBk hK0'
  have f4c : (Cs * 100 ^ 6 * logScale N ^ 12) * ((C₀ * C₁ + C₀ * C₁ * (logScale N ^ m * logScale N ^ 5)) *
      (P.k ^ 2 * P.W * s / V ^ 2)) =
      Cs * 100 ^ 6 * C₀ * C₁ * logScale N ^ 12 * (P.k ^ 2 * P.W * s / V ^ 2) +
      Cs * 100 ^ 6 * C₀ * C₁ * (logScale N ^ m * logScale N ^ 17) * (P.k ^ 2 * P.W * s / V ^ 2) := by
    ring
  have f4d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hcoef4) hY
  have F4 : s ^ 2 / V ^ 3 * ((Cs * 100 ^ 6 * logScale N ^ 12) * ∫ t in (0 : ℝ)..tf, sgBeta ζ P.ε A γ f t) ≤
      2 * (Cs * 100 ^ 6) * C₀ * C₁ * (logScale N ^ m * logScale N ^ 17) * (P.k ^ 2 * P.W * s / V ^ 2) := by
    linarith [f4a, f4b, f4c, f4d]
  -- nonnegativity of the coefficients
  have hbnn : 0 ≤ CD * (C₀ + 4 * (C₁ + 2 * C₁ * (1 + C₁))) + 2 * (Cs * 100 ^ 6) * C₀ * C₁ := by
    have h1 : 0 ≤ CD * (C₀ + 4 * (C₁ + 2 * C₁ * (1 + C₁))) := mul_nonneg hCD.le (by linarith)
    have h2 : 0 ≤ 2 * (Cs * 100 ^ 6) * C₀ * C₁ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcoef) hC₀) hC1'
    linarith
  have ha1nn : 0 ≤ 3 * (Cs * 100 ^ 6 + 1) + Cs * 100 ^ 6 * C₀ := by
    have h1 : 0 ≤ Cs * 100 ^ 6 * C₀ := hcoef2
    have h2 : 0 ≤ 3 * (Cs * 100 ^ 6 + 1) := by linarith
    linarith
  have fact1 := mul_nonneg hbnn (mul_nonneg hM hkX)
  have fact2 := mul_nonneg ha1nn (mul_nonneg hM hY)
  have fact3 := mul_nonneg hM hkX
  have fact4 := mul_nonneg hM hY
  simp only [ssPhi2, budget, Finset.sum_add_distrib]
  rw [pow_add]
  linarith [hA1, hA2, hE, hD', hB', F1, F2, F3, F4, fact1, fact2, fact3, fact4]

end ChaosF.Proofs
