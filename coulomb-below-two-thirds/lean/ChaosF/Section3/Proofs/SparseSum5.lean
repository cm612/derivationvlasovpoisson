module

public import ChaosF.Section3.Proofs.SparseSum4

/-! # Part F, Section 3: the global bounds of the first and second family (`ss_glob1`, `ss_glob2`)

Continues `SparseSum4`: the budgets `Φ` of the first-family cells of size `V ≥ R_flat` (`ss_glob1`) are bounded
by the flat scale `k² W s/V²`; the second-family cells are summed over the slabs (`ss_glob2`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- **Item 9, `ss_glob1`**: the budgets of the first-family cells of one size `V ≥ R_flat`, summed over the centres. -/
lemma ss_glob1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (C₀ C₁ c c₀ : ℝ) (m M₀ : ℕ) (hc : 0 < c) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hC₁ : 1 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, 0 ≤ P.ν → P.Admissible N c C₁ m →
      ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
        (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m → ∀ V : ℝ, P.IsSize N V → P.Rflat N ≤ V →
        logScale N ^ 5 * V ≤ P.R1 N →
        ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q ≤
          C * logScale N ^ (m + 16) * (P.k + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) := by
  obtain ⟨Cc, hCc, hcard⟩ := ss_card0 ζ C₀ C₁ c m hc
  obtain ⟨CE, hCE, hE⟩ := ss_E ζ C₀ C₁ c m hc hC₀
  obtain ⟨CD, hCD, hD⟩ := ss_Dglob ζ hζ M₀
  obtain ⟨Cs, hCs, hcnt⟩ := ss_cnt
  obtain ⟨N₁, hX⟩ := ss_exp c₀ hc₀ M₀ m
  have hC0' : 0 ≤ C₀ := hC₀
  have hC1' : 0 ≤ C₁ := by linarith
  have hK0 : 0 ≤ Cs * 100 ^ 6 := mul_nonneg hCs.le (by norm_num)
  have hCsum : 0 ≤ Cc + CE + 1 + CD * (C₀ + 4 * C₁) + 2 * (Cs * 100 ^ 6) * C₀ * C₁ := by
    have h1 : 0 ≤ CD * (C₀ + 4 * C₁) := mul_nonneg hCD.le (by linarith)
    have h2 : 0 ≤ 2 * (Cs * 100 ^ 6) * C₀ * C₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hC0') hC1'
    linarith
  refine ⟨Cc + CE + 1 + CD * (C₀ + 4 * C₁) + 2 * (Cs * 100 ^ 6) * C₀ * C₁ + 1, by linarith, N₁ + 4,
    fun N hN hN4 P hν hA tf htf A entry γ f G V hV hRf hR1 => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN' : N₁ ≤ N := by omega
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
  have hsW : s ≤ C₁ * P.W := sn_s_W P N hN2 hν hA
  have hsV : s ≤ C₁ * V := (sn_s_Rflat P N hN2 hν hA).trans
    (mul_le_mul_of_nonneg_left hRf hC1')
  have hs2W : s ^ 2 ≤ C₁ * P.W * s := by linarith [mul_le_mul_of_nonneg_left hsW hs0]
  have hs2V : s ^ 2 ≤ C₁ * V * s := by linarith [mul_le_mul_of_nonneg_left hsV hs0]
  have hQ0 : 0 ≤ P.k ^ 2 * P.W * s / V ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hW.le) hs0) (sq_nonneg V)
  have hL12 : (0 : ℝ) ≤ logScale N ^ 12 := pow_nonneg hL0 _
  -- the four families of budgets and the constant terms
  have hT : ∀ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      (0 : ℝ) ≤ st_T1 P A entry γ tf V q ∧ st_T1 P A entry γ tf V q ≤ tf :=
    fun q _ => ⟨st_T1_nonneg P A entry γ tf V q h0, st_T1_le P A entry γ tf V q h0⟩
  have hsplit : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q =
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ((near A P.H 0 0 (bigRadius N V) q (γ 0)).card : ℝ) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), Real.exp (-c₀ * logScale N ^ 2) := by
    simp only [ssPhi1, budget, Finset.sum_add_distrib]
  have hcardB := hcard N hN2 P M₀ tf A entry γ f V hA htf G hV
  have hEB := hE N hN2 P M₀ tf A entry γ f V hA htf G hV
  have hexpB := hX N hN' hN2 P.Wr V hWr hWrN hVWr
  -- the D-part
  have hDB0 := hD N hN2 P A γ f 0 tf P.H 0 V (fun q => st_T1 P A entry γ tf V q) hε hH hV0 G.system h0 hT
  have hFr : ∀ t ∈ Icc (0 : ℝ) tf, ∀ i ∈ A, ∀ j ∈ A,
      pairF ζ P.ε (γ t) i j * ‖(γ t i).1 - (γ t j).1‖ ≤ 2 * (charge N / P.ε) := fun t _ i _ j _ => by
    unfold pairF
    exact sg_Fr ζ hζ N hε _
  have hHint0 := sg_Hint ζ hζ hε A γ f h0 G.system P.H hH (2 * P.H) htf2 P.k G.card hk0 (2 * (charge N / P.ε))
    (C₀ * logScale N ^ m * P.k ^ 2 * P.W * s) (mul_nonneg two_pos.le (div_nonneg (st_charge_nonneg N) hε.le))
    hFr G.work
  have hHe : 2 * P.H * (P.k ^ 2 * (2 * (charge N / P.ε)) / P.H) = 2 * P.k ^ 2 * (2 * (charge N / P.ε)) := by
    field_simp
  have hHint : ∫ t in (0 : ℝ)..tf, sgH ζ P.ε A P.H γ t ≤
      C₀ * logScale N ^ m * P.k ^ 2 * P.W * s + 2 * P.k ^ 2 * (2 * (charge N / P.ε)) := by
    linarith only [hHint0, hHe]
  have hDB : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q) ≤
      CD * logScale N ^ 12 / V ^ 2 * (C₀ * logScale N ^ m * P.k ^ 2 * P.W * s +
        2 * P.k ^ 2 * (2 * (charge N / P.ε))) :=
    hDB0.trans (mul_le_mul_of_nonneg_left hHint (div_nonneg (mul_nonneg hCD.le hL12) (sq_nonneg V)))
  rw [← hs2] at hDB
  -- the B-part
  have hK : ∀ t ∈ Icc (0 : ℝ) tf, ∀ i, ((st_ctr V ((N : ℝ) ^ M₀)).filter
      (fun q => ‖mark P.H 0 t (γ t i) - q‖ ≤ bigRadius N V)).card ≤ Cs * (100 * logScale N ^ 2) ^ 6 :=
    fun t _ i => hcnt N hN2 M₀ V _ hV0
  have hBB := sg_Bint ζ hζ hε A (st_ctr V ((N : ℝ) ^ M₀)) γ f G.system P.H 0 V hV0
    (Cs * (100 * logScale N ^ 2) ^ 6) hK (fun q => st_T1 P A entry γ tf V q) hT h0
  rw [← hs2] at hBB
  have hBI := sg_beta_total ζ hζ hε A γ f h0 G.system P.k G.card
  have hIb : ∫ t in (0 : ℝ)..tf, sgBeta ζ P.ε A γ f t ≤
      C₀ * P.k ^ 2 * P.H + C₀ * logScale N ^ m * P.k ^ 2 * P.W := by
    have hex := mul_le_mul_of_nonneg_left G.exterior hk0
    have htri : ∫ t in (0 : ℝ)..tf, sgTri ζ P.ε A γ t ≤ C₀ * logScale N ^ m * P.k ^ 2 * P.W := G.triple
    have e : P.k * (C₀ * P.k * P.H) = C₀ * P.k ^ 2 * P.H := by ring
    linarith only [hBI, hex, htri, e]
  -- the powers of the size
  have hXH : s ^ 2 / V ^ 3 * (P.k ^ 2 * P.H) ≤ C₁ * (P.k ^ 2 * P.W * s / V ^ 2) := by
    have e1 : s ^ 2 / V ^ 3 * (P.k ^ 2 * P.H) = s ^ 2 * (P.k ^ 2 * P.H) / V ^ 3 := by ring
    have e2 : C₁ * (P.k ^ 2 * P.W * s / V ^ 2) = C₁ * (P.k ^ 2 * P.W * s) * V / V ^ 3 := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc s ^ 2 * (P.k ^ 2 * P.H) ≤ (C₁ * P.W * s) * (P.k ^ 2 * P.H) :=
          mul_le_mul_of_nonneg_right hs2W (by positivity)
      _ ≤ (C₁ * P.W * s) * (P.k ^ 2 * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHV (sq_nonneg _)) (by positivity)
      _ = C₁ * (P.k ^ 2 * P.W * s) * V := by ring
  have hXW : s ^ 2 / V ^ 3 * (P.k ^ 2 * P.W) ≤ C₁ * (P.k ^ 2 * P.W * s / V ^ 2) := by
    have e1 : s ^ 2 / V ^ 3 * (P.k ^ 2 * P.W) = s ^ 2 * (P.k ^ 2 * P.W) / V ^ 3 := by ring
    have e2 : C₁ * (P.k ^ 2 * P.W * s / V ^ 2) = C₁ * (P.k ^ 2 * P.W * s) * V / V ^ 3 := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc s ^ 2 * (P.k ^ 2 * P.W) ≤ (C₁ * V * s) * (P.k ^ 2 * P.W) :=
          mul_le_mul_of_nonneg_right hs2V (by positivity)
      _ = C₁ * (P.k ^ 2 * P.W * s) * V := by ring
  have hBtot : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) ≤
      Cs * (100 * logScale N ^ 2) ^ 6 * C₀ * (C₁ * (P.k ^ 2 * P.W * s / V ^ 2)) +
      Cs * (100 * logScale N ^ 2) ^ 6 * C₀ * logScale N ^ m * (C₁ * (P.k ^ 2 * P.W * s / V ^ 2)) := by
    have hX0 : 0 ≤ s ^ 2 / V ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hV0.le 3)
    have hKC : 0 ≤ Cs * (100 * logScale N ^ 2) ^ 6 := mul_nonneg hCs.le (by positivity)
    have hstep := hBB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIb hKC) hX0)
    have e : s ^ 2 / V ^ 3 * (Cs * (100 * logScale N ^ 2) ^ 6 *
        (C₀ * P.k ^ 2 * P.H + C₀ * logScale N ^ m * P.k ^ 2 * P.W)) =
        Cs * (100 * logScale N ^ 2) ^ 6 * C₀ * (s ^ 2 / V ^ 3 * (P.k ^ 2 * P.H)) +
        Cs * (100 * logScale N ^ 2) ^ 6 * C₀ * logScale N ^ m * (s ^ 2 / V ^ 3 * (P.k ^ 2 * P.W)) := by
      ring
    have hKC0 : 0 ≤ Cs * (100 * logScale N ^ 2) ^ 6 * C₀ := mul_nonneg hKC hC0'
    have hKm : 0 ≤ Cs * (100 * logScale N ^ 2) ^ 6 * C₀ * logScale N ^ m :=
      mul_nonneg hKC0 (pow_nonneg hL0 _)
    have f1 := mul_le_mul_of_nonneg_left hXH hKC0
    have f2 := mul_le_mul_of_nonneg_left hXW hKm
    exact hstep.trans (e.le.trans (add_le_add f1 f2))
  -- the final assembly
  have hDterm : CD * logScale N ^ 12 / V ^ 2 * (C₀ * logScale N ^ m * P.k ^ 2 * P.W * s +
      2 * P.k ^ 2 * (2 * s ^ 2)) ≤
      CD * logScale N ^ 12 * (C₀ * logScale N ^ m + 4 * C₁) * (P.k ^ 2 * P.W * s / V ^ 2) := by
    have h1 : C₀ * logScale N ^ m * P.k ^ 2 * P.W * s + 2 * P.k ^ 2 * (2 * s ^ 2) ≤
        (C₀ * logScale N ^ m + 4 * C₁) * (P.k ^ 2 * P.W * s) := by
      linarith only [mul_nonneg (sq_nonneg P.k) (sub_nonneg.2 hs2W)]
    have hpos : 0 ≤ CD * logScale N ^ 12 / V ^ 2 := div_nonneg (mul_nonneg hCD.le hL12) (sq_nonneg V)
    calc _ ≤ CD * logScale N ^ 12 / V ^ 2 * ((C₀ * logScale N ^ m + 4 * C₁) * (P.k ^ 2 * P.W * s)) :=
          mul_le_mul_of_nonneg_left h1 hpos
      _ = _ := by ring
  have hLm12 : logScale N ^ 12 ≤ logScale N ^ (m + 16) := pow_le_pow_right₀ hL1 (by omega)
  have hLmm : logScale N ^ m ≤ logScale N ^ (m + 16) := pow_le_pow_right₀ hL1 (by omega)
  have hLm12m : logScale N ^ 12 * logScale N ^ m ≤ logScale N ^ (m + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hLm1 : 1 ≤ logScale N ^ (m + 16) := one_le_pow₀ hL1
  have hLm0 : 0 ≤ logScale N ^ (m + 16) := by linarith
  have hLmk : 1 ≤ logScale N ^ (m + 16) * P.k := one_le_mul_of_one_le_of_one_le hLm1 hk1
  have hK12 : (100 * logScale N ^ 2) ^ 6 = 100 ^ 6 * logScale N ^ 12 := by ring
  rw [hK12] at hBtot
  have hA1 : Cc * logScale N ^ 12 * P.k ≤ Cc * logScale N ^ (m + 16) * P.k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLm12 hCc.le) hk0
  have hA2 : CE * logScale N ^ 12 * P.k ≤ CE * logScale N ^ (m + 16) * P.k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLm12 hCE.le) hk0
  have hA3 : logScale N ^ 12 * (C₀ * logScale N ^ m + 4 * C₁) ≤
      logScale N ^ (m + 16) * (C₀ + 4 * C₁) := by
    have b1 : C₀ * (logScale N ^ 12 * logScale N ^ m) ≤ C₀ * logScale N ^ (m + 16) :=
      mul_le_mul_of_nonneg_left hLm12m hC0'
    have b2 : C₁ * logScale N ^ 12 ≤ C₁ * logScale N ^ (m + 16) := mul_le_mul_of_nonneg_left hLm12 hC1'
    linarith only [b1, b2]
  have hA4 : CD * logScale N ^ 12 * (C₀ * logScale N ^ m + 4 * C₁) * (P.k ^ 2 * P.W * s / V ^ 2) ≤
      CD * logScale N ^ (m + 16) * (C₀ + 4 * C₁) * (P.k ^ 2 * P.W * s / V ^ 2) := by
    have := mul_le_mul_of_nonneg_left hA3 hCD.le
    have h2 := mul_le_mul_of_nonneg_right this hQ0
    linarith only [h2]
  have hKs : 0 ≤ Cs * 100 ^ 6 * C₀ * C₁ := mul_nonneg (mul_nonneg hK0 hC0') hC1'
  have hB1 : Cs * 100 ^ 6 * C₀ * C₁ * (logScale N ^ 12 * (P.k ^ 2 * P.W * s / V ^ 2)) ≤
      Cs * 100 ^ 6 * C₀ * C₁ * (logScale N ^ (m + 16) * (P.k ^ 2 * P.W * s / V ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLm12 hQ0) hKs
  have hB2 : Cs * 100 ^ 6 * C₀ * C₁ * (logScale N ^ 12 * logScale N ^ m * (P.k ^ 2 * P.W * s / V ^ 2)) ≤
      Cs * 100 ^ 6 * C₀ * C₁ * (logScale N ^ (m + 16) * (P.k ^ 2 * P.W * s / V ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLm12m hQ0) hKs
  have hLmQ : 0 ≤ logScale N ^ (m + 16) * (P.k ^ 2 * P.W * s / V ^ 2) := mul_nonneg hLm0 hQ0
  have hLmk0 : 0 ≤ logScale N ^ (m + 16) * P.k := mul_nonneg hLm0 hk0
  have hfY1 : 0 ≤ (CD * (C₀ + 4 * C₁) + 2 * (Cs * 100 ^ 6) * C₀ * C₁) * (logScale N ^ (m + 16) * P.k) :=
    mul_nonneg (add_nonneg (mul_nonneg hCD.le (by linarith only [hC0', hC1'])) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hC0') hC1')) hLmk0
  have hfY2 : 0 ≤ (Cc + CE + 2) * (logScale N ^ (m + 16) * (P.k ^ 2 * P.W * s / V ^ 2)) :=
    mul_nonneg (by linarith only [hCc, hCE]) hLmQ
  have hfin : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q ≤
      (Cc + CE + 1 + CD * (C₀ + 4 * C₁) + 2 * (Cs * 100 ^ 6) * C₀ * C₁ + 1) *
        logScale N ^ (m + 16) * (P.k + P.k ^ 2 * P.W * s / V ^ 2) := by
    rw [hsplit]
    linarith only [hcardB, hEB, hDB, hDterm, hA1, hA2, hA4, hBtot, hB1, hB2, hexpB, hLmk, hfY1, hfY2]
  exact hfin

/-- The labels of a cell are controlled by the count of cells of one size (`near` form). -/
lemma sg_hK {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} (S : Finset Phase) {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} {lo hi : ℝ} (H a V K : ℝ)
    (hK : ∀ t ∈ Icc lo hi, ∀ i, ((S.filter (fun q => ‖mark H a t (γ t i) - q‖ ≤ bigRadius N V)).card : ℝ) ≤ K) :
    ∀ t ∈ Icc lo hi, ∀ i ∈ A,
      ((S.filter (fun q => i ∈ near A H a t (bigRadius N V) q (γ t))).card : ℝ) ≤ K := by
  intro t ht i hi
  have e : S.filter (fun q => i ∈ near A H a t (bigRadius N V) q (γ t)) =
      S.filter (fun q => ‖mark H a t (γ t i) - q‖ ≤ bigRadius N V) :=
    Finset.filter_congr fun q _ => by
      simp only [near, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  rw [e]
  exact hK t ht i

/-- The E-part of the cells over a common interval: at most `K` times the integral of `∑|f|/V`. -/
lemma sg_Eint {ζ : ℝ → ℝ} {ε : ℝ} (A : Finset (Fin N)) (S : Finset Phase) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) {lo hi : ℝ} (hsys : IsSystem ζ ε A lo hi γ f) (H a V : ℝ) (hV : 0 < V) (K : ℝ)
    (hK : ∀ t ∈ Icc lo hi, ∀ i, ((S.filter (fun q => ‖mark H a t (γ t i) - q‖ ≤ bigRadius N V)).card : ℝ) ≤ K)
    (T : Phase → ℝ) (hT : ∀ q ∈ S, lo ≤ T q ∧ T q ≤ hi) (hlh : lo ≤ hi) :
    ∑ q ∈ S, budgetE A H a V q γ f lo (T q) ≤ K * ∫ t in lo..hi, ∑ i ∈ A, ‖f t i‖ / V := by
  have hint : ∀ q, IntervalIntegrable (fun t => ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V)
      volume lo hi := fun q =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr (sci_E_int hsys H a V (bigRadius N V) q)
  have hnn : ∀ q t, 0 ≤ ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V := fun q t =>
    sci_gE_nn (ζ := ζ) (ε := ε) (A := A) (γ := γ) (f := f) H a V (bigRadius N V) q hV.le t
  have hbud : ∀ q ∈ S, budgetE A H a V q γ f lo (T q) ≤
      ∫ t in lo..hi, ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V := by
    intro q hq
    unfold budgetE
    exact intervalIntegral.integral_mono_interval (le_refl lo) (hT q hq).1 (hT q hq).2
      (ae_of_all _ fun t => hnn q t) (hint q)
  have hsum_eq : ∑ q ∈ S, ∫ t in lo..hi, ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V =
      ∫ t in lo..hi, ∑ q ∈ S, ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V :=
    (intervalIntegral.integral_finsetSum fun q _ => hint q).symm
  have hIntL : IntervalIntegrable (fun t => ∑ q ∈ S, ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V)
      volume lo hi := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr ?_
    exact integrable_finsetSum (μ := volume.restrict (Icc lo hi)) S
      (f := fun q t => ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V)
      (fun q _ => (intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mp (hint q))
  have hcont : ContinuousOn (fun t => ∑ i ∈ A, ‖f t i‖ / V) (Icc lo hi) :=
    continuousOn_finsetSum _ fun i hi' => ((hsys.exterior i hi').norm).div_const V
  have hIntR : IntervalIntegrable (fun t => K * ∑ i ∈ A, ‖f t i‖ / V) volume lo hi :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hlh).mpr hcont.integrableOn_Icc).const_mul K
  calc ∑ q ∈ S, budgetE A H a V q γ f lo (T q)
      ≤ ∑ q ∈ S, ∫ t in lo..hi, ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V :=
        Finset.sum_le_sum hbud
    _ = ∫ t in lo..hi, ∑ q ∈ S, ∑ i ∈ near A H a t (bigRadius N V) q (γ t), ‖f t i‖ / V := hsum_eq
    _ ≤ ∫ t in lo..hi, K * ∑ i ∈ A, ‖f t i‖ / V :=
        intervalIntegral.integral_mono_on hlh hIntL hIntR fun t ht =>
          sb_wsum S A (fun i => mark H a t (γ t i)) (bigRadius N V) (hK t ht)
            (fun i => ‖f t i‖ / V) (fun i => div_nonneg (norm_nonneg _) hV.le)
    _ = K * ∫ t in lo..hi, ∑ i ∈ A, ‖f t i‖ / V := intervalIntegral.integral_const_mul _ _

/-- The sum over the slabs `[nH, min((n+1)H, tf)]`, `n ≤ ⌊tf/H⌋`, of the integrals of `g` is the integral over `[0, tf]`. -/
lemma sg_tile {g : ℝ → ℝ} {tf H : ℝ} (h0 : 0 ≤ tf) (hH : 0 < H) (hg : IntervalIntegrable g volume 0 tf) :
    ∑ n ∈ Finset.range (⌊tf / H⌋₊ + 1), ∫ t in ((n : ℝ) * H)..(min ((n : ℝ) * H + H) tf), g t =
      ∫ t in (0 : ℝ)..tf, g t := by
  set M := ⌊tf / H⌋₊ + 1 with hM
  set a : ℕ → ℝ := fun n => min ((n : ℝ) * H) tf with ha
  have hnH : ∀ n < M, (n : ℝ) * H ≤ tf := by
    intro n hn
    have h1 : n ≤ ⌊tf / H⌋₊ := Nat.lt_succ_iff.1 hn
    have h2 : (n : ℝ) ≤ tf / H := (Nat.cast_le.2 h1).trans (Nat.floor_le (div_nonneg h0 hH.le))
    rwa [le_div_iff₀ hH] at h2
  have hmem : ∀ n, 0 ≤ a n ∧ a n ≤ tf := fun n =>
    ⟨le_min (mul_nonneg (Nat.cast_nonneg n) hH.le) h0, min_le_right _ _⟩
  have ha0 : a 0 = 0 := by
    show min (((0 : ℕ) : ℝ) * H) tf = 0
    simp [h0]
  have haM : a M = tf := by
    show min ((M : ℝ) * H) tf = tf
    apply min_eq_right
    have h1 : tf / H < (M : ℝ) := by
      rw [hM]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hH] at h1
    linarith
  have hsum : ∑ n ∈ Finset.range M, ∫ t in ((n : ℝ) * H)..(min ((n : ℝ) * H + H) tf), g t =
      ∑ n ∈ Finset.range M, ∫ t in a n..a (n + 1), g t := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    have e1 : a n = (n : ℝ) * H := min_eq_left (hnH n hn')
    have e2 : a (n + 1) = min ((n : ℝ) * H + H) tf := by
      show min (((n + 1 : ℕ) : ℝ) * H) tf = min ((n : ℝ) * H + H) tf
      congr 1
      push_cast
      ring
    rw [e1, e2]
  have hint : ∀ n < M, IntervalIntegrable g volume (a n) (a (n + 1)) := by
    intro n _
    exact hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨(hmem n).1, (hmem n).2⟩))
      (Set.mem_uIcc.2 (Or.inl ⟨(hmem (n + 1)).1, (hmem (n + 1)).2⟩)))
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals hint, ha0, haM]

end ChaosF.Proofs
