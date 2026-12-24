module

public import ChaosF.Section3.Proofs.SparseL5
public import ChaosF.Section3.Proofs.ForestTwo

/-! # Part F, Section 3: the chain for `sk_L`, one size `V` -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The `D`-budget is nonnegative. -/
lemma sk_budgetD_nonneg (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H a V : ℝ) (c : Phase)
    (γ : ℝ → Config N) {t₂ : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V) (ht : 0 ≤ t₂) :
    0 ≤ budgetD ζ ε A H a V c γ 0 t₂ := by
  unfold budgetD
  refine intervalIntegral.integral_nonneg ht fun u _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_
  refine div_nonneg (mul_nonneg (sci_pair_nn (ζ := ζ) (ε := ε) (γ := γ) i j u) (le_min ?_ hV.le))
    (sq_nonneg V)
  unfold relSize
  exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hH.le)

/-- The `E`-budget of a cell is at most its total budget. -/
lemma sk_E_le_budget (ζ : ℝ → ℝ) (c₀ ε : ℝ) (A : Finset (Fin N)) (H V : ℝ) (c : Phase)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) {t₂ : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (ht : 0 ≤ t₂) :
    budgetE A H 0 V c γ f 0 t₂ ≤ budget c₀ ζ ε A H 0 V c γ f 0 t₂ := by
  have hB := budgetB_nonneg (ζ := ζ) (ε := ε) (A := A) (H := H) (V := V) (c := c) (γ := γ)
    (f := f) (t₂ := t₂) hε hV ht
  have hD := sk_budgetD_nonneg ζ ε A H 0 V c γ hε hH hV ht
  have hE : 0 ≤ budgetE A H 0 V c γ f 0 t₂ :=
    intervalIntegral.integral_nonneg ht fun u _ => Finset.sum_nonneg fun i _ =>
      div_nonneg (norm_nonneg _) hV.le
  have hcard : (0 : ℝ) ≤ ((near A H 0 0 (bigRadius N V) c (γ 0)).card : ℝ) := Nat.cast_nonneg _
  have hexp : 0 < Real.exp (-c₀ * logScale N ^ 2) := Real.exp_pos _
  unfold budget
  linarith

/-- The `D`-budget of a cell is at most its total budget. -/
lemma sk_D_le_budget (ζ : ℝ → ℝ) (c₀ ε : ℝ) (A : Finset (Fin N)) (H V : ℝ) (c : Phase)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) {t₂ : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (ht : 0 ≤ t₂) :
    budgetD ζ ε A H 0 V c γ 0 t₂ ≤ budget c₀ ζ ε A H 0 V c γ f 0 t₂ := by
  have hB := budgetB_nonneg (ζ := ζ) (ε := ε) (A := A) (H := H) (V := V) (c := c) (γ := γ)
    (f := f) (t₂ := t₂) hε hV ht
  have hD := sk_budgetD_nonneg ζ ε A H 0 V c γ hε hH hV ht
  have hE : 0 ≤ budgetE A H 0 V c γ f 0 t₂ :=
    intervalIntegral.integral_nonneg ht fun u _ => Finset.sum_nonneg fun i _ =>
      div_nonneg (norm_nonneg _) hV.le
  have hcard : (0 : ℝ) ≤ ((near A H 0 0 (bigRadius N V) c (γ 0)).card : ℝ) := Nat.cast_nonneg _
  have hexp : 0 < Real.exp (-c₀ * logScale N ^ 2) := Real.exp_pos _
  unfold budget
  linarith

/-- Overlap of the centres of size `V` near a centre of size `V'`: the sum over the cells `c` of size `V`
of the sums over the cells `c'` of size `V'` with `‖c - c'‖ ≤ V'` is at most `C ρ⁶` times the total. -/
lemma sk_cross_sum {Csb : ℝ} (hCsb : 0 ≤ Csb)
    (hsb : ∀ (V ρ : ℝ) (S : Finset Phase), 0 < V → 1 ≤ ρ → (∀ c ∈ S, IsLattice V c) → ∀ z : Phase,
      ((S.filter (fun c => ‖z - c‖ ≤ ρ * V)).card : ℝ) ≤ Csb * ρ ^ 6)
    (S S' : Finset Phase) (V V' ρm : ℝ) (hV : 0 < V) (hV1 : V ≤ V') (hVρ : V' ≤ ρm * V)
    (hlat : ∀ c ∈ S, IsLattice V c) (g : Phase → ℝ) (hg : ∀ c, 0 ≤ g c) :
    ∑ c ∈ S, ∑ c' ∈ S'.filter (fun c' => ‖c - c'‖ ≤ V'), g c' ≤ Csb * ρm ^ 6 * ∑ c' ∈ S', g c' := by
  have hρ1 : 1 ≤ V' / V := (one_le_div hV).2 hV1
  have hρle : V' / V ≤ ρm := (div_le_iff₀ hV).2 (by linarith [hVρ])
  have hconst : ∀ c' ∈ S', ((S.filter (fun c => ‖c - c'‖ ≤ V')).card : ℝ) ≤ Csb * ρm ^ 6 := by
    intro c' _
    have hf : S.filter (fun c => ‖c - c'‖ ≤ V') = S.filter (fun c => ‖c' - c‖ ≤ V') :=
      Finset.filter_congr fun c _ => by rw [norm_sub_rev]
    have h := hsb V (V' / V) S hV hρ1 hlat c'
    rw [div_mul_cancel₀ V' hV.ne'] at h
    rw [hf]
    refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one hρ1) hρle 6) hCsb)
  have hswap : ∑ c ∈ S, ∑ c' ∈ S'.filter (fun c' => ‖c - c'‖ ≤ V'), g c' =
      ∑ c' ∈ S', ((S.filter (fun c => ‖c - c'‖ ≤ V')).card : ℝ) * g c' := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_le_sum fun c' hc' => mul_le_mul_of_nonneg_right (hconst c' hc') (hg c')

set_option maxHeartbeats 790000 in
/-- **One size.** For a size `V` and a larger size `V'` (with `L³V ≤ V' < 2L³V`), the sum of the `B`-budgets
of the cells of size `V` is bounded by `K L^e N^{-ν}` times `k + calZ(L^12 R)`. -/
lemma sk_size (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') (M₀ : ℕ)
    (hM₀ : 2 * m + ⌈ν⌉₊ + 3 ≤ M₀) :
    ∃ K : ℝ, 0 < K ∧ ∃ e N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
      ∀ V : ℝ, P.IsSize N V → V ≤ R → ∀ V' : ℝ, P.IsSize N V' →
      logScale N ^ 3 * V ≤ V' → V' < 2 * (logScale N ^ 3 * V) →
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) ≤
        K * logScale N ^ e * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  obtain ⟨c₀, Cst, hc₀, hCst, mst, Nst, hst⟩ := st_line1 ζ hζ ν c C₀ C₁ m hν hc hC₀ hLA
  obtain ⟨Cl, hCl, Nl, hl⟩ := ss_loc ζ hζ C₀ C₁ c c₀ m M₀ hc hc₀ hC₀
  obtain ⟨Csb, hCsb, hsb⟩ := sb_count
  obtain ⟨m1, N1, hcnt⟩ := sl_count1 ζ ν c C₁ C₀ m hν.le hc hC₀
  obtain ⟨N₂, hN₂⟩ := fo2_logScale_ge 12
  have hCs : 0 < C₁ ^ 4 + 2 * C₁ ^ 3 := by
    have : (0 : ℝ) < C₁ := by linarith
    positivity
  have hK1 : 0 < 3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hCl) hCs
  have hK2 : 0 < 512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hCsb) hCst) hCl) hCs
  refine ⟨3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3) + 512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3),
    add_pos hK1 hK2, m1 + mst + 43, N1 + Nst + Nl + N₂ + 5, ?_⟩
  intro N hN hN4 P hP hA tf htf A entry γ f hG R hR hL V hV hVR0 V' hV' hV'1 hV'2
  have hN5 : 5 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNN1 : N1 ≤ N := by omega
  have hNNst : Nst ≤ N := by omega
  have hNNl : Nl ≤ N := by omega
  have hNN2 : N₂ ≤ N := by omega
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hk : 0 < P.k := by linarith
  have hH1 := hA.H_one
  have hPν : 0 ≤ P.ν := by rw [hP]; exact hν.le
  have hν' : ⌈P.ν⌉₊ = ⌈ν⌉₊ := by rw [hP]
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL12 : 12 ≤ logScale N := hN₂ N hNN2
  have hL3 : 3 ≤ logScale N ^ 2 := ss_L2 hN4
  have hLpos : 0 < logScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h0 : 0 ≤ tf := htf.1
  have hR0 : 0 ≤ R := le_trans hWr.le hR
  have hRR1 : R ≤ P.R1 N := by
    have : R ≤ logScale N ^ 15 * R := le_mul_of_one_le_left hR0 (one_le_pow₀ hL1)
    linarith
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hR1R0 : P.R1 N ≤ P.R0 N := sk_R1_le_R0 P hN2 hc.le hPν hA
  have hR0pos : 0 < P.R0 N := lt_of_lt_of_le hR1pos hR1R0
  have hsup : 0 < P.sup N := sn_sup_pos P N hN2 hp hW
  have hVpos : 0 < V := by
    obtain ⟨l, hlV, -⟩ := hV
    rw [hlV]; exact mul_pos (pow_pos two_pos l) hWr
  have hV'pos : 0 < V' := by
    obtain ⟨l, hlV, -⟩ := hV'
    rw [hlV]; exact mul_pos (pow_pos two_pos l) hWr
  have hWV : P.Wr ≤ V := by
    obtain ⟨l, hlV, -⟩ := hV
    rw [hlV]; exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hVL3 : V ≤ logScale N ^ 3 * V := le_mul_of_one_le_left hVpos.le (one_le_pow₀ hL1)
  have hWV' : P.Wr ≤ V' := le_trans hWV (le_trans hVL3 hV'1)
  have hL12' : 102 ≤ logScale N ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) hL12 12
    norm_num at this ⊢
    linarith
  have hL3R : 0 ≤ logScale N ^ 3 * R := mul_nonneg (pow_nonneg hLpos.le 3) hR0
  have hkey : 102 * (logScale N ^ 3 * V) ≤ P.R1 N := by
    have k1 : 102 * (logScale N ^ 3 * V) ≤ 102 * (logScale N ^ 3 * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVR0 (pow_nonneg hLpos.le 3)) (by norm_num)
    have k2 : 102 * (logScale N ^ 3 * R) ≤ logScale N ^ 12 * (logScale N ^ 3 * R) :=
      mul_le_mul_of_nonneg_right hL12' hL3R
    have k3 : logScale N ^ 12 * (logScale N ^ 3 * R) = logScale N ^ 15 * R := by ring
    linarith
  have hL2V : logScale N ^ 2 * V ≤ logScale N ^ 3 * V :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hVpos.le
  have hL2Vnn : 0 ≤ logScale N ^ 2 * V := mul_nonneg (pow_nonneg hLpos.le 2) hVpos.le
  have hVR' : V' + 100 * logScale N ^ 2 * V ≤ 2 * P.R1 N := by
    have e1 : 100 * logScale N ^ 2 * V = 100 * (logScale N ^ 2 * V) := by ring
    linarith
  have hVV' : 102 * logScale N ^ 2 * V ≤ 9 * V' := by
    have e1 : logScale N ^ 3 * V = logScale N * (logScale N ^ 2 * V) := by ring
    have e2 : 12 * (logScale N ^ 2 * V) ≤ logScale N * (logScale N ^ 2 * V) :=
      mul_le_mul_of_nonneg_right hL12 hL2Vnn
    have e3 : 102 * logScale N ^ 2 * V = 102 * (logScale N ^ 2 * V) := by ring
    rw [e3]
    linarith
  have hL5 : logScale N ^ 5 * V ≤ P.R1 N := by
    have a1 : logScale N ^ 5 * V ≤ logScale N ^ 15 * R :=
      mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num)) hVR0 hVpos.le (pow_nonneg hLpos.le 15)
    linarith
  have hL5' : logScale N ^ 5 * V' ≤ P.R1 N := by
    have b1 : logScale N ^ 3 * V ≤ logScale N ^ 3 * R :=
      mul_le_mul_of_nonneg_left hVR0 (pow_nonneg hLpos.le 3)
    have b2 : logScale N ^ 5 * V' ≤ logScale N ^ 5 * (2 * (logScale N ^ 3 * R)) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hLpos.le 5)
    have h7 : logScale N ^ 1 ≤ logScale N ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [pow_one] at h7
    have b3 : logScale N ^ 5 * (2 * (logScale N ^ 3 * R)) ≤ logScale N ^ 15 * R := by
      have c1 : logScale N ^ 5 * (2 * (logScale N ^ 3 * R)) =
          logScale N ^ 8 * (2 * R) := by ring
      have c2 : logScale N ^ 8 * (2 * R) ≤ logScale N ^ 8 * (logScale N ^ 7 * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hR0)
          (pow_nonneg hLpos.le 8)
      have c3 : logScale N ^ 8 * (logScale N ^ 7 * R) = logScale N ^ 15 * R := by ring
      linarith
    linarith
  have hM : ∀ t ∈ Icc (0 : ℝ) tf, ∀ x ∈ A, ‖mark P.H 0 t (γ t x)‖ + 2 * P.R1 N ≤ (N : ℝ) ^ M₀ := by
    intro t ht x hx
    exact sd_mass P hA hN5 (γ t x) ht.1 (by linarith [ht.2, htf.2, hH1]) (hG.poly x hx t ht) M₀
      (by rw [hν']; exact hM₀)
  have hcrowdV : 0 ≤ P.crowd N V := crowd_nonneg P hN0 hsup hR0pos hW hVpos.le
  have hK0 : 0 ≤ (C₀ + 1) * logScale N ^ m1 * P.crowd N V :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hLpos.le _)) hcrowdV
  have hcount : ∀ t ∈ Icc (0 : ℝ) tf, ∀ c0 : Phase, level P A entry γ t c0 ≤ logScale N ^ 2 * V →
      ((near A P.H 0 t (bigRadius N V) c0 (γ t)).card : ℝ) ≤
        (C₀ + 1) * logScale N ^ m1 * P.crowd N V :=
    fun t ht c0 hlev => hcnt N hNN1 hN2 P hP hA tf htf A entry γ f hG V c0 t hV hL5 ht hlev
  have hpre : 0 ≤ charge N / P.ε / V ^ 3 :=
    div_nonneg (div_nonneg (st_charge_nonneg N) hε.le) (pow_nonneg hVpos.le 3)
  -- the cell bound for each centre
  have hcell : ∀ x ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x) ≤
      charge N / P.ε / V ^ 3 * (((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V *
        budgetE A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x) +
        2 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V *
          budgetD ζ P.ε A P.H 0 V x γ 0 (st_T1 P A entry γ tf V x) +
        ∑ c' ∈ (st_ctr V' ((N : ℝ) ^ M₀)).filter (fun c' => ‖x - c'‖ ≤ V'),
          ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t) :=
    fun x _ => sk_cell_int ζ hζ.smooth.continuousOn P A entry γ f tf V V' ((N : ℝ) ^ M₀) _ c C₁ m hA
      hN2 hL3 h0 htf.2 hG.system hWr hH hR1pos hVpos hV'pos hK0 hVV' hVR' hM hcount x
  have hsumcell := Finset.sum_le_sum hcell
  -- sums of the budgets, using `ss_loc` at `V` and `V'`
  have hBt : ∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x) ≤
      Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)) :=
    hl N hNNl hN4 P hA tf htf A entry γ f hG V hV
  have hBt' : ∑ x ∈ st_ctr V' ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V' x γ f 0 (st_T1 P A entry γ tf V' x) ≤
      Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V')) :=
    hl N hNNl hN4 P hA tf htf A entry γ f hG V' hV'
  have hSE : ∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x) ≤
      ∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x) :=
    Finset.sum_le_sum fun x _ => sk_E_le_budget ζ c₀ P.ε A P.H V x γ f hε hH hVpos
      (st_T1_nonneg P A entry γ tf V x h0)
  have hSD : ∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A P.H 0 V x γ 0 (st_T1 P A entry γ tf V x) ≤
      ∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x) :=
    Finset.sum_le_sum fun x _ => sk_D_le_budget ζ c₀ P.ε A P.H V x γ f hε hH hVpos
      (st_T1_nonneg P A entry γ tf V x h0)
  -- the cross term
  have hI0 : ∀ c' : Phase, 0 ≤ ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t :=
    fun c' => intervalIntegral.integral_nonneg (st_T1_nonneg P A entry γ tf V' c' h0)
      fun t _ => sk_Wf_nonneg ζ P.ε (γ t) (near A P.H 0 t (10 * V') c' (γ t)) (fun _ => (0 : ℝ)) t hε.le
  have hSC : ∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), ∑ c' ∈ (st_ctr V' ((N : ℝ) ^ M₀)).filter
      (fun c' => ‖x - c'‖ ≤ V'), ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t ≤
      Csb * (2 * logScale N ^ 3) ^ 6 *
        ∑ c' ∈ st_ctr V' ((N : ℝ) ^ M₀), ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t :=
    sk_cross_sum hCsb.le hsb (st_ctr V ((N : ℝ) ^ M₀)) (st_ctr V' ((N : ℝ) ^ M₀)) V V' (2 * logScale N ^ 3)
      hVpos (le_trans hVL3 hV'1)
      (le_of_lt (by linarith [hV'2, show 2 * logScale N ^ 3 * V = 2 * (logScale N ^ 3 * V) by ring]))
      (fun c hc => ((st_mem hVpos c).1 hc).1) _ hI0
  -- the remaining estimates
  have hpre' : 0 ≤ charge N / P.ε / V ^ 3 := hpre
  have hD0 : 0 ≤ (N : ℝ) ^ (-ν) := Real.rpow_nonneg hN0.le _
  have hCs0 : 0 ≤ C₁ ^ 4 + 2 * C₁ ^ 3 := hCs.le
  have hClL : 0 ≤ Cl := hCl.le
  have hCsbL : 0 ≤ Csb := hCsb.le
  have hLm : 0 ≤ logScale N ^ m1 := pow_nonneg hLpos.le _
  have hL0m : 0 ≤ logScale N ^ mst := pow_nonneg hLpos.le _
  have hsqrt : Real.sqrt (charge N / P.ε) ^ 2 = charge N / P.ε :=
    Real.sq_sqrt (div_nonneg (st_charge_nonneg N) hε.le)
  have hV2 : V ≤ 2 * P.R0 N := by linarith [hVL3, hkey]
  have hV'2R0 : V' ≤ 2 * P.R0 N := by linarith [hVR', hL2Vnn, hR1R0]
  have hsn1 := sn_2 P N hN2 hc.le hPν hA hVpos hWV hV2
  have hsn2 := sn_2 P N hN2 hc.le hPν hA hV'pos hWV' hV'2R0
  rw [hP] at hsn1 hsn2
  have hcrowd' : 0 ≤ P.crowd N V' := crowd_nonneg P hN0 hsup hR0pos hW hV'pos.le
  have hKk : 0 ≤ ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) := mul_nonneg (mul_nonneg (by linarith) hLm) hcrowdV
  have hQ1 : (charge N / P.ε / V ^ 3) * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V ≤
      (C₀ + 1) * logScale N ^ m1 * ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν)) := by
    have eq : (charge N / P.ε / V ^ 3) * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V =
        (C₀ + 1) * logScale N ^ m1 * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ^ 2) := by
      rw [hsqrt]; field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_left hsn1 (mul_nonneg (by linarith) hLm)
  have hQ2 : (charge N / P.ε / V ^ 3) * V' * P.crowd N V' ≤ 8 * logScale N ^ 9 * ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν)) := by
    have eq : (charge N / P.ε / V ^ 3) * V' * P.crowd N V' =
        (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V' / V' ^ 2) * (V' ^ 3 / V ^ 3) := by
      rw [hsqrt]; field_simp
    have hr : V' ^ 3 / V ^ 3 ≤ 8 * logScale N ^ 9 := by
      rw [div_le_iff₀ (pow_pos hVpos 3)]
      have h3 := pow_le_pow_left₀ hV'pos.le (le_of_lt hV'2) 3
      have e : (2 * (logScale N ^ 3 * V)) ^ 3 = 8 * logScale N ^ 9 * V ^ 3 := by ring
      linarith
    rw [eq]
    calc _ ≤ ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν)) * (8 * logScale N ^ 9) :=
          mul_le_mul hsn2 hr (div_nonneg (pow_nonneg hV'pos.le 3) (pow_nonneg hVpos.le 3))
            (mul_nonneg hCs0 hD0)
      _ = 8 * logScale N ^ 9 * ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν)) := by ring
  have hY0 : 0 ≤ (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    add_nonneg hk.le (calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0)
  have hA1lt : logScale N ^ 4 * V ≤ logScale N ^ 12 * R := by
    have d1 : logScale N ^ 4 * V ≤ logScale N ^ 4 * R :=
      mul_le_mul_of_nonneg_left hVR0 (pow_nonneg hLpos.le 4)
    have d2 : logScale N ^ 4 * R ≤ logScale N ^ 12 * R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hR0
    linarith only [d1, d2]
  have hA2lt : logScale N ^ 4 * V' ≤ logScale N ^ 12 * R := by
    have d1 : logScale N ^ 3 * V ≤ logScale N ^ 3 * R :=
      mul_le_mul_of_nonneg_left hVR0 (pow_nonneg hLpos.le 3)
    have d2 : logScale N ^ 4 * V' ≤ logScale N ^ 4 * (2 * (logScale N ^ 3 * R)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hV'2, d1]) (pow_nonneg hLpos.le 4)
    have h5 : logScale N ^ 1 ≤ logScale N ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [pow_one] at h5
    have d3 : logScale N ^ 4 * (2 * (logScale N ^ 3 * R)) = 2 * (logScale N ^ 7 * R) := by ring
    have d4 : 2 * (logScale N ^ 7 * R) ≤ logScale N ^ 7 * (logScale N ^ 5 * R) := by
      have h' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ logScale N ^ 5 by linarith) hR0)
        (pow_nonneg hLpos.le 7)
      calc 2 * (logScale N ^ 7 * R) = logScale N ^ 7 * (2 * R) := by ring
        _ ≤ _ := h'
    have d5 : logScale N ^ 7 * (logScale N ^ 5 * R) = logScale N ^ 12 * R := by ring
    linarith only [d2, d3, d4, d5]
  have hA1nn : 0 ≤ (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)) :=
    add_nonneg hk.le (calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0)
  have hA2nn : 0 ≤ (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V')) :=
    add_nonneg hk.le (calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0)
  have hA1 : (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)) ≤ (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    add_le_add le_rfl (calZ_mono hζ P A entry γ f tf M₀ c C₁ m hA hN2 hL3 h0 htf.2 hG.system hA1lt)
  have hA2 : (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V')) ≤ (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    add_le_add le_rfl (calZ_mono hζ P A entry γ f tf M₀ c C₁ m hA hN2 hL3 h0 htf.2 hG.system hA2lt)
  have hK0V : 0 ≤ ((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) := mul_nonneg hKk hVpos.le
  have hb1nn : 0 ≤ 2 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V := mul_nonneg (mul_nonneg (by norm_num) hKk) hVpos.le
  have h3a1 : 0 ≤ 3 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) := mul_nonneg (by norm_num) hK0V
  have hCsb6 : 0 ≤ (Csb * (2 * logScale N ^ 3) ^ 6) :=
    mul_nonneg hCsbL (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hLpos.le 3)) 6)
  have hGb : (∑ c' ∈ st_ctr V' ((N : ℝ) ^ M₀), ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t) ≤ Cst * logScale N ^ mst * V' * (P.crowd N V' * (∑ c' ∈ st_ctr V' ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V' c' γ f 0 (st_T1 P A entry γ tf V' c'))) := by
    have hIbd : ∀ c' ∈ st_ctr V' ((N : ℝ) ^ M₀),
        ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t ≤
        Cst * logScale N ^ mst * V' * (P.crowd N V' *
          budget c₀ ζ P.ε A P.H 0 V' c' γ f 0 (st_T1 P A entry γ tf V' c')) :=
      fun c' _ => (hst N hNNst hN2 P hP hA tf htf A entry γ f hG V' c' hV' hL5').2.2
    calc _ ≤ ∑ c' ∈ st_ctr V' ((N : ℝ) ^ M₀), Cst * logScale N ^ mst * V' * (P.crowd N V' *
            budget c₀ ζ P.ε A P.H 0 V' c' γ f 0 (st_T1 P A entry γ tf V' c')) :=
          Finset.sum_le_sum hIbd
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]
  have hG2 : (∑ c' ∈ st_ctr V' ((N : ℝ) ^ M₀), ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t) ≤ (Cst * logScale N ^ mst * V' * (P.crowd N V' * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V'))))) :=
    hGb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBt' hcrowd')
      (mul_nonneg (mul_nonneg hCst.le hL0m) hV'pos.le))
  have hX3 : 3 * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V))) ≤ 3 * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by
    have h := mul_le_mul_of_nonneg_left hA1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg hClL (pow_nonneg hLpos.le 16)))
    calc 3 * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V))) = 3 * (Cl * logScale N ^ 16) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)) := by ring
      _ ≤ 3 * (Cl * logScale N ^ 16) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := h
      _ = 3 * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by ring
  have S6 : (charge N / P.ε / V ^ 3) * (3 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)))) ≤
      (3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (m1 + 16) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    calc (charge N / P.ε / V ^ 3) * (3 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V))))
        = (3 * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)))) * ((charge N / P.ε / V ^ 3) * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V) := by ring
      _ ≤ (3 * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)))) *
            ((C₀ + 1) * logScale N ^ m1 * ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν))) :=
          mul_le_mul hX3 hQ1
            (mul_nonneg (mul_nonneg hpre' hKk) hVpos.le)
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hClL (pow_nonneg hLpos.le 16)) hY0))
      _ = (3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (m1 + 16) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by rw [pow_add]; ring
  have hK1nn : 0 ≤ Csb * 64 * Cst * Cl * logScale N ^ (mst + 34) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCsbL (by norm_num)) hCst.le) hClL)
      (pow_nonneg hLpos.le _)
  have S7 : (charge N / P.ε / V ^ 3) * ((Csb * (2 * logScale N ^ 3) ^ 6) * (Cst * logScale N ^ mst * V' * (P.crowd N V' * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V')))))) ≤
      (512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (mst + 43) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    calc (charge N / P.ε / V ^ 3) * ((Csb * (2 * logScale N ^ 3) ^ 6) * (Cst * logScale N ^ mst * V' * (P.crowd N V' * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V'))))))
        = (Csb * 64 * Cst * Cl * logScale N ^ (mst + 34)) * ((charge N / P.ε / V ^ 3) * V' * P.crowd N V') * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V')) := by
          ring
      _ ≤ (Csb * 64 * Cst * Cl * logScale N ^ (mst + 34)) *
            (8 * logScale N ^ 9 * ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν))) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V')) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2 hK1nn) hA2nn
      _ ≤ (Csb * 64 * Cst * Cl * logScale N ^ (mst + 34)) *
            (8 * logScale N ^ 9 * ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν))) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
          mul_le_mul_of_nonneg_left hA2
            (mul_nonneg hK1nn (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hLpos.le 9))
              (mul_nonneg hCs0 hD0)))
      _ = (512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (mst + 43) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring
  have hLe1 : logScale N ^ (m1 + 16) ≤ logScale N ^ (m1 + mst + 43) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hLe2 : logScale N ^ (mst + 43) ≤ logScale N ^ (m1 + mst + 43) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hc1 : 0 ≤ 3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hClL) hCs0
  have hc2 : 0 ≤ (512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsbL) hCst.le) hClL) hCs0
  have T1 : (3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (m1 + 16) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) ≤
      (3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (m1 + mst + 43) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe1 hc1) hD0) hY0
  have T2 : (512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (mst + 43) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) ≤
      (512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (m1 + mst + 43) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe2 hc2) hD0) hY0
  -- assembly
  calc _ ≤ _ := hsumcell
    _ = (charge N / P.ε / V ^ 3) * (((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) * (∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x))) + (charge N / P.ε / V ^ 3) * (2 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V * (∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A P.H 0 V x γ 0 (st_T1 P A entry γ tf V x))) + (charge N / P.ε / V ^ 3) * (∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), ∑ c' ∈ (st_ctr V' ((N : ℝ) ^ M₀)).filter (fun c' => ‖x - c'‖ ≤ V'), ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (charge N / P.ε / V ^ 3) * (((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) * (∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x))) + (charge N / P.ε / V ^ 3) * (2 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V) * V * (∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x))) + (charge N / P.ε / V ^ 3) * ((Csb * (2 * logScale N ^ 3) ^ 6) * (∑ c' ∈ st_ctr V' ((N : ℝ) ^ M₀), ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSE hK0V) hpre')
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSD hb1nn) hpre'))
          (mul_le_mul_of_nonneg_left hSC hpre')
    _ = (charge N / P.ε / V ^ 3) * (3 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) * (∑ x ∈ st_ctr V ((N : ℝ) ^ M₀), budget c₀ ζ P.ε A P.H 0 V x γ f 0 (st_T1 P A entry γ tf V x))) + (charge N / P.ε / V ^ 3) * ((Csb * (2 * logScale N ^ 3) ^ 6) * (∑ c' ∈ st_ctr V' ((N : ℝ) ^ M₀), ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t)) := by ring
    _ ≤ (charge N / P.ε / V ^ 3) * (3 * ((C₀ + 1) * logScale N ^ m1 * P.crowd N V * V) * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)))) +
          (charge N / P.ε / V ^ 3) * ((Csb * (2 * logScale N ^ 3) ^ 6) * (Cst * logScale N ^ mst * V' * (P.crowd N V' * (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V')))))) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBt h3a1) hpre')
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG2 hCsb6) hpre')
    _ ≤ (3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (m1 + mst + 43) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) + (512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) * logScale N ^ (m1 + mst + 43) * ((N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
        add_le_add (S6.trans T1) (S7.trans T2)
    _ = (3 * (C₀ + 1) * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3) + 512 * Csb * Cst * Cl * (C₁ ^ 4 + 2 * C₁ ^ 3)) *
          logScale N ^ (m1 + mst + 43) * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring

end ChaosF.Proofs
