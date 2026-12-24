module

public import ChaosF.Section3.Proofs.SparseCells2

/-! # Part F, Section 3: sums of the cell budgets (definitions and monotonicity)

The sizes `V ≤ R` (`ss_sizes`), the common radius `M = N^{M₀}` through the centres `st_ctr`, the sum of the
budgets of the first family `calL`, and `calZ = sparseSum + calL`; both are nonnegative and nondecreasing in `R`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The sizes `2^l W_r ≤ R` for the indices `l` below a logarithmic bound. -/
noncomputable def ss_sizes (P : Params) (N : ℕ) (R : ℝ) : Finset ℝ :=
  ((Finset.range (⌈Real.log (P.Rmax N / P.Wr) / Real.log 2⌉₊ + 2)).image (fun l : ℕ => (2 : ℝ) ^ l * P.Wr)).filter
    (fun V => P.IsSize N V ∧ V ≤ R)

lemma ss_mem (P : Params) (N : ℕ) (R V : ℝ) (hWr : 0 < P.Wr) :
    V ∈ ss_sizes P N R ↔ P.IsSize N V ∧ V ≤ R := by
  unfold ss_sizes
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, ?_⟩
  rintro ⟨hV, hVR⟩
  refine ⟨?_, hV, hVR⟩
  obtain ⟨l, rfl, hl⟩ := hV
  rw [Finset.mem_image]
  refine ⟨l, ?_, rfl⟩
  rw [Finset.mem_range]
  rcases hl with hl | hl
  · subst hl
    simp
  · by_cases h0 : l = 0
    · subst h0; simp
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Nat.add_sub_cancel] at hl
    have hX : (2 : ℝ) ^ j < P.Rmax N / P.Wr := by
      rw [lt_div_iff₀ hWr]; exact hl
    have hjX : (j : ℝ) < (Real.log (P.Rmax N / P.Wr) / Real.log 2) := by
      rw [lt_div_iff₀ hlog2]
      have h5 := Real.log_lt_log (by positivity) hX
      rw [Real.log_pow] at h5
      linarith
    have hc := Nat.le_ceil ((Real.log (P.Rmax N / P.Wr) / Real.log 2))
    have : j < ⌈Real.log (P.Rmax N / P.Wr) / Real.log 2⌉₊ := by
      have : (j : ℝ) < (⌈Real.log (P.Rmax N / P.Wr) / Real.log 2⌉₊ : ℝ) := lt_of_lt_of_le hjX hc
      exact_mod_cast this
    omega

lemma ss_pos (P : Params) (N : ℕ) (R V : ℝ) (hWr : 0 < P.Wr) (hV : V ∈ ss_sizes P N R) : 0 < V := by
  obtain ⟨⟨l, rfl, -⟩, -⟩ := (ss_mem P N R V hWr).1 hV
  positivity

lemma ss_sizes_mono (P : Params) (N : ℕ) (hWr : 0 < P.Wr) {R R' : ℝ} (h : R ≤ R') :
    ss_sizes P N R ⊆ ss_sizes P N R' := by
  intro V hV
  rw [ss_mem P N R' V hWr]
  rw [ss_mem P N R V hWr] at hV
  exact ⟨hV.1, hV.2.trans h⟩

/-- The number of sizes is logarithmic when `R_max ≤ N^{2m} W_r`. -/
lemma ss_card (P : Params) (N : ℕ) (hN : 2 ≤ N) (R : ℝ) (m : ℕ) (hWr : 0 < P.Wr) (hR : 0 < P.Rmax N)
    (hRm : P.Rmax N ≤ (N : ℝ) ^ (2 * m) * P.Wr) :
    ((ss_sizes P N R).card : ℝ) ≤ (2 * m / Real.log 2 + 3) * logScale N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX : 0 < P.Rmax N / P.Wr := div_pos hR hWr
  have hXle : P.Rmax N / P.Wr ≤ (N : ℝ) ^ (2 * m) := by
    rw [div_le_iff₀ hWr]; linarith [mul_comm ((N : ℝ) ^ (2 * m)) P.Wr]
  have hlogN : Real.log N ≤ logScale N := by
    show Real.log N ≤ Real.log (2 * N)
    exact Real.log_le_log (by positivity) (by linarith)
  have hL1 : 1 ≤ logScale N := st_logScale_one hN
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have hlogX : Real.log (P.Rmax N / P.Wr) ≤ 2 * m * Real.log N := by
    calc Real.log (P.Rmax N / P.Wr) ≤ Real.log ((N : ℝ) ^ (2 * m)) :=
          Real.log_le_log hX hXle
      _ = 2 * m * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have hb : (Real.log (P.Rmax N / P.Wr) / Real.log 2) ≤ (2 * m / Real.log 2) * logScale N := by
    rw [div_le_iff₀ hlog2]
    have h4 : (2 * m / Real.log 2) * logScale N * Real.log 2 = 2 * m * logScale N := by
      field_simp
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left hlogN hm0]
  have hcard : (ss_sizes P N R).card ≤ ⌈Real.log (P.Rmax N / P.Wr) / Real.log 2⌉₊ + 2 := by
    refine (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans ?_)
    simp
  have hceil : (⌈Real.log (P.Rmax N / P.Wr) / Real.log 2⌉₊ : ℝ) ≤ max ((Real.log (P.Rmax N / P.Wr) / Real.log 2)) 0 + 1 := by
    rcases le_total 0 ((Real.log (P.Rmax N / P.Wr) / Real.log 2)) with h | h
    · have := Nat.ceil_lt_add_one h
      rw [max_eq_left h]; linarith
    · rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
      have := le_max_right (Real.log (P.Rmax N / P.Wr) / Real.log 2) 0
      linarith
  have hmax : max ((Real.log (P.Rmax N / P.Wr) / Real.log 2)) 0 ≤ (2 * m / Real.log 2) * logScale N := by
    apply max_le hb
    have : 0 ≤ (2 * m / Real.log 2) * logScale N := by positivity
    exact this
  have hcardR : ((ss_sizes P N R).card : ℝ) ≤ (2 * m / Real.log 2) * logScale N + 3 := by
    have h1 : ((ss_sizes P N R).card : ℝ) ≤ ((⌈Real.log (P.Rmax N / P.Wr) / Real.log 2⌉₊ + 2 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    push_cast at h1
    linarith
  have hexp : (2 * (m : ℝ) / Real.log 2 + 3) * logScale N = (2 * m / Real.log 2) * logScale N + 3 * logScale N := by
    ring
  rw [hexp]
  linarith

/-- The first family budget sum, the common radius `N^{M₀}` is taken through `st_ctr`. -/
noncomputable def calL (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) (R : ℝ) : ℝ :=
  ∑ V ∈ ss_sizes P N R, ∑ c ∈ st_ctr V ((N : ℝ) ^ M₀),
    budgetB ζ P.ε A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c)

/-- `calZ R = D(R) + calL R`. -/
noncomputable def calZ (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) (R : ℝ) : ℝ :=
  sparseSum ζ P A entry γ tf R + calL ζ P A entry γ f tf M₀ R

lemma budgetB_nonneg {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {H V : ℝ} {c : Phase} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} {t₂ : ℝ} (hε : 0 < ε) (hV : 0 < V) (ht : 0 ≤ t₂) :
    0 ≤ budgetB ζ ε A H 0 V c γ f 0 t₂ := by
  unfold budgetB
  refine mul_nonneg (div_nonneg (div_nonneg (st_charge_nonneg N) hε.le) (pow_nonneg hV.le 3)) ?_
  refine intervalIntegral.integral_nonneg ht fun t _ => ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ ?_
  · unfold mu
    have : 0 ≤ ‖(γ t i).1 - (γ t j).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
    exact inv_nonneg.mpr (by linarith)
  · refine add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ => ?_)
    unfold pairF
    exact mul_nonneg (st_charge_nonneg N) (norm_nonneg _)

lemma calL_nonneg (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) (R : ℝ) (hWr : 0 < P.Wr) (hε : 0 < P.ε) (h0 : 0 ≤ tf) :
    0 ≤ calL ζ P A entry γ f tf M₀ R := by
  unfold calL
  refine Finset.sum_nonneg fun V hV => Finset.sum_nonneg fun c _ => ?_
  exact budgetB_nonneg hε (ss_pos P N R V hWr hV) (st_T1_nonneg P A entry γ tf V c h0)

lemma calL_mono (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) {R R' : ℝ} (hWr : 0 < P.Wr) (hε : 0 < P.ε) (h0 : 0 ≤ tf)
    (h : R ≤ R') : calL ζ P A entry γ f tf M₀ R ≤ calL ζ P A entry γ f tf M₀ R' := by
  unfold calL
  refine Finset.sum_le_sum_of_subset_of_nonneg (ss_sizes_mono P N hWr h) fun V hV _ => ?_
  exact Finset.sum_nonneg fun c _ => budgetB_nonneg hε (ss_pos P N R' V hWr hV) (st_T1_nonneg P A entry γ tf V c h0)

/-- A term of the sum `D(R)` is nonnegative. -/
lemma sparseTerm_nonneg (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (t : ℝ) (i j : Fin N) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) :
    0 ≤ pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
      pairLevel P A entry γ t i j ^ 2 := by
  have hl : 0 < pairLevel P A entry γ t i j := by
    unfold pairLevel
    exact lt_of_lt_of_le hWr (le_min (sl_ge P A entry γ t _ hWr hH hR) (sl_ge P A entry γ t _ hWr hH hR))
  have hF : 0 ≤ pairF ζ P.ε (γ t) i j := mul_nonneg (st_charge_nonneg N) (norm_nonneg _)
  exact div_nonneg (mul_nonneg hF (le_min (sm_relSize_nonneg hH _ _) hl.le)) (sq_nonneg _)

lemma sparseSum_nonneg (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R : ℝ) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) (h0 : 0 ≤ tf) :
    0 ≤ sparseSum ζ P A entry γ tf R := by
  unfold sparseSum
  refine intervalIntegral.integral_nonneg h0 fun t _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sparseTerm_nonneg ζ P A entry γ t i j hWr hH hR

lemma sparseSum_mono {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf : ℝ) (c C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c C₁ m)
    (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H)
    (hsys : IsSystem ζ P.ε A 0 tf γ f) {R R' : ℝ} (h : R ≤ R') :
    sparseSum ζ P A entry γ tf R ≤ sparseSum ζ P A entry γ tf R' := by
  have hWr := hA.pos.2.2.2.2.1
  have hH := hA.pos.2.2.2.1
  have hR : 0 < P.R1 N := sn_R1_pos P N hN hA.pos.2.2.2.2.2
  unfold sparseSum
  have i1 := (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (sm_D hζ P A entry γ f tf c C₁ m hA hN hL h0 htf hsys R)
  have i2 := (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (sm_D hζ P A entry γ f tf c C₁ m hA hN hL h0 htf hsys R')
  refine intervalIntegral.integral_mono_on h0 i1 i2 fun t _ => ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ?_
  · intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1, hj.2.2.trans h⟩
  · exact sparseTerm_nonneg ζ P A entry γ t i j hWr hH hR

lemma calZ_nonneg (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) (R : ℝ) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N)
    (hε : 0 < P.ε) (h0 : 0 ≤ tf) : 0 ≤ calZ ζ P A entry γ f tf M₀ R :=
  add_nonneg (sparseSum_nonneg ζ P A entry γ tf R hWr hH hR h0)
    (calL_nonneg ζ P A entry γ f tf M₀ R hWr hε h0)

lemma calZ_mono {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) (c C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c C₁ m)
    (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H)
    (hsys : IsSystem ζ P.ε A 0 tf γ f) {R R' : ℝ} (h : R ≤ R') :
    calZ ζ P A entry γ f tf M₀ R ≤ calZ ζ P A entry γ f tf M₀ R' :=
  add_le_add (sparseSum_mono hζ P A entry γ f tf c C₁ m hA hN hL h0 htf hsys h)
    (calL_mono ζ P A entry γ f tf M₀ (hA.pos.2.2.2.2.1) (hA.pos.2.2.1) h0 h)

/-- Overlap of one label: the centres of mesh `V` within `ρ V` of a fixed point are at most `C ρ^6`. -/
lemma sb_count : ∃ C : ℝ, 0 < C ∧ ∀ (V ρ : ℝ) (S : Finset Phase), 0 < V → 1 ≤ ρ →
    (∀ c ∈ S, IsLattice V c) → ∀ z : Phase,
      ((S.filter (fun c => ‖z - c‖ ≤ ρ * V)).card : ℝ) ≤ C * ρ ^ 6 := by
  obtain ⟨C, hC, h⟩ := sp_overlap
  refine ⟨C, hC, fun V ρ S hV hρ hS z => h V ρ hV hρ z _ ?_⟩
  intro c hc
  rw [Finset.mem_filter] at hc
  exact ⟨hS c hc.1, hc.2⟩

/-- Double-sum overlap: a sum over centres of pairs of labels near the centre is at most `C ρ^6` times
the full double sum (`g ≥ 0`). -/
lemma sb_double {K : ℝ} (S : Finset Phase) (A : Finset (Fin N)) (z : Fin N → Phase) (R : ℝ)
    (hK : ∀ i, ((S.filter (fun c => ‖z i - c‖ ≤ R)).card : ℝ) ≤ K) (g : Fin N → Fin N → ℝ)
    (hg : ∀ i j, 0 ≤ g i j) :
    ∑ c ∈ S, ∑ i ∈ A.filter (fun i => ‖z i - c‖ ≤ R), ∑ j ∈ A.filter (fun j => ‖z j - c‖ ≤ R), g i j ≤
      K * ∑ i ∈ A, ∑ j ∈ A, g i j := by
  have h1 : ∀ c ∈ S, ∑ i ∈ A.filter (fun i => ‖z i - c‖ ≤ R), ∑ j ∈ A.filter (fun j => ‖z j - c‖ ≤ R), g i j =
      ∑ i ∈ A, ∑ j ∈ A, if ‖z i - c‖ ≤ R then (if ‖z j - c‖ ≤ R then g i j else 0) else 0 := by
    intro c _
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi <;> simp [Finset.sum_filter, hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ∑ c ∈ S, (if ‖z i - c‖ ≤ R then (if ‖z j - c‖ ≤ R then g i j else 0) else 0)
      ≤ ∑ c ∈ S, (if ‖z i - c‖ ≤ R then g i j else 0) :=
        Finset.sum_le_sum fun c _ => by split_ifs <;> simp [hg i j]
    _ = ((S.filter (fun c => ‖z i - c‖ ≤ R)).card : ℝ) * g i j := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * g i j := mul_le_mul_of_nonneg_right (hK i) (hg i j)

/-- Single-sum overlap: `∑_c #near(c) ≤ C ρ^6 #A`. -/
lemma sb_sum {K : ℝ} (S : Finset Phase) (A : Finset (Fin N)) (z : Fin N → Phase) (R : ℝ)
    (hK : ∀ i, ((S.filter (fun c => ‖z i - c‖ ≤ R)).card : ℝ) ≤ K) :
    ∑ c ∈ S, ((A.filter (fun i => ‖z i - c‖ ≤ R)).card : ℝ) ≤ K * A.card := by
  have h1 : ∀ c ∈ S, ((A.filter (fun i => ‖z i - c‖ ≤ R)).card : ℝ) =
      ∑ i ∈ A, if ‖z i - c‖ ≤ R then (1 : ℝ) else 0 := by
    intro c _
    rw [Finset.sum_boole]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc ∑ i ∈ A, ∑ c ∈ S, (if ‖z i - c‖ ≤ R then (1 : ℝ) else 0)
      = ∑ i ∈ A, ((S.filter (fun c => ‖z i - c‖ ≤ R)).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_boole]
    _ ≤ ∑ i ∈ A, K := Finset.sum_le_sum fun i _ => hK i
    _ = K * A.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end ChaosF.Proofs
