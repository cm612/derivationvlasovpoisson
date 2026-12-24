module

public import ChaosF.Section3.Proofs.SparseCell
public import ChaosF.Section3.Proofs.SparseMeas
public import ChaosF.Section3.Proofs.SparseNum3
public import ChaosF.Section3.Proofs.HistoryMarked

/-! # Part F, Section 3: the cells of the sparse estimate

Centres of the lattices (`st_ctr`), the cut-off times of the two families of cells (`st_T1`, `st_T2`) and the cell
estimates obtained from `sc_cell` (`st_line1`, `st_line2`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Lattice centres of mesh `V` with norm at most `M`. -/
noncomputable def st_ctr (V M : ℝ) : Finset Phase :=
  if h : 0 < V then (finite_lattice_ball h 0 M).toFinset else ∅

lemma st_mem {V M : ℝ} (hV : 0 < V) (c : Phase) : c ∈ st_ctr V M ↔ IsLattice V c ∧ ‖c‖ ≤ M := by
  unfold st_ctr
  rw [dif_pos hV, Set.Finite.mem_toFinset]
  simp [zero_sub, norm_neg]

/-- First family: the cut-off time of the cell of centre `c`, size `V`. -/
noncomputable def st_T1 (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf V : ℝ) (c : Phase) : ℝ :=
  sSup ({0} ∪ {t | t ∈ Icc 0 tf ∧ level P A entry γ t c ≤ logScale N ^ 2 * V})

/-- Second family: the cut-off time of the slab `[n H_V, (n+1) H_V]`. -/
noncomputable def st_T2 (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf V : ℝ) (n : ℕ) (c : Phase) : ℝ :=
  sSup ({(n : ℝ) * P.HV N V} ∪
    {t | t ∈ Icc ((n : ℝ) * P.HV N V) (min ((n : ℝ) * P.HV N V + P.HV N V) tf) ∧
      ¬ Crowded2 P A entry γ t V ((n : ℝ) * P.HV N V) c})

lemma st_logScale_one (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  show 1 ≤ Real.log (2 * (N : ℝ))
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  linarith

lemma st_T1_bdd (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (c : Phase) (h0 : 0 ≤ tf) :
    BddAbove ({0} ∪ {t | t ∈ Icc 0 tf ∧ level P A entry γ t c ≤ logScale N ^ 2 * V}) := by
  refine ⟨tf, ?_⟩
  intro s hs
  rcases hs with hs | hs
  · rw [Set.mem_singleton_iff.1 hs]; exact h0
  · exact hs.1.2

lemma st_T1_nonneg (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (c : Phase) (h0 : 0 ≤ tf) : 0 ≤ st_T1 P A entry γ tf V c :=
  le_csSup (st_T1_bdd P A entry γ tf V c h0) (Or.inl rfl)

lemma st_T1_le (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (c : Phase) (h0 : 0 ≤ tf) : st_T1 P A entry γ tf V c ≤ tf := by
  apply csSup_le ⟨0, Or.inl rfl⟩
  intro s hs
  rcases hs with hs | hs
  · rw [Set.mem_singleton_iff.1 hs]; exact h0
  · exact hs.1.2

lemma st_T1_ge (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (c : Phase) (h0 : 0 ≤ tf) {t : ℝ} (ht : t ∈ Icc 0 tf) (hl : level P A entry γ t c ≤ logScale N ^ 2 * V) :
    t ≤ st_T1 P A entry γ tf V c :=
  le_csSup (st_T1_bdd P A entry γ tf V c h0) (Or.inr ⟨ht, hl⟩)

lemma st_T1_lt (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (c : Phase) (h0 : 0 ≤ tf) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) {t : ℝ}
    (ht : t ∈ Ico 0 (st_T1 P A entry γ tf V c)) :
    level P A entry γ t c ≤ logScale N ^ 2 * V := by
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup (⟨0, Or.inl rfl⟩ : ({0} ∪
    {t | t ∈ Icc 0 tf ∧ level P A entry γ t c ≤ logScale N ^ 2 * V}).Nonempty) ht.2
  rcases hs with hs | ⟨hs_in, hlev⟩
  · rw [Set.mem_singleton_iff.1 hs] at hts
    linarith [ht.1]
  · exact (sl_mono P A entry γ hts.le c hWr hH hR).trans hlev

lemma st_T2_bdd (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (n : ℕ) (c : Phase) (hHV : 0 ≤ P.HV N V) :
    BddAbove ({(n : ℝ) * P.HV N V} ∪
      {t | t ∈ Icc ((n : ℝ) * P.HV N V) (min ((n : ℝ) * P.HV N V + P.HV N V) tf) ∧
        ¬ Crowded2 P A entry γ t V ((n : ℝ) * P.HV N V) c}) := by
  refine ⟨(n : ℝ) * P.HV N V + P.HV N V, ?_⟩
  intro s hs
  rcases hs with hs | hs
  · rw [Set.mem_singleton_iff.1 hs]; linarith
  · exact hs.1.2.trans (min_le_left _ _)

lemma st_T2_ge (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (n : ℕ) (c : Phase) (hHV : 0 ≤ P.HV N V) :
    (n : ℝ) * P.HV N V ≤ st_T2 P A entry γ tf V n c :=
  le_csSup (st_T2_bdd P A entry γ tf V n c hHV) (Or.inl rfl)

lemma st_T2_le (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (n : ℕ) (c : Phase) (hHV : 0 ≤ P.HV N V) (ha : (n : ℝ) * P.HV N V ≤ tf) :
    st_T2 P A entry γ tf V n c ≤ min ((n : ℝ) * P.HV N V + P.HV N V) tf := by
  apply csSup_le ⟨(n : ℝ) * P.HV N V, Or.inl rfl⟩
  intro s hs
  rcases hs with hs | hs
  · rw [Set.mem_singleton_iff.1 hs]
    exact le_min (by linarith) ha
  · exact hs.1.2

lemma st_T2_lt (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf V : ℝ)
    (n : ℕ) (c : Phase) {t : ℝ} (ht : t ∈ Ico ((n : ℝ) * P.HV N V) (st_T2 P A entry γ tf V n c)) :
    ¬ Crowded2 P A entry γ t V ((n : ℝ) * P.HV N V) c := by
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup (⟨(n : ℝ) * P.HV N V, Or.inl rfl⟩ : ({(n : ℝ) * P.HV N V} ∪
      {t | t ∈ Icc ((n : ℝ) * P.HV N V) (min ((n : ℝ) * P.HV N V + P.HV N V) tf) ∧
        ¬ Crowded2 P A entry γ t V ((n : ℝ) * P.HV N V) c}).Nonempty) ht.2
  rcases hs with hs | hs
  · rw [Set.mem_singleton_iff.1 hs] at hts
    linarith [ht.1]
  · intro hcr
    exact hs.2 (crowded2_mono hts.le hcr)

lemma st_pow_bound {a b : ℕ} (hab : a ≤ b) {x : ℝ} (hN : 1 ≤ (N : ℝ))
    (hx : (N : ℝ) ^ (-(a : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (a : ℝ)) :
    (N : ℝ) ^ (-(b : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (b : ℝ) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith)).trans hx.1
  · exact hx.2.trans (Real.rpow_le_rpow_of_exponent_le hN hab')

lemma st_int_f {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {tf : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (h0 : 0 ≤ tf) (hs : IsSystem ζ ε A 0 tf γ f) :
    IntervalIntegrable (fun t => ∑ i ∈ A, ‖f t i‖) volume 0 tf := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le h0]
  exact continuousOn_finsetSum _ (fun i hi => (hs.exterior i hi).norm)

/-- The integral of the exterior term over `[a, b] ⊆ [0, t_f]` is at most the integral over `[0, t_f]`. -/
lemma st_int_le {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {tf : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (h0 : 0 ≤ tf) (hs : IsSystem ζ ε A 0 tf γ f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ tf) :
    (∫ t in a..b, ∑ i ∈ A, ‖f t i‖) ≤ ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ :=
  intervalIntegral.integral_mono_interval ha hab hbd
    (ae_of_all _ (fun t => Finset.sum_nonneg (fun i _ => norm_nonneg _))) (st_int_f h0 hs)

lemma st_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  positivity

/-- **Cell estimate, first family.** Applies `sc_cell` (through `LineAction` with exponent `ν/2`) to `[0, T1]`. -/
theorem st_line1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
      ∀ (V : ℝ) (q : Phase), P.IsSize N V → logScale N ^ 5 * V ≤ P.R1 N →
      let T := st_T1 P A entry γ tf V q
      (∫ t in (0 : ℝ)..T, ∑ i ∈ near A P.H 0 t (10 * V) q (γ t),
          ∑ j ∈ (near A P.H 0 t (10 * V) q (γ t)).filter (fun j => i < j),
            pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤
        C * logScale N ^ m' * Real.sqrt (charge N / P.ε) * V * (P.crowd N V * budget c₀ ζ P.ε A P.H 0 V q γ f 0 T) ∧
      (∫ t in (0 : ℝ)..T, ∑ i ∈ near A P.H 0 t (10 * V) q (γ t),
          ∑ j ∈ (near A P.H 0 t (10 * V) q (γ t)).filter (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
            pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤
        C * logScale N ^ m' * Real.sqrt (charge N / P.ε) ^ 2 * (P.crowd N V * budget c₀ ζ P.ε A P.H 0 V q γ f 0 T) ∧
      (∫ t in (0 : ℝ)..T, ∑ i ∈ near A P.H 0 t (10 * V) q (γ t),
          ∑ j ∈ (near A P.H 0 t (10 * V) q (γ t)).erase i, ∑ l ∈ (near A P.H 0 t (10 * V) q (γ t)).erase i,
            mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * pairF ζ P.ε (γ t) i l) ≤
        C * logScale N ^ m' * V * (P.crowd N V * budget c₀ ζ P.ε A P.H 0 V q γ f 0 T) := by
  obtain ⟨m1, N1, hcount⟩ := sl_count1 ζ ν c C₁ C₀ m hν.le hc hC₀
  obtain ⟨_, h7⟩ := sn_7 ν c C₁ m hν.le
  set m7 : ℕ := ⌈9 * ν + 23 * (m : ℝ) + 3⌉₊ with hm7
  obtain ⟨c₀, C, hc₀, hC, m', N₀', hL⟩ :=
    sc_cell ζ hζ (ν / 2) (C₀ + 1) (by positivity) (by linarith) (m1 + m7 + m + 1)
      (hLA (ν / 2) (C₀ + 1) (by positivity) (by linarith) (m1 + m7 + m + 1))
  refine ⟨c₀, C, hc₀, hC, m', max (max N₀' N1) (max ⌈C₀⌉₊ (⌈(max (C₁ ^ 4 + 2 * C₁ ^ 3) 1) ^ (2 / ν)⌉₊ + 2)), ?_⟩
  intro N hN hN2 P hPν hA tf htf A entry γ f hG V q hV hR
  intro T
  set M : ℕ := m1 + m7 + m + 1 with hMdef
  have hM1 : m1 ≤ M := by omega
  have hM7 : m7 ≤ M := by omega
  have hMm : m ≤ M := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNN0 : N₀' ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNC : ⌈C₀⌉₊ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNY : ⌈(max (C₁ ^ 4 + 2 * C₁ ^ 3) 1) ^ (2 / ν)⌉₊ ≤ N := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    omega
  have hC0N : C₀ ≤ N := (Nat.le_ceil C₀).trans (by exact_mod_cast hNC)
  have hKN : C₁ ^ 4 + 2 * C₁ ^ 3 ≤ (N : ℝ) ^ (ν / 2) := by
    have hY : (max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hNY)
    have hmax : 0 ≤ max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 : ((max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν)) ^ (ν / 2) = max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 := by
      rw [← Real.rpow_mul hmax, show (2 : ℝ) / ν * (ν / 2) = 1 by field_simp, Real.rpow_one]
    have h2 : max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 ≤ (N : ℝ) ^ (ν / 2) := by
      rw [← h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hmax _) hY (by linarith)
    exact (le_max_left _ _).trans h2
  have hsmall : (C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-P.ν) ≤ (N : ℝ) ^ (-(ν / 2)) := by
    rw [hPν]
    calc (C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν) ≤ (N : ℝ) ^ (ν / 2) * (N : ℝ) ^ (-ν) :=
          mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (-(ν / 2)) := by
          rw [← Real.rpow_add hN0]; congr 1; ring
  obtain ⟨hp, hk1, hε, hH, hWr, hW⟩ := hA.pos
  have hR1 : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hR1R0 : P.R1 N ≤ P.R0 N := by
    have h := R0_ge (N := N) P c hN0 hW hA.W_R0
    have h2 : (N : ℝ) ^ P.ν ≤ (N : ℝ) ^ (2 * P.ν + c) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [sn_R1]
    calc (N : ℝ) ^ P.ν * P.W ≤ (N : ℝ) ^ (2 * P.ν + c) * P.W := mul_le_mul_of_nonneg_right h2 hW.le
      _ ≤ P.R0 N := h
  have hR0 : 0 < P.R0 N := lt_of_lt_of_le hR1 hR1R0
  have hVlo := sp_size_bounds P N hWr hV
  have hV0 : 0 < V := lt_of_lt_of_le hWr hVlo.1
  have hL5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ (st_logScale_one hN2)
  have hVR1 : V ≤ P.R1 N := by
    have : V ≤ logScale N ^ 5 * V := le_mul_of_one_le_left hV0.le hL5
    linarith
  have hV2R0 : V ≤ 2 * P.R0 N := by linarith
  have hRmax := Rmax_ge (N := N) P c hN0 hW hA.W_R0
  have hRmaxR1 : P.R1 N ≤ P.Rmax N := by
    have h3 : P.R1 N ≤ (N : ℝ) ^ (2 * P.ν + c) * P.R1 N :=
      le_mul_of_one_le_left hR1.le (Real.one_le_rpow hN1 (by linarith))
    linarith
  have hVRmax : V ≤ 2 * P.Rmax N := by linarith
  have hb7 := h7 N hN2 P hPν hA V hVlo.1 hVRmax
  have hε' : 0 < P.ε := hε
  have hH1 : P.H ≤ 1 := hA.H_one
  have hbd : ∀ x ∈ ({P.ε, P.H, V, P.crowd N V} : Set ℝ),
      (N : ℝ) ^ (-(M : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (M : ℝ) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h <;> rw [h]
    · exact st_pow_bound hMm hN1 (hA.poly P.ε (by simp))
    · exact st_pow_bound hMm hN1 (hA.poly P.H (by simp))
    · exact st_pow_bound hM7 hN1 (hb7 V (by simp))
    · exact st_pow_bound hM7 hN1 (hb7 (P.crowd N V) (by simp))
  have hcharge : charge N / P.ε * P.crowd N V / V ^ 2 ≤ (N : ℝ) ^ (-(ν / 2)) := by
    have hs2 := sn_2 P N hN2 hc.le (by rw [hPν]; exact hν.le) hA hV0 hVlo.1 hV2R0
    rw [Real.sq_sqrt (div_nonneg (st_charge_nonneg N) hε.le)] at hs2
    exact hs2.trans hsmall
  have hcr : 0 ≤ P.crowd N V :=
    crowd_nonneg P hN0 (sn_sup_pos P N hN2 hp hW) hR0 hW hV0.le
  have hb0 : 0 ≤ budget c₀ ζ P.ε A P.H 0 V q γ f 0 0 := by
    unfold budget budgetE budgetD budgetB
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    positivity
  have hL1 : 0 ≤ logScale N ^ m' := pow_nonneg (by linarith [st_logScale_one hN2]) _
  rcases (st_T1_nonneg P A entry γ tf V q htf.1).eq_or_lt with h0 | hpos
  · have h0' : (0 : ℝ) = T := h0
    rw [← h0']
    simp only [intervalIntegral.integral_same]
    refine ⟨?_, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le hL1) (Real.sqrt_nonneg _)) hV0.le)
        (mul_nonneg hcr hb0)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hL1) (sq_nonneg _)) (mul_nonneg hcr hb0)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hL1) hV0.le) (mul_nonneg hcr hb0)
  · have hpos' : (0 : ℝ) < T := hpos
    have hTle : T ≤ tf := st_T1_le P A entry γ tf V q htf.1
    have hsys := sc_isSystem_sub hG.system (Set.Icc_subset_Icc le_rfl hTle)
    have hpolyM : ∀ i ∈ A, ∀ t ∈ Icc (0 : ℝ) T, ‖γ t i‖ ≤ (N : ℝ) ^ (M : ℝ) := fun i hi t ht =>
      (hG.poly i hi t ⟨ht.1, ht.2.trans hTle⟩).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hMm))
    have hexfM : (∫ t in (0 : ℝ)..T, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) ^ (M : ℝ) := by
      have hk : P.k ≤ (N : ℝ) ^ (m : ℝ) := (hA.poly _ (by simp)).2
      have hk0 : 0 ≤ P.k := by linarith
      have hpm : 0 ≤ (N : ℝ) ^ (m : ℝ) := Real.rpow_nonneg hN0.le _
      have h1 : C₀ * P.k * P.H ≤ (N : ℝ) * (N : ℝ) ^ (m : ℝ) := by
        calc C₀ * P.k * P.H ≤ C₀ * P.k := mul_le_of_le_one_right (mul_nonneg hC₀ hk0) hH1
          _ ≤ C₀ * (N : ℝ) ^ (m : ℝ) := mul_le_mul_of_nonneg_left hk hC₀
          _ ≤ (N : ℝ) * (N : ℝ) ^ (m : ℝ) := mul_le_mul_of_nonneg_right hC0N hpm
      have h2 : (N : ℝ) * (N : ℝ) ^ (m : ℝ) = (N : ℝ) ^ ((m : ℝ) + 1) := by
        rw [Real.rpow_add_one hN0.ne']; ring
      have h3 : (N : ℝ) ^ ((m : ℝ) + 1) ≤ (N : ℝ) ^ (M : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by
          have : (m : ℝ) + 1 ≤ M := by exact_mod_cast (by omega : m + 1 ≤ M)
          exact this)
      have hI := st_int_le htf.1 hG.system (le_refl (0 : ℝ)) hpos'.le hTle
      linarith [hG.exterior]
    have hcnt : ∀ t ∈ Ico (0 : ℝ) T, ((near A P.H 0 t (bigRadius N V) q (γ t)).card : ℝ) ≤
        (C₀ + 1) * logScale N ^ M * P.crowd N V := by
      intro t ht
      have hlev := st_T1_lt P A entry γ tf V q htf.1 hWr hH hR1 ht
      have htI : t ∈ Icc (0 : ℝ) tf := ⟨ht.1, ht.2.le.trans hTle⟩
      have hc1 := hcount N hNN1 hN2 P hPν hA tf htf A entry γ f hG V q t hV hR htI hlev
      have hLM : logScale N ^ m1 ≤ logScale N ^ M := pow_le_pow_right₀ (st_logScale_one hN2) hM1
      calc ((near A P.H 0 t (bigRadius N V) q (γ t)).card : ℝ)
          ≤ (C₀ + 1) * logScale N ^ m1 * P.crowd N V := hc1
        _ ≤ (C₀ + 1) * logScale N ^ M * P.crowd N V :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLM (by linarith)) hcr
    exact hL N hNN0 hN2 P.ε P.H V 0 0 T (P.crowd N V) hbd hH1 le_rfl hpos'
      (by linarith [htf.2]) hcharge A γ f hsys hpolyM hexfM q hcnt

end ChaosF.Proofs
