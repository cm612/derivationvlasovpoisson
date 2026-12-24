module

public import ChaosF.Section3.Proofs.SparseDhigh6
public import ChaosF.Section3.Proofs.SparseDlow

/-! # Part F, Section 3: the high part, seventh part (pointwise cover of part (c) by cell sums)

The integrand of `shCpart` at time `t` is covered, pair by pair, by the cell summands of the sizes
`V ∈ ss_sizes P N (2 R₀)`: for a pair `i < j` of part (c), `F/K ≤ 2/(V W_r) F|Δv|` for a size `V` with
`|Δv| ≤ V < 2|Δv|` and a centre `q` whose cell contains both labels with `t` in the cell's time range
(`sh_cell1` for `L⁵V ≤ R₁`, `sh_cell2` for `L⁵V > R₁`). The sum over the pairs is turned into the sum over
the cells by `sd_swap`, and each cell is compared with the family integrand `shFam`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The cell summand of one pair `i < j` in the cell `(V, q)` at time `t`, for the family of `V`. -/
noncomputable def sh7E (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t V : ℝ) (q : Phase) (i j : Fin N) : ℝ :=
  if logScale N ^ 5 * V ≤ P.R1 N then
    (if (0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q) ∧ i < j ∧ i ∈ near A P.H 0 t (10 * V) q (γ t) ∧
        j ∈ near A P.H 0 t (10 * V) q (γ t) ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖ then
      2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) else 0)
  else
    (if (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V ⌊t / P.HV N V⌋₊ q) ∧
        i < j ∧ i ∈ near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t) ∧
        j ∈ near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t) ∧
        V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖ then
      2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) else 0)

/-- The cell family integrand of the cell `(V, q)` at time `t`: the first family for `L⁵V ≤ R₁`, the sum over
the slabs of the second family otherwise (the integrands of `sh_V1`, `sh_V2`). -/
noncomputable def shFam (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t V : ℝ) (q : Phase) : ℝ :=
  if logScale N ^ 5 * V ≤ P.R1 N then
    (if 0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q then 2 / (V * P.Wr) * shPhi ζ P.ε A γ P.H 0 V q t else 0)
  else
    ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
        2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0)

/-- Sums over the pairs of a condition `c` and a labelling `S ⊆ A`. -/
lemma sh7_sum (A S : Finset (Fin N)) (hS : S ⊆ A) (c : Prop) [Decidable c] (p : Fin N → Fin N → Prop)
    [∀ i j, Decidable (p i j)] (g : Fin N → Fin N → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, (if c ∧ i < j ∧ i ∈ S ∧ j ∈ S ∧ p i j then g i j else 0) =
      if c then ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧ p i j), g i j else 0 := by
  by_cases hc : c
  · rw [if_pos hc]
    have h1 : ∀ i j, (if c ∧ i < j ∧ i ∈ S ∧ j ∈ S ∧ p i j then g i j else 0) =
        (if i < j ∧ i ∈ S ∧ j ∈ S then (if p i j then g i j else 0) else 0) := by
      intro i j
      by_cases a : i < j <;> by_cases b : i ∈ S <;> by_cases d : j ∈ S <;> by_cases e : p i j <;>
        simp [hc, a, b, d, e]
    simp only [h1]
    rw [sd_conv A S hS (fun i j => if p i j then g i j else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases a : i < j <;> by_cases b : p i j <;> simp [a, b]
  · simp [hc]

/-- The `shPhi` identity: the sum of the cell summands over the labelled pairs is `2/(V W_r) shPhi`. -/
lemma sh7_shPhi (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (γ : ℝ → Config N) (H a V : ℝ) (q : Phase) (t : ℝ) :
    ∑ i ∈ near A H a t (10 * V) q (γ t), ∑ j ∈ (near A H a t (10 * V) q (γ t)).filter
        (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
      2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) =
    2 / (V * P.Wr) * shPhi ζ P.ε A γ H a V q t := by
  unfold shPhi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma sh7E_nonneg (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t V : ℝ) (q : Phase) (i j : Fin N) (hWr : 0 < P.Wr) (hV : 0 ≤ V) :
    0 ≤ sh7E ζ P A entry γ tf t V q i j := by
  unfold sh7E
  have hc : 0 ≤ 2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) :=
    mul_nonneg (div_nonneg two_pos.le (mul_nonneg hV hWr.le))
      (mul_nonneg (sd_pairF_nonneg ζ _ _ _ _) (norm_nonneg _))
  split_ifs <;> first | exact hc | exact le_rfl

/-- The first family: the cell sum of `sh7E` is the family integrand. -/
lemma sh7_fam1 (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t V : ℝ) (q : Phase) (hS : near A P.H 0 t (10 * V) q (γ t) ⊆ A) (hf : logScale N ^ 5 * V ≤ P.R1 N) :
    ∑ i ∈ A, ∑ j ∈ A, sh7E ζ P A entry γ tf t V q i j = shFam ζ P A entry γ tf t V q := by
  unfold shFam
  rw [if_pos hf]
  simp only [sh7E, if_pos hf]
  rw [sh7_sum A (near A P.H 0 t (10 * V) q (γ t)) hS (0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q)
    (fun i j => V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖)
    (fun i j => 2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖))]
  split_ifs with hc
  · exact sh7_shPhi ζ P A γ P.H 0 V q t
  · rfl

/-- The second family: the cell sum of `sh7E` is at most the sum over the slabs. -/
lemma sh7_fam2 (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t V : ℝ) (q : Phase) (htf : t ≤ tf) (hHV : 0 < P.HV N V) (ht : 0 ≤ t) (hf : ¬ logScale N ^ 5 * V ≤ P.R1 N)
    (hS : near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t) ⊆ A)
    (hV : 0 ≤ V) (hWr : 0 < P.Wr) :
    ∑ i ∈ A, ∑ j ∈ A, sh7E ζ P A entry γ tf t V q i j ≤ shFam ζ P A entry γ tf t V q := by
  unfold shFam
  rw [if_neg hf]
  simp only [sh7E, if_neg hf]
  rw [sh7_sum A (near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t)) hS
    (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V ⌊t / P.HV N V⌋₊ q)
    (fun i j => V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖)
    (fun i j => 2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖))]
  have hnn : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
      0 ≤ (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
        2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) := by
    intro n _
    split_ifs
    · exact mul_nonneg (div_nonneg two_pos.le (mul_nonneg hV hWr.le)) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (sd_pairF_nonneg ζ _ _ _ _) (norm_nonneg _))
    · exact le_rfl
  by_cases hc : ((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V ≤ t ∧
      t ≤ st_T2 P A entry γ tf V ⌊t / P.HV N V⌋₊ q
  · rw [if_pos hc]
    have hnr : ⌊t / P.HV N V⌋₊ ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right htf hHV.le)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun n : ℕ =>
      (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
        2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0)) hnn hnr)
    rw [sh7_shPhi, if_pos hc]
  · rw [if_neg hc]
    exact Finset.sum_nonneg hnn

/-- The first-family or second-family cell sum of `sh7E` over the pairs, bounded by the family integrand. -/
lemma sh7_fam (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t V : ℝ) (q : Phase) (ht : 0 ≤ t) (htf : t ≤ tf) (hHV : 0 < P.HV N V) (hWr : 0 < P.Wr) (hV : 0 ≤ V)
    (hS1 : logScale N ^ 5 * V ≤ P.R1 N → near A P.H 0 t (10 * V) q (γ t) ⊆ A)
    (hS2 : ¬ logScale N ^ 5 * V ≤ P.R1 N →
      near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t) ⊆ A) :
    ∑ i ∈ A, ∑ j ∈ A, sh7E ζ P A entry γ tf t V q i j ≤ shFam ζ P A entry γ tf t V q := by
  by_cases hf : logScale N ^ 5 * V ≤ P.R1 N
  · exact le_of_eq (sh7_fam1 ζ P A entry γ tf t V q (hS1 hf) hf)
  · exact sh7_fam2 ζ P A entry γ tf t V q htf hHV ht hf (hS2 hf) hV hWr

lemma sh7_size_pos (P : Params) (N : ℕ) (hWr : 0 < P.Wr) {R V : ℝ} (h : V ∈ ss_sizes P N R) : 0 < V := by
  rw [ss_mem P N R V hWr] at h
  obtain ⟨⟨l, hl, -⟩, -⟩ := h
  rw [hl]
  exact mul_pos (by positivity) hWr

lemma sh7_size_ge (P : Params) (N : ℕ) (hWr : 0 < P.Wr) {R V : ℝ} (h : V ∈ ss_sizes P N R) : P.Wr ≤ V := by
  rw [ss_mem P N R V hWr] at h
  obtain ⟨⟨l, hl, -⟩, -⟩ := h
  rw [hl]
  exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))

/-- The pair bound: `F/K ≤ 2/(V W_r) F x` for `K ≥ W_r` and `V < 2x`. -/
lemma sh7_bd {F K x V Wr : ℝ} (hF : 0 ≤ F) (hWr : 0 < Wr) (hK : Wr ≤ K) (hV : 0 < V) (hVx : V < 2 * x) :
    F / K ≤ 2 / (V * Wr) * (F * x) := by
  have h1 : F / K ≤ F / Wr := div_le_div_of_nonneg_left hF hWr hK
  have h2 : 2 / (V * Wr) * (F * x) = F / Wr * (2 * x / V) := by ring
  have h3 : 1 ≤ 2 * x / V := by
    rw [le_div_iff₀ hV]
    linarith
  rw [h2]
  exact h1.trans (le_mul_of_one_le_right (div_nonneg hF hWr.le) h3)

/-- **Pair cover**: a part-(c) pair `i < j` is covered by one cell summand of a size `V ∈ ss_sizes P N (2 R₀)`. -/
lemma sh7_pair (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ}
    (hA : P.Admissible N c C₁ m) (hc : 0 ≤ c) (hν : 0 ≤ P.ν) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R M t : ℝ) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (ht : t ∈ Icc 0 tf)
    (hR15 : logScale N ^ 15 * R ≤ P.R1 N)
    (hM1 : ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.Rmax N ≤ M)
    (hM2 : ∀ e ∈ A, ∀ V : ℝ, 0 < V → V ≤ 2 * P.R0 N →
      ‖mark (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (γ t e)‖ + V ≤ M)
    (i j : Fin N) (hi : i ∈ A) (hj : j ∈ A) (hij : i < j)
    (hd : ‖(γ t i).1 - (γ t j).1‖ < P.H * P.Wr / 2)
    (hK : pairLevel P A entry γ t i j ≤ R)
    (hKu : pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j))
    (hx : ‖(γ t i).2 - (γ t j).2‖ < P.R0 N) :
    ∃ V ∈ ss_sizes P N (2 * P.R0 N), ∃ q ∈ st_ctr V M,
      pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j ≤ sh7E ζ P A entry γ tf t V q i j := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hk : 0 < P.k := by linarith
  have hR1 : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have hR0 : 0 < P.R0 N := sn_R0_pos P N hN2 hp hk hW hWr
  have hRm : P.R0 N ≤ P.Rmax N := by
    unfold Params.Rmax
    exact le_mul_of_one_le_left hR0.le (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hν)
  have hWrR1 : P.Wr ≤ P.R1 N := by
    unfold Params.R1
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ P.ν := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hν
    have hc1 : (N : ℝ) ^ (-c) ≤ 1 := sn_pow_le_one hN2 (by linarith)
    calc P.Wr ≤ (N : ℝ) ^ (-c) * P.W := hA.Wr_W
      _ ≤ P.W := mul_le_of_le_one_left hW.le hc1
      _ = 1 * P.W := (one_mul _).symm
      _ ≤ (N : ℝ) ^ P.ν * P.W := mul_le_mul_of_nonneg_right h1 hW.le
  have hK0 : P.Wr ≤ pairLevel P A entry γ t i j := by
    unfold pairLevel
    exact le_min (sl_ge P A entry γ t _ hWr hH hR1) (sl_ge P A entry γ t _ hWr hH hR1)
  have hR' : 0 ≤ R := le_trans hWr.le (hK0.trans hK)
  have hu : relSize P.H (γ t i) (γ t j) = ‖(γ t i).2 - (γ t j).2‖ + ‖(γ t i).1 - (γ t j).1‖ / P.H := rfl
  obtain ⟨hWx, hux⟩ := sh_c_bounds hH hd hu hK0 hKu
  obtain ⟨V, hVS, hxV, hVx⟩ := sh_c_size P N hWr hRm hWx hx
  have hV0 : 0 < V := by linarith
  have hVR0 : V ≤ 2 * P.R0 N := by linarith
  have hVR : V ≤ 2 * P.Rmax N := by linarith
  have hVmem : V ∈ ss_sizes P N (2 * P.R0 N) := (ss_mem P N _ V hWr).2 ⟨hVS, hVR0⟩
  refine ⟨V, hVmem, ?_⟩
  have hVW : P.Wr ≤ V := sh7_size_ge P N hWr hVmem
  have hHVpos : 0 < P.HV N V := by
    unfold Params.HV
    exact mul_pos hH (lt_min one_pos (div_pos hR1 hV0))
  have hbd := sh7_bd (F := pairF ζ P.ε (γ t) i j) (K := pairLevel P A entry γ t i j)
    (x := ‖(γ t i).2 - (γ t j).2‖) (V := V) (Wr := P.Wr) (sd_pairF_nonneg ζ _ _ _ _) hWr hK0 hV0 hVx
  by_cases hf : logScale N ^ 5 * V ≤ P.R1 N
  · -- first family: `L⁵ V ≤ R₁`
    obtain ⟨q, hq, hi', hj', ht'⟩ : ∃ q ∈ st_ctr V M, i ∈ near A P.H 0 t (10 * V) q (γ t) ∧
        j ∈ near A P.H 0 t (10 * V) q (γ t) ∧ t ≤ st_T1 P A entry γ tf V q := by
      have hcell : ∀ e o : Fin N, e ∈ A → o ∈ A → level P A entry γ t (mark P.H 0 t (γ t e)) ≤ R →
          level P A entry γ t (mark P.H 0 t (γ t e)) < relSize P.H (γ t e) (γ t o) →
          relSize P.H (γ t e) (γ t o) < 2 * ‖(γ t e).2 - (γ t o).2‖ →
          ‖(γ t e).2 - (γ t o).2‖ ≤ V → ∃ q ∈ st_ctr V M, e ∈ near A P.H 0 t (10 * V) q (γ t) ∧
            o ∈ near A P.H 0 t (10 * V) q (γ t) ∧ t ≤ st_T1 P A entry γ tf V q :=
        fun e o he ho h1 h2 h3 h4 => sh_cell1 P N hN hA A entry γ tf R M t h0 htf ht e o he ho h1 h2 h3
          (hM1 e he) V hVS h4 hVR
      rcases le_total (level P A entry γ t (mark P.H 0 t (γ t i)))
          (level P A entry γ t (mark P.H 0 t (γ t j))) with hle | hle
      · unfold pairLevel at hK hKu
        rw [min_eq_left hle] at hK hKu
        exact hcell i j hi hj hK hKu hux hxV
      · unfold pairLevel at hK hKu
        rw [min_eq_right hle] at hK hKu
        have hKu' : level P A entry γ t (mark P.H 0 t (γ t j)) < relSize P.H (γ t j) (γ t i) := by
          rw [sd_relSize_comm]; exact hKu
        have hux' : relSize P.H (γ t j) (γ t i) < 2 * ‖(γ t j).2 - (γ t i).2‖ := by
          rw [sd_relSize_comm, norm_sub_rev]; exact hux
        obtain ⟨q, hq, h1, h2, h3⟩ := hcell j i hj hi hK hKu' hux' (by rw [norm_sub_rev]; exact hxV)
        exact ⟨q, hq, h2, h1, h3⟩
    refine ⟨q, hq, ?_⟩
    have hsh : sh7E ζ P A entry γ tf t V q i j =
        2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) := by
      unfold sh7E
      rw [if_pos hf, if_pos ⟨⟨ht.1, ht'⟩, hij, hi', hj', by linarith⟩]
    rw [hsh]
    exact hbd
  · -- second family: `L⁵ V > R₁`
    have hLpos : 0 < logScale N ^ 5 := pow_pos (by linarith [st_logScale_one hN2]) 5
    have hVL : P.R1 N / logScale N ^ 5 < V := by
      rw [div_lt_iff₀ hLpos]
      linarith [not_le.1 hf, mul_comm V (logScale N ^ 5)]
    have ha : ((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V ≤ t :=
      (le_div_iff₀ hHVpos).1 (Nat.floor_le (div_nonneg ht.1 hHVpos.le))
    have hta : t ≤ ((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V + P.HV N V := by
      have h := (div_lt_iff₀ hHVpos).1 (Nat.lt_floor_add_one (t / P.HV N V))
      have e2 : (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) + 1) * P.HV N V =
          ((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V + P.HV N V := by ring
      linarith [h, e2]
    obtain ⟨q, hq, hi', hj', ht'⟩ : ∃ q ∈ st_ctr V M, i ∈ near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V)
        t (10 * V) q (γ t) ∧ j ∈ near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t) ∧
        t ≤ st_T2 P A entry γ tf V ⌊t / P.HV N V⌋₊ q := by
      have hcell : ∀ e o : Fin N, e ∈ A → o ∈ A → level P A entry γ t (mark P.H 0 t (γ t e)) ≤ R →
          ‖(γ t e).1 - (γ t o).1‖ < P.H * P.Wr / 2 →
          ‖(γ t e).2 - (γ t o).2‖ ≤ V → ∃ q ∈ st_ctr V M,
            e ∈ near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t) ∧
            o ∈ near A (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (10 * V) q (γ t) ∧
            t ≤ st_T2 P A entry γ tf V ⌊t / P.HV N V⌋₊ q :=
        fun e o he ho h1 h2 h3 => sh_cell2 P N hN hA A entry γ tf R M t h0 ht hR' hR15 e o he ho
          ⌊t / P.HV N V⌋₊ V hVS hVW hVL hWrR1 ha hta h1 h2 (hM2 e he V hV0 hVR0) h3
      rcases le_total (level P A entry γ t (mark P.H 0 t (γ t i)))
          (level P A entry γ t (mark P.H 0 t (γ t j))) with hle | hle
      · unfold pairLevel at hK
        rw [min_eq_left hle] at hK
        exact hcell i j hi hj hK hd hxV
      · unfold pairLevel at hK
        rw [min_eq_right hle] at hK
        obtain ⟨q, hq, h1, h2, h3⟩ := hcell j i hj hi hK (by rw [norm_sub_rev]; exact hd)
          (by rw [norm_sub_rev]; exact hxV)
        exact ⟨q, hq, h2, h1, h3⟩
    refine ⟨q, hq, ?_⟩
    have hsh : sh7E ζ P A entry γ tf t V q i j =
        2 / (V * P.Wr) * (pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) := by
      unfold sh7E
      rw [if_neg hf, if_pos ⟨⟨ha, ht'⟩, hij, hi', hj', by linarith⟩]
    rw [hsh]
    exact hbd

/-- **Pointwise cover of part (c)**: the integrand of `shCpart` at `t` is bounded by the sum of the family
integrands `shFam` over the sizes `V ∈ ss_sizes P N (2 R₀)` and the centres `q`. -/
lemma sh7_cover (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ}
    (hA : P.Admissible N c C₁ m) (hc : 0 ≤ c) (hν : 0 ≤ P.ν) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R M t : ℝ) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (ht : t ∈ Icc 0 tf)
    (hR15 : logScale N ^ 15 * R ≤ P.R1 N)
    (hM1 : ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.Rmax N ≤ M)
    (hM2 : ∀ e ∈ A, ∀ V : ℝ, 0 < V → V ≤ 2 * P.R0 N →
      ‖mark (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (γ t e)‖ + V ≤ M) :
    ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧
        ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧ ‖(γ t i).2 - (γ t j).2‖ < P.R0 N),
      pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j ≤
    ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∑ q ∈ st_ctr V M, shFam ζ P A entry γ tf t V q := by
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hN2 : 2 ≤ N := by omega
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have hR1 : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have hnear : ∀ (H' a ρ : ℝ) (q : Phase), near A H' a t ρ q (γ t) ⊆ A := fun H' a ρ q => by
    unfold near
    exact Finset.filter_subset _ _
  have hHV : ∀ V : ℝ, 0 < V → 0 < P.HV N V := fun V hV => by
    unfold Params.HV
    exact mul_pos hH (lt_min one_pos (div_pos hR1 hV))
  calc _ ≤ ∑ i ∈ A, ∑ j ∈ A, ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∑ q ∈ st_ctr V M,
          sh7E ζ P A entry γ tf t V q i j := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine le_trans (Finset.sum_le_sum fun j hj => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_)
        · rw [Finset.mem_filter] at hj
          obtain ⟨hjA, hlt, hK, hKu, hnf, hx⟩ := hj
          obtain ⟨V, hV, q, hq, hbd⟩ := sh7_pair ζ hζ P N hN hA hc hν A entry γ tf R M t h0 htf ht hR15 hM1 hM2
            i j hi hjA hlt (not_le.1 hnf) hK hKu hx
          have hVpos := sh7_size_pos P N hWr hV
          exact hbd.trans (le_trans
            (Finset.single_le_sum (f := fun q => sh7E ζ P A entry γ tf t V q i j)
              (fun q _ => sh7E_nonneg ζ P A entry γ tf t V q i j hWr hVpos.le) hq)
            (Finset.single_le_sum (f := fun V => ∑ q ∈ st_ctr V M, sh7E ζ P A entry γ tf t V q i j)
              (fun V hV' => Finset.sum_nonneg fun q _ =>
                sh7E_nonneg ζ P A entry γ tf t V q i j hWr (sh7_size_pos P N hWr hV').le) hV))
        · exact Finset.sum_nonneg fun V hV => Finset.sum_nonneg fun q _ =>
            sh7E_nonneg ζ P A entry γ tf t V q i j hWr (sh7_size_pos P N hWr hV).le
    _ = ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∑ q ∈ st_ctr V M, ∑ i ∈ A, ∑ j ∈ A,
          sh7E ζ P A entry γ tf t V q i j :=
        sd_swap A _ (fun V => st_ctr V M) (fun i j V q => sh7E ζ P A entry γ tf t V q i j)
    _ ≤ ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∑ q ∈ st_ctr V M, shFam ζ P A entry γ tf t V q :=
        Finset.sum_le_sum fun V hV => Finset.sum_le_sum fun q _ => by
          have hVpos := sh7_size_pos P N hWr hV
          exact sh7_fam ζ P A entry γ tf t V q ht.1 ht.2 (hHV V hVpos) hWr hVpos.le
            (fun _ => hnear _ _ _ _) (fun _ => hnear _ _ _ _)

end ChaosF.Proofs
