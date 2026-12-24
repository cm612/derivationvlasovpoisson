module

public import ChaosF.Section3.Proofs.EncGeom

/-! # Part F, Section 3: the free labels stay near their reference marks (FILE MkFree, prefix `mk_`)

`mk_free`: a label `j ∉ O` with `u ≤ entry j` has its mark within `Wr/100` of its reference mark at the launch scale (`ec_free`), and on a
slab `[a, a + H_V]` the transported marks differ by at most `V` (the second family, from the same estimate). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Powers of `N` absorb constants (`N^δ ≥ K` for large `N`). -/
lemma mkf_absorb (K δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ (N : ℝ) ^ δ := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

/-- For large `N` the horizon `2 H` lies in the padded window `D.tf < pad`. -/
lemma mk_pad (pad : ℝ) (hpad : 0 < pad) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 2 * sc eH N < pad := by
  obtain ⟨N₀, hN₀⟩ := mkf_absorb (3 / pad) (-eH) (by unfold eH eta; norm_num)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht := hN₀ N hN
  have hs : sc eH N * (N : ℝ) ^ (-eH) = 1 := by
    unfold sc
    rw [← Real.rpow_add hx]; simp
  have hsp : 0 < sc eH N := Real.rpow_pos_of_pos hx _
  have h1 : 3 ≤ (N : ℝ) ^ (-eH) * pad := (div_le_iff₀ hpad).mp ht
  nlinarith [mul_le_mul_of_nonneg_left h1 hsp.le]

/-- The point estimate of the free labels (`ec_free`): the mark of `j` stays within `Wr/100` of its reference mark at the launch scale. -/
lemma mk_free (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {C c : ℝ} {m : ℕ}
    (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (hj : u ≤ H.entry D j) :
    ‖Sparse.mark (sc eH N) 0 u (D.γ u j) - Sparse.mark (sc eH N) 0 0 (D.γ 0 j)‖ ≤ sc eWr N / 100 :=
  ec_free D H hD hpad hC hRB hN hN0 j hu hj

/-- The difference of two transported marks on a slab: the position part is `W + a (v - v₀)`. -/
lemma mk_mark_slab (H a u : ℝ) (z z0 : Phase) :
    Sparse.mark H a u z - Sparse.mark H a 0 z0 =
      (H⁻¹ • (z.1 - u • z.2 - z0.1 + a • (z.2 - z0.2)), z.2 - z0.2) := by
  refine Prod.ext ?_ ?_
  · simp only [Sparse.mark, Prod.fst_sub]
    rw [← smul_sub]
    congr 1
    module
  · simp [Sparse.mark]

/-- **The free labels on a slab**: for a label `j ∉ O` with `u ≤ entry j` on the slab `[a, a + H_V]`, the transported marks differ by at most `V`
(`V > R₁/L⁵`, `H_V = H min(1, R₁/V)`, numerically `3 Wr/100 ≤ R₁/L⁵` and `3 Wr/100 ≤ R₁`). -/
lemma mk_free_slab (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {C c : ℝ} {m : ℕ}
    (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (hj : u ≤ H.entry D j) {a R1 V HV : ℝ} (hHV : HV = sc eH N * min 1 (R1 / V)) (ha : 0 ≤ a) (hau : a ≤ u)
    (hu2 : u ≤ a + HV) (hR1pos : 0 < R1) (hL : 0 < logScale N) (hV : R1 / logScale N ^ 5 < V)
    (hR1 : 3 * sc eWr N / 100 ≤ R1) (hR1' : 3 * sc eWr N / 100 ≤ R1 / logScale N ^ 5) :
    ‖Sparse.mark HV a u (D.γ u j) - Sparse.mark HV a 0 (D.γ 0 j)‖ ≤ V := by
  have hHs : 0 < sc eH N := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hL5 : 0 < logScale N ^ 5 := pow_pos hL 5
  have hVpos : 0 < V := lt_trans (div_pos hR1pos hL5) hV
  have hec := ec_free D H hD hpad hC hRB hN hN0 j hu hj
  rw [ec_mark_sub] at hec
  have hΔ : ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ sc eWr N / 100 := (norm_snd_le _).trans hec
  have hW : ‖(D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1‖ ≤ sc eH N * (sc eWr N / 100) := by
    have h := (norm_fst_le _).trans hec
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHs.le), inv_mul_le_iff₀ hHs] at h
    exact h
  have hsl := mk_mark_slab HV a u (D.γ u j) (D.γ 0 j)
  rw [hsl]
  have ha2 : a ≤ 2 * sc eH N := hau.trans (hu.2.trans hD.range.2)
  have hHVpos : 0 < HV := by
    rw [hHV]
    exact mul_pos hHs (lt_min one_pos (div_pos hR1pos hVpos))
  have hP : ‖(D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1 + a • ((D.γ u j).2 - (D.γ 0 j).2)‖
      ≤ sc eH N * (sc eWr N / 100) + a * (sc eWr N / 100) := by
    refine (norm_add_le _ _).trans (add_le_add hW ?_)
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hΔ ha
  have hVne : V ≠ 0 := hVpos.ne'
  have key : 3 * sc eH N * (sc eWr N / 100) ≤ HV * V := by
    rcases le_total V R1 with h | h
    · have h3 : 3 * sc eWr N / 100 ≤ V := hR1'.trans hV.le
      have hm : min 1 (R1 / V) = 1 := min_eq_left ((le_div_iff₀ hVpos).2 (by linarith))
      rw [hHV, hm, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left h3 hHs.le]
    · have hm : min 1 (R1 / V) = R1 / V := min_eq_right (div_le_one_of_le₀ h hVpos.le)
      rw [hHV, hm]
      have e : sc eH N * (R1 / V) * V = sc eH N * R1 := by field_simp
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hR1 hHs.le]
  have hfirst' : ‖HV⁻¹ • ((D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1 + a • ((D.γ u j).2 - (D.γ 0 j).2))‖ ≤ V := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHVpos.le), inv_mul_le_iff₀ hHVpos]
    have hWr100 : (0 : ℝ) ≤ sc eWr N / 100 := div_nonneg hWr.le (by norm_num)
    calc _ ≤ sc eH N * (sc eWr N / 100) + a * (sc eWr N / 100) := hP
      _ ≤ 3 * sc eH N * (sc eWr N / 100) := by nlinarith [mul_le_mul_of_nonneg_right ha2 hWr100]
      _ ≤ HV * V := key
  have hsnd : ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ V := by
    have h3 : 3 * sc eWr N / 100 ≤ V := hR1'.trans hV.le
    have h4 : sc eWr N / 100 ≤ V := by linarith [div_nonneg hWr.le (by norm_num : (0:ℝ) ≤ 100)]
    exact hΔ.trans h4
  rw [Prod.norm_def]
  exact max_le hfirst' hsnd

end Proofs

end ChaosF
