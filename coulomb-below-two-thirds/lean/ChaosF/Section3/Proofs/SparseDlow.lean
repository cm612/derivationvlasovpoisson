module

public import ChaosF.Section3.Proofs.SparseSum6

/-! # Part F, Section 3: the part `u ≤ K` of the sparse sum (`sd_low`, first half)

Geometry of one pair with `u_ij ≤ K_ij`: the mark difference is at most `3 u`, so the pair lies in one cell
`(V, q)` of the first family with `K ≤ V ≤ 2K` (`sd_cell`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma sd_relSize_comm {H : ℝ} (z z' : Phase) : relSize H z z' = relSize H z' z := by
  unfold relSize
  rw [norm_sub_rev z.2, norm_sub_rev z.1]

/-- The transported marks of two labels at time `t ∈ [0, 2H]` differ by at most `3 u`. -/
lemma sd_mark_diff {H : ℝ} (hH : 0 < H) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 * H) (z z' : Phase) :
    ‖mark H 0 t z - mark H 0 t z'‖ ≤ 3 * relSize H z z' := by
  have ha : 0 ≤ ‖z.1 - z'.1‖ / H := by positivity
  have hb : 0 ≤ ‖z.2 - z'.2‖ := norm_nonneg _
  have hrel : relSize H z z' = ‖z.2 - z'.2‖ + ‖z.1 - z'.1‖ / H := rfl
  have hX : (z.1 - t • z.2) - (z'.1 - t • z'.2) = (z.1 - z'.1) - t • (z.2 - z'.2) := by
    rw [smul_sub]; abel
  have hpos : (0 : ℝ) < H⁻¹ := inv_pos.2 hH
  unfold mark
  rw [Prod.norm_def]
  apply max_le
  · simp only [Prod.fst_sub, sub_zero]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hpos.le, hX]
    have h1 := norm_sub_le (z.1 - z'.1) (t • (z.2 - z'.2))
    rw [norm_smul, Real.norm_of_nonneg ht0] at h1
    have h2 : H⁻¹ * (t * ‖z.2 - z'.2‖) ≤ 2 * ‖z.2 - z'.2‖ := by
      have : H⁻¹ * t ≤ 2 := by
        rw [inv_mul_le_iff₀ hH]; linarith
      nlinarith [norm_nonneg (z.2 - z'.2)]
    have h3 : H⁻¹ * ‖z.1 - z'.1‖ = ‖z.1 - z'.1‖ / H := by rw [inv_mul_eq_div]
    have h4 : H⁻¹ * ‖(z.1 - z'.1) - t • (z.2 - z'.2)‖ ≤ H⁻¹ * (‖z.1 - z'.1‖ + t * ‖z.2 - z'.2‖) :=
      mul_le_mul_of_nonneg_left h1 hpos.le
    nlinarith
  · simp only [Prod.snd_sub]
    linarith [sd_relSize_comm (H := H) z z']

/-- The pair level of the smaller-level endpoint `e` is bounded below by `W_r` (`sl_ge`). -/
lemma sd_R1_le_Rmax (P : Params) (N : ℕ) (hN : 1 ≤ (N : ℝ)) (hW : 0 < P.W) (c : ℝ) (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (h : (N : ℝ) ^ (2 * P.ν) * P.W ≤ (N : ℝ) ^ (-c) * P.R0 N) : P.R1 N ≤ P.Rmax N := by
  have h1 := Rmax_ge P c (by linarith) hW h
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * P.ν + c) := Real.one_le_rpow hN (by linarith)
  have hR : 0 ≤ P.R1 N := by unfold Params.R1; positivity
  nlinarith

/-- One cell for a pair whose smaller-level endpoint is `e`: a size `V` with `K ≤ V ≤ 2K`, a centre `q`
with `e, o` in the `10V`-neighbourhood, and `t ≤ T₁(V, q)`. -/
lemma sd_cell_aux (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (hν : 0 ≤ P.ν) (hc : 0 ≤ c)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf R M : ℝ) (t : ℝ)
    (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (ht : t ∈ Icc 0 tf) (e o : Fin N) (he : e ∈ A) (ho : o ∈ A)
    (hle : level P A entry γ t (mark P.H 0 t (γ t e)) ≤ level P A entry γ t (mark P.H 0 t (γ t o)))
    (hKR : level P A entry γ t (mark P.H 0 t (γ t e)) ≤ R) (hR1 : R ≤ P.R1 N)
    (hu : relSize P.H (γ t e) (γ t o) ≤ level P A entry γ t (mark P.H 0 t (γ t e)))
    (hM : ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ M) :
    ∃ V : ℝ, P.IsSize N V ∧ level P A entry γ t (mark P.H 0 t (γ t e)) ≤ V ∧
      V ≤ 2 * level P A entry γ t (mark P.H 0 t (γ t e)) ∧
      ∃ q ∈ st_ctr V M, e ∈ near A P.H 0 t (10 * V) q (γ t) ∧ o ∈ near A P.H 0 t (10 * V) q (γ t) ∧
        t ≤ st_T1 P A entry γ tf V q := by
  obtain ⟨hN2, hL⟩ : 2 ≤ N ∧ (3 : ℝ) ≤ logScale N ^ 2 := ⟨by omega, ss_L2 hN⟩
  obtain ⟨-, -, -, hH, hWr, hW⟩ := hA.pos
  have hR : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have hR1max : P.R1 N ≤ P.Rmax N :=
    sd_R1_le_Rmax P N (by exact_mod_cast (by omega : 1 ≤ N)) hW c hc hν hA.W_R0
  set z := mark P.H 0 t (γ t e) with hz
  set K := level P A entry γ t z with hK
  have hKlow : P.Wr ≤ K := sl_ge P A entry γ t z hWr hH hR
  have hKRmax : K ≤ P.Rmax N := le_trans hKR (le_trans hR1 hR1max)
  obtain ⟨V, hVs, hKV, hV2K⟩ := sp_size_exists P N hWr hKlow hKRmax
  have hV0 : 0 < V := lt_of_lt_of_le (lt_of_lt_of_le hWr hKlow) hKV
  obtain ⟨q, hql, hqz⟩ := sp_nearest hV0 z
  have hlev := sl_lip P A entry γ c C₁ m hA hN2 hL t (by linarith [ht.2]) z q
  have hlevq : level P A entry γ t q ≤ logScale N ^ 2 * V := by
    have h1 := (abs_le.1 hlev).1
    have h2 : ‖z - q‖ / 1000 ≤ V / 1000 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); exact hqz
    have h3 : 3 * V ≤ logScale N ^ 2 * V := by nlinarith
    linarith
  have hMq : ‖q‖ ≤ M := by
    have h1 := norm_sub_norm_le q z
    rw [norm_sub_rev] at h1
    have h2 : ‖z - q‖ ≤ V := hqz
    have h3 : V ≤ 2 * R := by linarith
    linarith
  have hzq : ‖z - q‖ ≤ 10 * V := by linarith [hqz]
  have hdo : ‖mark P.H 0 t (γ t o) - z‖ ≤ 3 * relSize P.H (γ t e) (γ t o) := by
    rw [norm_sub_rev, hz]
    exact sd_mark_diff hH ht.1 (by linarith [ht.2, htf]) (γ t e) (γ t o)
  have hoq : ‖mark P.H 0 t (γ t o) - q‖ ≤ 10 * V := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (mark P.H 0 t (γ t o)) z q
    have h2 : 3 * relSize P.H (γ t e) (γ t o) ≤ 3 * K := by linarith
    linarith [hqz]
  refine ⟨V, hVs, hKV, hV2K.le, q, (st_mem hV0 q).2 ⟨hql, hMq⟩,
    (sci_mem A P.H 0 t (10 * V) q (γ t) e).2 ⟨he, hzq⟩,
    (sci_mem A P.H 0 t (10 * V) q (γ t) o).2 ⟨ho, hoq⟩,
    st_T1_ge P A entry γ tf V q h0 ht hlevq⟩

/-- **`sd_cell`**: a pair `i, j ∈ A` at time `t` with `K_ij ≤ R` and `u_ij ≤ K_ij` lies in one first-family cell. -/
lemma sd_cell (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (hν : 0 ≤ P.ν) (hc : 0 ≤ c)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf R M : ℝ) (t : ℝ)
    (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (ht : t ∈ Icc 0 tf) (i j : Fin N) (hi : i ∈ A) (hj : j ∈ A)
    (hK : pairLevel P A entry γ t i j ≤ R) (hR1 : R ≤ P.R1 N)
    (hu : relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j)
    (hM : ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ M) :
    ∃ V : ℝ, P.IsSize N V ∧ pairLevel P A entry γ t i j ≤ V ∧ V ≤ 2 * pairLevel P A entry γ t i j ∧
      ∃ q ∈ st_ctr V M, i ∈ near A P.H 0 t (10 * V) q (γ t) ∧ j ∈ near A P.H 0 t (10 * V) q (γ t) ∧
        t ≤ st_T1 P A entry γ tf V q := by
  unfold pairLevel at hK hu ⊢
  rcases le_total (level P A entry γ t (mark P.H 0 t (γ t i)))
      (level P A entry γ t (mark P.H 0 t (γ t j))) with hle | hle
  · rw [min_eq_left hle] at hK hu ⊢
    obtain ⟨V, h1, h2, h3, q, hq, hi', hj', ht'⟩ := sd_cell_aux P N hN hA hν hc A entry γ tf R M t h0 htf ht
      i j hi hj hle hK hR1 hu (hM i hi)
    exact ⟨V, h1, h2, h3, q, hq, hi', hj', ht'⟩
  · rw [min_eq_right hle] at hK hu ⊢
    obtain ⟨V, h1, h2, h3, q, hq, hj', hi', ht'⟩ := sd_cell_aux P N hN hA hν hc A entry γ tf R M t h0 htf ht
      j i hj hi hle hK hR1 (by rw [sd_relSize_comm]; exact hu) (hM j hj)
    exact ⟨V, h1, h2, h3, q, hq, hi', hj', ht'⟩

/-- Sums over pairs of a finite set, written as sums over `A` with indicators. -/
lemma sd_conv {N : ℕ} (A S : Finset (Fin N)) (hS : S ⊆ A) (f : Fin N → Fin N → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ i ∈ S ∧ j ∈ S then f i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), f i j := by
  have h1 : ∀ i ∈ A, (∑ j ∈ A, if i < j ∧ i ∈ S ∧ j ∈ S then f i j else 0) =
      if i ∈ S then ∑ j ∈ S.filter (fun j => i < j), f i j else 0 := by
    intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi, Finset.sum_filter, ← Finset.sum_subset hS (f := fun j => if i < j ∧ i ∈ S ∧ j ∈ S then f i j else 0)]
      · exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]
      · intro x _ hx; simp [hx]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]

/-- The first-family cell integrand, `w`-part: the pairs of the `10V`-neighbourhood of `q` (as in `st_line1`). -/
noncomputable def sdW (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (V : ℝ) (q : Phase) (t : ℝ) : ℝ :=
  ∑ i ∈ near A P.H 0 t (10 * V) q (γ t), ∑ j ∈ (near A P.H 0 t (10 * V) q (γ t)).filter (fun j => i < j),
    pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖

/-- The first-family cell integrand, `r/H`-part. -/
noncomputable def sdX (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (V : ℝ) (q : Phase) (t : ℝ) : ℝ :=
  ∑ i ∈ near A P.H 0 t (10 * V) q (γ t), ∑ j ∈ (near A P.H 0 t (10 * V) q (γ t)).filter (fun j => i < j),
    pairF ζ P.ε (γ t) i j * (‖(γ t i).1 - (γ t j).1‖ / P.H)

/-- The cell sum: `F u` of the pairs of the cell (the same integrand as `sdW + sdX`, before the factor `4/V²`). -/
lemma sd_cellsum (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (V : ℝ) (q : Phase) (t : ℝ) (hS : near A P.H 0 t (10 * V) q (γ t) ⊆ A) :
    sdW ζ P A entry γ V q t + sdX ζ P A entry γ V q t =
      ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ i ∈ near A P.H 0 t (10 * V) q (γ t) ∧ j ∈ near A P.H 0 t (10 * V) q (γ t)
        then pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) else 0) := by
  rw [sd_conv A _ hS, sdW, sdX, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold relSize
  ring

/-- The pointwise cover of the `u ≤ K` part by first-family cells, `4/V² (sdW + sdX)`. -/
noncomputable def sdCellTerm (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf : ℝ) (V : ℝ) (q : Phase) (t : ℝ) : ℝ :=
  if t < st_T1 P A entry γ tf V q then 4 / V ^ 2 * (sdW ζ P A entry γ V q t + sdX ζ P A entry γ V q t) else 0

/-- The part `u ≤ K` of the sparse sum at radius `R`, the integral of its integrand over `[0, t_f]`. -/
noncomputable def sdLow (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
      relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j),
    pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / pairLevel P A entry γ t i j ^ 2

lemma sd_pairF_nonneg (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (i j : Fin N) : 0 ≤ pairF ζ ε Z i j :=
  mul_nonneg (st_charge_nonneg N) (norm_nonneg _)

/-- The summand of one cell at one pair (with the cut `t < T₁`), before summing over the pairs. -/
noncomputable def sdE (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t : ℝ) (V : ℝ) (q : Phase) (i j : Fin N) : ℝ :=
  if t < st_T1 P A entry γ tf V q then 4 / V ^ 2 * (if i < j ∧ i ∈ near A P.H 0 t (10 * V) q (γ t) ∧
      j ∈ near A P.H 0 t (10 * V) q (γ t) then pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) else 0)
  else 0

lemma sdE_nonneg (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t : ℝ) (V : ℝ) (q : Phase) (i j : Fin N) (hH : 0 < P.H) :
    0 ≤ sdE ζ P A entry γ tf t V q i j := by
  unfold sdE
  by_cases h1 : t < st_T1 P A entry γ tf V q
  · rw [if_pos h1]
    by_cases h2 : i < j ∧ i ∈ near A P.H 0 t (10 * V) q (γ t) ∧ j ∈ near A P.H 0 t (10 * V) q (γ t)
    · rw [if_pos h2]
      exact mul_nonneg (by positivity)
        (mul_nonneg (sd_pairF_nonneg ζ _ _ _ _) (sm_relSize_nonneg hH _ _))
    · simp [h2]
  · simp [h1]

lemma sdE_sum (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf t : ℝ) (V : ℝ) (q : Phase) :
    ∑ i ∈ A, ∑ j ∈ A, sdE ζ P A entry γ tf t V q i j = sdCellTerm ζ P A entry γ tf V q t := by
  unfold sdE sdCellTerm
  by_cases hT : t < st_T1 P A entry γ tf V q
  · simp only [hT, if_true]
    rw [sd_cellsum ζ P A entry γ V q t (Finset.filter_subset _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  · simp [hT]

/-- Swap of the pair sums with the cell sums. -/
lemma sd_swap {N : ℕ} (A : Finset (Fin N)) (S : Finset ℝ) (Q : ℝ → Finset Phase) (f : Fin N → Fin N → ℝ → Phase → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, ∑ V ∈ S, ∑ q ∈ Q V, f i j V q = ∑ V ∈ S, ∑ q ∈ Q V, ∑ i ∈ A, ∑ j ∈ A, f i j V q := by
  calc ∑ i ∈ A, ∑ j ∈ A, ∑ V ∈ S, ∑ q ∈ Q V, f i j V q
      = ∑ i ∈ A, ∑ V ∈ S, ∑ j ∈ A, ∑ q ∈ Q V, f i j V q :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ V ∈ S, ∑ i ∈ A, ∑ j ∈ A, ∑ q ∈ Q V, f i j V q := Finset.sum_comm
    _ = ∑ V ∈ S, ∑ i ∈ A, ∑ q ∈ Q V, ∑ j ∈ A, f i j V q :=
        Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ V ∈ S, ∑ q ∈ Q V, ∑ i ∈ A, ∑ j ∈ A, f i j V q :=
        Finset.sum_congr rfl fun V _ => Finset.sum_comm

/-- One pair `i < j` with `K_ij ≤ R`, `u_ij ≤ K_ij`: its term is at most its cell summands. -/
lemma sd_pair (ζ : ℝ → ℝ) (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (hν : 0 ≤ P.ν) (hc : 0 ≤ c) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R M t : ℝ) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (ht : t ∈ Icc 0 tf) (hR1 : R ≤ P.R1 N)
    (hM : ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ M)
    (hT : ∀ V ∈ ss_sizes P N (2 * R), ∀ q ∈ st_ctr V M, t ≠ st_T1 P A entry γ tf V q)
    (i j : Fin N) (hi : i ∈ A) (hj : j ∈ A) (hij : i < j)
    (hK : pairLevel P A entry γ t i j ≤ R) (hu : relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j) :
    pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / pairLevel P A entry γ t i j ^ 2 ≤
      ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M, sdE ζ P A entry γ tf t V q i j := by
  have hN2 : 2 ≤ N := by omega
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have hR : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  obtain ⟨V0, hV0, hKV, hV2, q0, hq0, hi0, hj0, ht0⟩ :=
    sd_cell P N hN hA hν hc A entry γ tf R M t h0 htf ht i j hi hj hK hR1 hu hM
  have hK0 : P.Wr ≤ pairLevel P A entry γ t i j := by
    unfold pairLevel
    exact le_min (sl_ge P A entry γ t _ hWr hH hR) (sl_ge P A entry γ t _ hWr hH hR)
  have hVpos : 0 < V0 := lt_of_lt_of_le (lt_of_lt_of_le hWr hK0) hKV
  have hV0S : V0 ∈ ss_sizes P N (2 * R) := (ss_mem P N _ V0 hWr).2 ⟨hV0, by linarith⟩
  have hT0 : t < st_T1 P A entry γ tf V0 q0 := lt_of_le_of_ne ht0 (hT V0 hV0S q0 hq0)
  have hE : sdE ζ P A entry γ tf t V0 q0 i j = 4 / V0 ^ 2 * (pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j)) := by
    unfold sdE
    rw [if_pos hT0, if_pos ⟨hij, hi0, hj0⟩]
  set K := pairLevel P A entry γ t i j with hKdef
  have hKpos : 0 < K := lt_of_lt_of_le hWr hK0
  have hFr : 0 ≤ pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) :=
    mul_nonneg (sd_pairF_nonneg ζ _ _ _ _) (sm_relSize_nonneg hH _ _)
  have hbd : pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / K ^ 2 ≤
      4 / V0 ^ 2 * (pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j)) := by
    have hV2pos : 0 < V0 ^ 2 := by positivity
    have h4 : 1 ≤ 4 / V0 ^ 2 * K ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hV2pos]
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsingle : sdE ζ P A entry γ tf t V0 q0 i j ≤
      ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M, sdE ζ P A entry γ tf t V q i j :=
    le_trans (Finset.single_le_sum (fun q _ => sdE_nonneg ζ P A entry γ tf t V0 q i j hH) hq0)
      (Finset.single_le_sum (f := fun V => ∑ q ∈ st_ctr V M, sdE ζ P A entry γ tf t V q i j)
        (fun V _ => Finset.sum_nonneg fun q _ => sdE_nonneg ζ P A entry γ tf t V q i j hH) hV0S)
  rw [hE] at hsingle
  exact le_trans hbd hsingle

/-- **`sd_pt`**: pointwise in `t`, the part `u ≤ K` of the integrand is covered by the cell summands. -/
lemma sd_pt (ζ : ℝ → ℝ) (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (hν : 0 ≤ P.ν) (hc : 0 ≤ c) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R M t : ℝ) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (ht : t ∈ Icc 0 tf) (hR1 : R ≤ P.R1 N)
    (hM : ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ M)
    (hT : ∀ V ∈ ss_sizes P N (2 * R), ∀ q ∈ st_ctr V M, t ≠ st_T1 P A entry γ tf V q) :
    ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j),
      pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / pairLevel P A entry γ t i j ^ 2 ≤
    ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M, sdCellTerm ζ P A entry γ tf V q t := by
  have hH : 0 < P.H := hA.pos.2.2.2.1
  calc _ ≤ ∑ i ∈ A, ∑ j ∈ A, ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M, sdE ζ P A entry γ tf t V q i j := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine le_trans (Finset.sum_le_sum fun j hj => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_)
        · rw [Finset.mem_filter] at hj
          exact sd_pair ζ P N hN hA hν hc A entry γ tf R M t h0 htf ht hR1 hM hT i j hi hj.1 hj.2.1
            hj.2.2.1 hj.2.2.2
        · exact Finset.sum_nonneg fun V _ => Finset.sum_nonneg fun q _ =>
            sdE_nonneg ζ P A entry γ tf t V q i j hH
    _ = ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M, ∑ i ∈ A, ∑ j ∈ A, sdE ζ P A entry γ tf t V q i j :=
        sd_swap A _ (fun V => st_ctr V M) (fun i j V q => sdE ζ P A entry γ tf t V q i j)
    _ = _ := Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun q _ => sdE_sum ζ P A entry γ tf t V q

end ChaosF.Proofs
