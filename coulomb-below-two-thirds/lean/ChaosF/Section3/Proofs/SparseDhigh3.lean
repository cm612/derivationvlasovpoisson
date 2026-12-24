module

public import ChaosF.Section3.Proofs.SparseDhigh2
public import ChaosF.Section3.Proofs.SparseDlow
public import ChaosF.Section3.Proofs.SparseLevel
public import ChaosF.Section3.Proofs.SparseCover

/-! # Part F, Section 3: the high part, third part (part (c): geometry of one pair)

For a pair of part (c), `K < u < 2x` with `x = ‖Δv‖ > W_r/2`, `x ≤ V < 2x`. The centre `q` of the first
family (`sh_cell1`) or of the slab family (`sh_cell2`) is the lattice point nearest to the transported mark
of the smaller-level endpoint; the other endpoint is in its `10V`-neighbourhood. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- A part-(c) pair: `W_r/2 < x` and `u < 2x`, where `u = x + d/H`, `d < H W_r/2`, `W_r ≤ K < u`. -/
lemma sh_c_bounds {H Wr d x K u : ℝ} (hH : 0 < H) (hd : d < H * Wr / 2) (hu : u = x + d / H)
    (hK : Wr ≤ K) (hKu : K < u) : Wr / 2 < x ∧ u < 2 * x := by
  have h1 : d / H < Wr / 2 := by
    rw [div_lt_iff₀ hH, show Wr / 2 * H = H * Wr / 2 by ring]
    exact hd
  subst hu
  constructor <;> linarith

/-- A size `V` with `x ≤ V < 2x`, for `x` in `(W_r/2, R_0)`. -/
lemma sh_c_size (P : Params) (N : ℕ) (hWr : 0 < P.Wr) (hRm : P.R0 N ≤ P.Rmax N)
    {x : ℝ} (hx : P.Wr / 2 < x) (hxR : x < P.R0 N) :
    ∃ V, P.IsSize N V ∧ x ≤ V ∧ V < 2 * x := by
  by_cases h : P.Wr ≤ x
  · exact sp_size_exists P N hWr h (by linarith)
  · exact ⟨P.Wr, ⟨0, by simp, Or.inl rfl⟩, by linarith [not_le.1 h], by linarith⟩

/-- `H_V V = H min(V, R₁)`. -/
lemma sh_HV_mul (P : Params) (N : ℕ) {V : ℝ} (hV : 0 < V) :
    P.HV N V * V = P.H * min V (P.R1 N) := by
  unfold Params.HV
  rcases le_total (P.R1 N) V with h | h
  · rw [min_eq_right (div_le_one_of_le₀ h hV.le), min_eq_right h]
    field_simp
  · rw [min_eq_left ((one_le_div hV).2 h), min_eq_left h]
    ring

/-- The first-family cell of a part-(c) pair with `L⁵ V ≤ R₁`: a centre `q` with both endpoints in the
`10V`-neighbourhood and `t ≤ T₁(V, q)`. -/
lemma sh_cell1 (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf R M : ℝ) (t : ℝ)
    (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (ht : t ∈ Icc 0 tf) (e o : Fin N) (he : e ∈ A) (ho : o ∈ A)
    (hKR : level P A entry γ t (mark P.H 0 t (γ t e)) ≤ R)
    (hKu : level P A entry γ t (mark P.H 0 t (γ t e)) < relSize P.H (γ t e) (γ t o))
    (hu2 : relSize P.H (γ t e) (γ t o) < 2 * ‖(γ t e).2 - (γ t o).2‖)
    (hM : ‖mark P.H 0 t (γ t e)‖ + 2 * P.Rmax N ≤ M) (V : ℝ) (hVs : P.IsSize N V)
    (hxV : ‖(γ t e).2 - (γ t o).2‖ ≤ V) (hVR : V ≤ 2 * P.Rmax N) :
    ∃ q ∈ st_ctr V M, e ∈ near A P.H 0 t (10 * V) q (γ t) ∧ o ∈ near A P.H 0 t (10 * V) q (γ t) ∧
      t ≤ st_T1 P A entry γ tf V q := by
  obtain ⟨hN2, hL⟩ : 2 ≤ N ∧ (3 : ℝ) ≤ logScale N ^ 2 := ⟨by omega, ss_L2 hN⟩
  obtain ⟨-, -, -, hH, hWr, hW⟩ := hA.pos
  have hV0 : 0 < V := by
    obtain ⟨l, hl, -⟩ := hVs
    rw [hl]
    exact mul_pos (by positivity) hWr
  obtain ⟨q, hql, hqz⟩ := sp_nearest hV0 (mark P.H 0 t (γ t e))
  have hlev := sl_lip P A entry γ c C₁ m hA hN2 hL t (by linarith [ht.2]) (mark P.H 0 t (γ t e)) q
  have hK2 : level P A entry γ t (mark P.H 0 t (γ t e)) < 2 * V := by linarith
  have hlevq : level P A entry γ t q ≤ logScale N ^ 2 * V := by
    have h1 := (abs_le.1 hlev).1
    have h3 : 3 * V ≤ logScale N ^ 2 * V := mul_le_mul_of_nonneg_right hL hV0.le
    linarith
  have hMq : ‖q‖ ≤ M := by
    have h1 : ‖q‖ ≤ ‖mark P.H 0 t (γ t e)‖ + ‖mark P.H 0 t (γ t e) - q‖ := by
      have := norm_sub_le (mark P.H 0 t (γ t e)) (mark P.H 0 t (γ t e) - q)
      simpa using this
    linarith
  have hdo : ‖mark P.H 0 t (γ t o) - mark P.H 0 t (γ t e)‖ ≤ 3 * relSize P.H (γ t e) (γ t o) := by
    have h := sd_mark_diff hH ht.1 (by linarith [ht.2]) (γ t o) (γ t e)
    rw [sd_relSize_comm] at h
    exact h
  have hoq : ‖mark P.H 0 t (γ t o) - q‖ ≤ 10 * V := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (mark P.H 0 t (γ t o)) (mark P.H 0 t (γ t e)) q
    linarith
  refine ⟨q, (st_mem hV0 q).2 ⟨hql, hMq⟩,
    (sci_mem A P.H 0 t (10 * V) q (γ t) e).2 ⟨he, by linarith⟩,
    (sci_mem A P.H 0 t (10 * V) q (γ t) o).2 ⟨ho, hoq⟩,
    st_T1_ge P A entry γ tf V q h0 ht hlevq⟩

/-- The second-family cell of a part-(c) pair with `V > R₁/L⁵`, in the slab `[a, a + H_V]`, `a = n H_V`:
a centre `q` nearest to the slab mark of the smaller-level endpoint `e`, with `t ≤ T₂(V, n, q)`.
The level of `e` is at most `R ≤ R₁/L¹⁵`, so the centre is not crowded at `t` (`sl_crowd2`). -/
lemma sh_cell2 (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf R M : ℝ) (t : ℝ)
    (h0 : 0 ≤ tf) (ht : t ∈ Icc 0 tf) (hR0 : 0 ≤ R) (hR15 : logScale N ^ 15 * R ≤ P.R1 N)
    (e o : Fin N) (he : e ∈ A) (ho : o ∈ A) (n : ℕ) (V : ℝ) (hVs : P.IsSize N V)
    (hVW : P.Wr ≤ V) (hVL : P.R1 N / logScale N ^ 5 < V) (hWR1 : P.Wr ≤ P.R1 N)
    (ha : (n : ℝ) * P.HV N V ≤ t) (hta : t ≤ (n : ℝ) * P.HV N V + P.HV N V)
    (hKR : level P A entry γ t (mark P.H 0 t (γ t e)) ≤ R)
    (hd : ‖(γ t e).1 - (γ t o).1‖ < P.H * P.Wr / 2)
    (hMs : ‖mark (P.HV N V) ((n : ℝ) * P.HV N V) t (γ t e)‖ + V ≤ M)
    (hxV : ‖(γ t e).2 - (γ t o).2‖ ≤ V) :
    ∃ q ∈ st_ctr V M, e ∈ near A (P.HV N V) ((n : ℝ) * P.HV N V) t (10 * V) q (γ t) ∧
      o ∈ near A (P.HV N V) ((n : ℝ) * P.HV N V) t (10 * V) q (γ t) ∧
      t ≤ st_T2 P A entry γ tf V n q := by
  obtain ⟨hN2, hL⟩ : 2 ≤ N ∧ (3 : ℝ) ≤ logScale N ^ 2 := ⟨by omega, ss_L2 hN⟩
  obtain ⟨-, -, -, hH, hWr, hW⟩ := hA.pos
  have hR1 : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hV0 : 0 < V := lt_of_lt_of_le hWr hVW
  have hHV : 0 < P.HV N V := by
    unfold Params.HV
    exact mul_pos hH (lt_min one_pos (div_pos hR1 hV0))
  set a : ℝ := (n : ℝ) * P.HV N V with ha_def
  obtain ⟨q, hql, hqz⟩ := sp_nearest hV0 (mark (P.HV N V) a t (γ t e))
  -- the slab mark of `e` is the transported H-mark of `sl_crowd2`
  have hmk : ((P.HV N V)⁻¹ • (P.H • (mark P.H 0 t (γ t e)).1 + a • (mark P.H 0 t (γ t e)).2),
      (mark P.H 0 t (γ t e)).2) = mark (P.HV N V) a t (γ t e) := by
    unfold mark
    refine Prod.ext ?_ rfl
    dsimp only
    congr 1
    rw [smul_inv_smul₀ hH.ne', sub_zero, sub_smul]
    abel
  have hnc : ¬ Crowded2 P A entry γ t V a q := by
    intro hcr
    have h := sl_crowd2 P A entry γ t V a q (mark P.H 0 t (γ t e)) hWr hH hR1 hcr
    rw [hmk] at h
    have hmin : P.Wr ≤ min V (P.R1 N) := le_min hVW hWR1
    have hval : P.HV N V / P.H * V = min V (P.R1 N) := by
      rw [div_mul_eq_mul_div, sh_HV_mul P N hV0]
      field_simp
    have hF : 0 ≤ P.HV N V / P.H := (div_pos hHV hH).le
    have hw : ‖mark (P.HV N V) a t (γ t e) - q‖ / (1000 * logScale N ^ 2) ≤ V / 3000 := by
      have hL2 : 3000 ≤ 1000 * logScale N ^ 2 := by linarith
      have h1 : ‖mark (P.HV N V) a t (γ t e) - q‖ / (1000 * logScale N ^ 2) ≤ V / (1000 * logScale N ^ 2) :=
        div_le_div_of_nonneg_right hqz (by linarith)
      exact h1.trans (div_le_div_of_nonneg_left hV0.le (by norm_num) hL2)
    have hV2 : V / 2 ≤ V - ‖mark (P.HV N V) a t (γ t e) - q‖ / (1000 * logScale N ^ 2) := by
      linarith
    have hprod : P.HV N V / P.H * (V / 2) ≤ P.HV N V / P.H * (V - ‖mark (P.HV N V) a t (γ t e) - q‖ / (1000 * logScale N ^ 2)) :=
      mul_le_mul_of_nonneg_left hV2 hF
    have hhalf : P.HV N V / P.H * (V / 2) = min V (P.R1 N) / 2 := by
      rw [← hval]; ring
    -- level of e is at least min(V, R₁)/2 > 2R
    have hL5 : 0 < logScale N ^ 5 := pow_pos (by linarith) 5
    have hL10 : 2 ≤ logScale N ^ 10 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL 5
      have e10 : ((logScale N ^ 2) ^ 5) = logScale N ^ 10 := by ring
      rw [e10] at h
      norm_num at h
      linarith
    have hR1L : logScale N ^ 15 * R ≤ P.R1 N := hR15
    have h2R_V : 2 * R < V := by
      have hq1 : 2 * R * logScale N ^ 5 ≤ P.R1 N := by
        have e15 : logScale N ^ 15 = logScale N ^ 5 * logScale N ^ 10 := by ring
        rw [e15] at hR1L
        nlinarith [mul_nonneg (mul_nonneg hR0 hL5.le) (sub_nonneg.2 hL10)]
      have hq2 : 2 * R ≤ P.R1 N / logScale N ^ 5 := by
        rw [le_div_iff₀ hL5]; linarith
      linarith
    have h2R_R1 : 2 * R < P.R1 N := by
      rcases hR0.eq_or_lt with h0' | h0'
      · rw [← h0']; linarith
      · have e15 : logScale N ^ 15 = logScale N ^ 5 * logScale N ^ 10 := by ring
        have hq : 2 * R < logScale N ^ 15 * R := by
          have h3 : (2 : ℝ) < logScale N ^ 15 := by
            have : (1 : ℝ) ≤ logScale N ^ 5 := one_le_pow₀ hL1
            nlinarith [mul_le_mul this hL10 (by norm_num) (by linarith)]
          nlinarith
        linarith
    have hmin2 : 2 * R < min V (P.R1 N) := lt_min h2R_V h2R_R1
    linarith
  have hmk2 : ∀ w : Phase, mark (P.HV N V) 0 (t - a) w = mark (P.HV N V) a t w := fun w => by
    simp [mark]
  have hrel : relSize (P.HV N V) (γ t o) (γ t e) ≤ 3 / 2 * V := by
    have hdv : ‖(γ t e).1 - (γ t o).1‖ / P.HV N V ≤ V / 2 := by
      rw [div_le_iff₀ hHV]
      have hmin' := mul_le_mul_of_nonneg_left (le_min hVW hWR1) hH.le
      rw [show V / 2 * P.HV N V = P.HV N V * V / 2 by ring, sh_HV_mul P N hV0]
      linarith
    unfold relSize
    rw [norm_sub_rev (γ t o).2, norm_sub_rev (γ t o).1]
    linarith
  have hdo2 : ‖mark (P.HV N V) a t (γ t o) - mark (P.HV N V) a t (γ t e)‖ ≤
      3 * relSize (P.HV N V) (γ t o) (γ t e) := by
    have h := sd_mark_diff hHV (t := t - a) (by linarith) (by linarith) (γ t o) (γ t e)
    simp only [hmk2] at h
    exact h
  have hoq2 : ‖mark (P.HV N V) a t (γ t o) - q‖ ≤ 10 * V := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (mark (P.HV N V) a t (γ t o))
      (mark (P.HV N V) a t (γ t e)) q
    linarith
  have hMq : ‖q‖ ≤ M := by
    have h1 : ‖q‖ ≤ ‖mark (P.HV N V) a t (γ t e)‖ + ‖mark (P.HV N V) a t (γ t e) - q‖ := by
      have := norm_sub_le (mark (P.HV N V) a t (γ t e)) (mark (P.HV N V) a t (γ t e) - q)
      simpa using this
    linarith
  refine ⟨q, (st_mem hV0 q).2 ⟨hql, hMq⟩, ?_, ?_, ?_⟩
  · exact (sci_mem A (P.HV N V) a t (10 * V) q (γ t) e).2 ⟨he, by linarith⟩
  · exact (sci_mem A (P.HV N V) a t (10 * V) q (γ t) o).2 ⟨ho, hoq2⟩
  · exact le_csSup (st_T2_bdd P A entry γ tf V n q hHV.le) (Or.inr ⟨⟨ha, le_min hta ht.2⟩, hnc⟩)

end ChaosF.Proofs
