module

public import ChaosF.Section9.Proofs.LngAMarkExp
public import ChaosF.Section3.Proofs.GtMarksMain

/-! # The grid of long launch marks

Specialisation of the Section 3 launch-mark argument to the long scales (L10040–10056). -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open S3 S9

/-- The mesh of the sizes. -/
noncomputable def lngA_mk_eps (N l : ℕ) : ℝ := 10000 * logScale N ^ 2 * (2 ^ l * sc xr N)

/-- The grid of centres of size `l`. -/
noncomputable def lngA_mk_grid (N M l : ℕ) : Finset Phase :=
  vc_vgrid (lngA_mk_eps N l) M ×ˢ vc_vgrid (lngA_mk_eps N l) M

/-- The index family. -/
noncomputable def lngA_mk_Gam (C₁ : ℝ) (N : ℕ) : Finset gmk_Idx :=
  ((range (gmk_Lmax C₁ N)) ×ˢ (range (gmk_Nsl C₁ N))).biUnion fun p =>
    (lngA_mk_grid N (gmk_M C₁ N) p.1).image fun g => (p, g)

/-- The card of the family. -/
lemma lngA_mk_Gam_card (C₁ : ℝ) (N : ℕ) :
    (lngA_mk_Gam C₁ N).card ≤ gmk_Lmax C₁ N * gmk_Nsl C₁ N * (2 * gmk_M C₁ N + 1) ^ 6 := by
  unfold lngA_mk_Gam
  refine (Finset.card_biUnion_le).trans ?_
  have h1 : ∀ p ∈ (range (gmk_Lmax C₁ N)) ×ˢ (range (gmk_Nsl C₁ N)),
      ((lngA_mk_grid N (gmk_M C₁ N) p.1).image fun g => (p, g)).card ≤ (2 * gmk_M C₁ N + 1) ^ 6 := by
    intro p _
    refine Finset.card_image_le.trans ?_
    unfold lngA_mk_grid
    rw [Finset.card_product]
    have hc := vc_vgrid_card (lngA_mk_eps N p.1) (gmk_M C₁ N)
    calc (vc_vgrid (lngA_mk_eps N p.1) (gmk_M C₁ N)).card * (vc_vgrid (lngA_mk_eps N p.1) (gmk_M C₁ N)).card
        ≤ (2 * gmk_M C₁ N + 1) ^ 3 * (2 * gmk_M C₁ N + 1) ^ 3 := Nat.mul_le_mul hc hc
      _ = (2 * gmk_M C₁ N + 1) ^ 6 := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, smul_eq_mul]

/-- The numerical bound: `|Γ| + 1 ≤ N^42` for large `N`. -/
lemma lngA_mk_card_le (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
    ((lngA_mk_Gam C₁ N).card : ℝ) + 1 ≤ (N : ℝ) ^ 42 := by
  set B : ℝ := 400000 * (C₁ + 1) + 5 with hB
  set K : ℝ := (C₁ + 3) * (6 * C₁ + 8) * B ^ 6 with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; have : 0 ≤ B := by rw [hB]; nlinarith
    positivity
  refine ⟨⌈K⌉₊ + 2, fun N hN hN2 => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNK : K + 1 ≤ (N : ℝ) := by
    have : (⌈K⌉₊ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have := Nat.le_ceil K
    linarith
  have hL : (gmk_Lmax C₁ N : ℝ) ≤ (C₁ + 3) * (N : ℝ) ^ 2 := by
    unfold gmk_Lmax
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ C₁ * (N : ℝ) ^ 2 by positivity)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    nlinarith
  have hS : (gmk_Nsl C₁ N : ℝ) ≤ (6 * C₁ + 8) * (N : ℝ) ^ 3 := by
    unfold gmk_Nsl
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 3 * (2 * C₁ + 2) * (N : ℝ) ^ 3 by positivity)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    nlinarith
  have hM : 2 * (gmk_M C₁ N : ℝ) + 1 ≤ B * (N : ℝ) ^ 6 := by
    unfold gmk_M
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 200000 * (C₁ + 1) * (N : ℝ) ^ 6 by positivity)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hB]
    nlinarith
  have hcard : ((lngA_mk_Gam C₁ N).card : ℝ) ≤
      (C₁ + 3) * (N : ℝ) ^ 2 * ((6 * C₁ + 8) * (N : ℝ) ^ 3) * (B * (N : ℝ) ^ 6) ^ 6 := by
    have h := lngA_mk_Gam_card C₁ N
    have h' : ((lngA_mk_Gam C₁ N).card : ℝ) ≤
        (gmk_Lmax C₁ N : ℝ) * (gmk_Nsl C₁ N : ℝ) * ((2 * (gmk_M C₁ N : ℝ) + 1)) ^ 6 := by
      have := (Nat.cast_le (α := ℝ)).2 h
      push_cast at this
      linarith
    have hL0 : (0 : ℝ) ≤ gmk_Lmax C₁ N := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ gmk_Nsl C₁ N := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ 2 * (gmk_M C₁ N : ℝ) + 1 := by positivity
    have e1 := (pow_le_pow_left₀ hM0 hM 6)
    have e2 := mul_le_mul hL hS (by exact_mod_cast Nat.cast_nonneg _) (by positivity)
    have e3 := mul_le_mul e2 e1 (by positivity) (by positivity)
    refine h'.trans (le_trans ?_ e3)
    exact le_rfl
  have hpow : (C₁ + 3) * (N : ℝ) ^ 2 * ((6 * C₁ + 8) * (N : ℝ) ^ 3) * (B * (N : ℝ) ^ 6) ^ 6
      = K * (N : ℝ) ^ 41 := by
    rw [hK]; ring
  have h41 : 1 ≤ (N : ℝ) ^ 41 := one_le_pow₀ hN1
  have hN42 : (N : ℝ) ^ 42 = (N : ℝ) * (N : ℝ) ^ 41 := by ring
  have hcast : (K + 1) * (N : ℝ) ^ 41 ≤ (N : ℝ) ^ 42 := by
    rw [hN42]
    exact mul_le_mul_of_nonneg_right hNK (by positivity)
  nlinarith

/-- The mark set of the grid test `σ = ((l, n), g)`: the marks whose transported coordinates are
within `30000 L² V` of `g`, with `V = 2^l W_r`. -/
noncomputable def lngA_mk_set (β : ℝ) (N : ℕ) (k : ℝ) (σ : gmk_Idx) : Set Phase :=
  {z | ‖Sparse.mark ((lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N))
      ((σ.1.2 : ℝ) * (lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N)) 0 z - σ.2‖ ≤
    30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc xr N)}

/-- The mass bound of the test `σ`. -/
noncomputable def lngA_mk_q (Cf cf : ℝ) (β : ℝ) (N : ℕ) (k : ℝ) (σ : gmk_Idx) : ℝ :=
  gm_Cb Cf cf * (((lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N) *
      (30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc xr N))) ^ 3 *
    (min 1 (30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc xr N))) ^ 3)

lemma lngA_mk_HV_pos (β : ℝ) (N : ℕ) (hN : 1 ≤ N) (k V : ℝ) (hV : 0 < V) :
    0 < (lngA_par β N k).HV N V := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : 0 < sc xT N := Real.rpow_pos_of_pos hN0 _
  have hR : 0 < (N : ℝ) ^ (6 * eta) * sc eW N :=
    mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hN0 _)
  show 0 < sc xT N * min 1 ((lngA_par β N k).R1 N / V)
  exact mul_pos hH (lt_min one_pos (div_pos hR hV))

/-- The mark condition in the shear coordinates. -/
lemma lngA_mk_set_sub (β : ℝ) (N : ℕ) (k : ℝ) (σ : gmk_Idx) (hH : 0 < (lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N)) :
    lngA_mk_set β N k σ ⊆ {z : Phase | ‖z.1 + ((σ.1.2 : ℝ) * (lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N)) • z.2 -
        (lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N) • σ.2.1‖ ≤
      (lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N) * (30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc xr N)) ∧
      ‖z.2 - σ.2.2‖ ≤ 30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc xr N)} := by
  intro z hz
  set HV := (lngA_par β N k).HV N (2 ^ σ.1.1 * sc xr N) with hHV
  set a := (σ.1.2 : ℝ) * HV with ha
  set ρ := 30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc xr N) with hρ
  have hz' : ‖Sparse.mark HV a 0 z - σ.2‖ ≤ ρ := hz
  have h1 : ‖(Sparse.mark HV a 0 z - σ.2).1‖ ≤ ρ := (norm_fst_le _).trans hz'
  have h2 : ‖(Sparse.mark HV a 0 z - σ.2).2‖ ≤ ρ := (norm_snd_le _).trans hz'
  rw [Prod.fst_sub] at h1
  rw [Prod.snd_sub] at h2
  have e : (Sparse.mark HV a 0 z).1 - σ.2.1 = HV⁻¹ • (z.1 + a • z.2 - HV • σ.2.1) := by
    unfold Sparse.mark
    simp only
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hH.ne', one_smul, zero_sub,
      neg_smul, sub_neg_eq_add]
  have h3 : ‖z.1 + a • z.2 - HV • σ.2.1‖ ≤ HV * ρ := by
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le)] at h1
    have := mul_le_mul_of_nonneg_left h1 hH.le
    rwa [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] at this
  refine ⟨h3, ?_⟩
  unfold Sparse.mark at h2
  simp only at h2
  exact h2

/-- The one-mark mass of the test `σ`. -/
lemma lngA_mk_mass (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc 0 T) (β : ℝ) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (σ : gmk_Idx) :
    markLaw f t₀ (lngA_mk_set β N k σ) ≤ ENNReal.ofReal (lngA_mk_q Cf cf β N k σ) := by
  have hl : (0 : ℝ) < 2 ^ σ.1.1 * sc xr N := by
    have : (0 : ℝ) < sc xr N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    positivity
  have hH := lngA_mk_HV_pos β N hN k _ hl
  have hρ : 0 ≤ 30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc xr N) := by
    have : (0 : ℝ) < sc xr N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    positivity
  unfold markLaw
  refine (measure_mono (lngA_mk_set_sub β N k σ hH)).trans ?_
  exact gm_shear_box T pad Cf cf f hf t₀ ht₀ _ _ _ hH.le hρ _ _

end ChaosF.Proofs
