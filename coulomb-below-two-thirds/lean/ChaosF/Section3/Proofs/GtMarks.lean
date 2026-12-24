module

public import ChaosF.Section3.Proofs.GtMarksBox
public import ChaosF.Section3.Proofs.GtMarksExp
public import ChaosF.Section3.Proofs.GtAllCount
public import ChaosF.Section3.Proofs.GtSpeed
public import ChaosF.Section3.Proofs.VisitCountsGrid
public import ChaosF.Section3.Proofs.VisitCountsOmit

/-! # Part F, Section 3: the launch-mark counts (`gg_marks`, File 4)

For the sizes `V = 2^l W_r`, the slabs `n` and the centres `c`, the launch marks `i` outside the
omitted set with `‖mark_i - c‖ ≤ 20000 L² V` are counted by the grid of centres `g` of mesh
`10000 L² V` (`vc_vgrid`). One application of `vc_abstract_counts` covers all grid tests; each
test has the one-mark mass of `gm_shear_box`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The index of a grid test: the size index `l`, the slab `n`, and the centre `g`. -/
abbrev gmk_Idx := (ℕ × ℕ) × Phase

/-- The mesh of the sizes. -/
noncomputable def gmk_eps (N l : ℕ) : ℝ := 10000 * logScale N ^ 2 * (2 ^ l * sc eWr N)

/-- The grid of centres of size `l`. -/
noncomputable def gmk_grid (N M l : ℕ) : Finset Phase :=
  vc_vgrid (gmk_eps N l) M ×ˢ vc_vgrid (gmk_eps N l) M

noncomputable def gmk_Lmax (C₁ : ℝ) (N : ℕ) : ℕ := ⌈C₁ * (N : ℝ) ^ 2⌉₊ + 2

noncomputable def gmk_Nsl (C₁ : ℝ) (N : ℕ) : ℕ := ⌈3 * (2 * C₁ + 2) * (N : ℝ) ^ 3⌉₊ + 1

noncomputable def gmk_M (C₁ : ℝ) (N : ℕ) : ℕ := ⌈200000 * (C₁ + 1) * (N : ℝ) ^ 6⌉₊ + 1

/-- The index family. -/
noncomputable def gmk_Gam (C₁ : ℝ) (N : ℕ) : Finset gmk_Idx :=
  ((range (gmk_Lmax C₁ N)) ×ˢ (range (gmk_Nsl C₁ N))).biUnion fun p =>
    (gmk_grid N (gmk_M C₁ N) p.1).image fun g => (p, g)

/-- The card of the family. -/
lemma gmk_Gam_card (C₁ : ℝ) (N : ℕ) :
    (gmk_Gam C₁ N).card ≤ gmk_Lmax C₁ N * gmk_Nsl C₁ N * (2 * gmk_M C₁ N + 1) ^ 6 := by
  unfold gmk_Gam
  refine (Finset.card_biUnion_le).trans ?_
  have h1 : ∀ p ∈ (range (gmk_Lmax C₁ N)) ×ˢ (range (gmk_Nsl C₁ N)),
      ((gmk_grid N (gmk_M C₁ N) p.1).image fun g => (p, g)).card ≤ (2 * gmk_M C₁ N + 1) ^ 6 := by
    intro p _
    refine Finset.card_image_le.trans ?_
    unfold gmk_grid
    rw [Finset.card_product]
    have hc := vc_vgrid_card (gmk_eps N p.1) (gmk_M C₁ N)
    calc (vc_vgrid (gmk_eps N p.1) (gmk_M C₁ N)).card * (vc_vgrid (gmk_eps N p.1) (gmk_M C₁ N)).card
        ≤ (2 * gmk_M C₁ N + 1) ^ 3 * (2 * gmk_M C₁ N + 1) ^ 3 := Nat.mul_le_mul hc hc
      _ = (2 * gmk_M C₁ N + 1) ^ 6 := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, smul_eq_mul]

/-- The numerical bound: `|Γ| + 1 ≤ N^42` for large `N`. -/
lemma gmk_card_le (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
    ((gmk_Gam C₁ N).card : ℝ) + 1 ≤ (N : ℝ) ^ 42 := by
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
  have hcard : ((gmk_Gam C₁ N).card : ℝ) ≤
      (C₁ + 3) * (N : ℝ) ^ 2 * ((6 * C₁ + 8) * (N : ℝ) ^ 3) * (B * (N : ℝ) ^ 6) ^ 6 := by
    have h := gmk_Gam_card C₁ N
    have h' : ((gmk_Gam C₁ N).card : ℝ) ≤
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

/-- One application of `vc_abstract_counts` with the batch sizes `gt_b`. -/
lemma gmk_vc {I : Type*} [Fintype I] (N : ℕ) (hN : 2 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (S : I → Set Phase) (q : I → ℝ) (T₀ : ℝ) (hq : ∀ σ, 0 ≤ q σ)
    (hmass : ∀ σ, μ (S σ) ≤ ENNReal.ofReal (q σ))
    (hsum : ∑ σ, Real.exp (-(gt_b N 84 (q σ) : ℝ) / 2) ≤ 1) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (1 - T₀ / 2)) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) < T₀ ∧
        ∀ σ, ((Finset.univ.filter fun j => j ∉ O ∧ Z j ∈ S σ).card : ℝ) < gt_b N 84 (q σ) := by
  obtain ⟨G, hG, hbd, hvis⟩ := vc_abstract_counts N μ S q (fun σ => gt_b N 84 (q σ)) T₀ hq hmass
    (fun σ => gt_b_pos N hN 84 (q σ) (by norm_num)) (fun σ => gt_b_ge N 84 (q σ) (hq σ)) hsum
  refine ⟨G, hG, hbd, fun Z hZ => ?_⟩
  obtain ⟨O, hO, hcnt⟩ := hvis Z hZ
  exact ⟨O, hO, hcnt⟩

/-- The mark set of the grid test `σ = ((l, n), g)`: the marks whose transported coordinates are
within `30000 L² V` of `g`, with `V = 2^l W_r`. -/
noncomputable def gmk_set (β : ℝ) (N : ℕ) (k : ℝ) (σ : gmk_Idx) : Set Phase :=
  {z | ‖Sparse.mark ((params β N k).HV N (2 ^ σ.1.1 * sc eWr N))
      ((σ.1.2 : ℝ) * (params β N k).HV N (2 ^ σ.1.1 * sc eWr N)) 0 z - σ.2‖ ≤
    30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N)}

/-- The mass bound of the test `σ`. -/
noncomputable def gmk_q (Cf cf : ℝ) (β : ℝ) (N : ℕ) (k : ℝ) (σ : gmk_Idx) : ℝ :=
  gm_Cb Cf cf * (((params β N k).HV N (2 ^ σ.1.1 * sc eWr N) *
      (30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N))) ^ 3 *
    (min 1 (30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N))) ^ 3)

lemma gmk_HV_pos (β : ℝ) (N : ℕ) (hN : 1 ≤ N) (k V : ℝ) (hV : 0 < V) :
    0 < (params β N k).HV N V := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : 0 < sc eH N := Real.rpow_pos_of_pos hN0 _
  have hR : 0 < (N : ℝ) ^ (6 * eta) * sc eW N :=
    mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hN0 _)
  show 0 < sc eH N * min 1 ((params β N k).R1 N / V)
  exact mul_pos hH (lt_min one_pos (div_pos hR hV))

/-- The mark condition in the shear coordinates. -/
lemma gmk_set_sub (β : ℝ) (N : ℕ) (k : ℝ) (σ : gmk_Idx) (hH : 0 < (params β N k).HV N (2 ^ σ.1.1 * sc eWr N)) :
    gmk_set β N k σ ⊆ {z : Phase | ‖z.1 + ((σ.1.2 : ℝ) * (params β N k).HV N (2 ^ σ.1.1 * sc eWr N)) • z.2 -
        (params β N k).HV N (2 ^ σ.1.1 * sc eWr N) • σ.2.1‖ ≤
      (params β N k).HV N (2 ^ σ.1.1 * sc eWr N) * (30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N)) ∧
      ‖z.2 - σ.2.2‖ ≤ 30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N)} := by
  intro z hz
  set HV := (params β N k).HV N (2 ^ σ.1.1 * sc eWr N) with hHV
  set a := (σ.1.2 : ℝ) * HV with ha
  set ρ := 30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N) with hρ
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
lemma gmk_mass (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc 0 T) (β : ℝ) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (σ : gmk_Idx) :
    markLaw f t₀ (gmk_set β N k σ) ≤ ENNReal.ofReal (gmk_q Cf cf β N k σ) := by
  have hl : (0 : ℝ) < 2 ^ σ.1.1 * sc eWr N := by
    have : (0 : ℝ) < sc eWr N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    positivity
  have hH := gmk_HV_pos β N hN k _ hl
  have hρ : 0 ≤ 30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N) := by
    have : (0 : ℝ) < sc eWr N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    positivity
  unfold markLaw
  refine (measure_mono (gmk_set_sub β N k σ hH)).trans ?_
  exact gm_shear_box T pad Cf cf f hf t₀ ht₀ _ _ _ hH.le hρ _ _

end ChaosF.Proofs
