module

public import ChaosF.Section9.Proofs.LngBInhMarkFirst
public import ChaosF.Section9.Proofs.LngBInhEncLevel

/-! # Representative classes for marked long-block labels -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

variable {Cpre : ℝ}

def lngB_K1 (D : Block N) (H : Entries N) (n : ℕ) (t V : ℝ) (j : Fin N) (c : Phase) (τ : ℝ) : Prop :=
  τ ∈ Icc 0 t ∧ (∀ u < τ, ¬ Marked D H n u j) ∧ Sparse.IsLattice V c ∧
    (par D).crowd N V ≤ ((Sparse.near (before D H n) (par D).H 0 τ (10 * V) c (D.γ τ)).card : ℝ) ∧
    ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V

/-- Second family: the label `j` is crowded at the time `τ` on the slab `l · H_V` by the centre `c`. -/
def lngB_K2 (D : Block N) (H : Entries N) (n : ℕ) (t V : ℝ) (l : ℕ) (j : Fin N) (c : Phase) (τ : ℝ) : Prop :=
  τ ∈ Icc 0 t ∧ (∀ u < τ, ¬ Marked D H n u j) ∧ Sparse.IsLattice V c ∧
    τ ∈ Icc ((l : ℝ) * (par D).HV N V) ((l : ℝ) * (par D).HV N V + (par D).HV N V) ∧
    (par D).crowd N V ≤ ((Sparse.near (before D H n) ((par D).HV N V) ((l : ℝ) * (par D).HV N V) τ
      (Sparse.bigRadius N V) c (D.γ τ)).card : ℝ) ∧
    ‖Sparse.mark ((par D).HV N V) ((l : ℝ) * (par D).HV N V) 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V

/-- **Cover.** A label marked on the prefix `(n, t)` has a first marking time `τ ∈ [0, t]`, and at that
time it belongs to a class of the first family (with `V ≤ R₁`) or of the second family (with `V > R₁/L⁵`). -/
theorem lngB_mkr_cover (D : Block N) (H : Entries N) (hD : Physical D T pad f) (hN : 2 ≤ N) (n : ℕ) {t : ℝ}
    (hP : Prefix D H Cpre n t) (j : Fin N) (hm : Marked D H n t j) :
    ∃ τ : ℝ, (∀ u < τ, ¬ Marked D H n u j) ∧ τ ∈ Icc 0 t ∧
      ((∃ V c, (par D).IsSize N V ∧ V ≤ (par D).R1 N ∧ lngB_K1 D H n t V j c τ) ∨
        (∃ V c l, (par D).IsSize N V ∧ (par D).R1 N / logScale N ^ 5 < V ∧ lngB_K2 D H n t V l j c τ)) := by
  have ht0 : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  obtain ⟨τ, hτ, hMτ, hmin⟩ := lngB_mark_first D H hD hN n ht0 htf j hm
  refine ⟨τ, hmin, hτ, ?_⟩
  obtain ⟨n', hn', u', hu', hcur, V, c, hV, hlat, hfam⟩ := hMτ
  have hu : u' = τ := by
    by_contra hne
    exact hmin u' (lt_of_le_of_ne hu' hne) ⟨n', hn', u', le_rfl, hcur, V, c, hV, hlat, hfam⟩
  subst hu
  rcases hfam with ⟨hVR, hcr, hz⟩ | ⟨hVR, l, hI, hcr, hz⟩
  · exact Or.inl ⟨V, c, hV, hVR, hτ, hmin, hlat,
      hcr.trans (mkr_near_mono (lngB_inh_enc_before_mono hn') _ _ _ _ _ _), hz⟩
  · exact Or.inr ⟨V, c, l, hV, hVR, hτ, hmin, hlat, hI,
      hcr.trans (mkr_near_mono (lngB_inh_enc_before_mono hn') _ _ _ _ _ _), hz⟩

lemma lngB_mkr_level_bound (D : Block N) (H : Entries N) (hH : IsHistory D H) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (n : ℕ) {t : ℝ} (hP : Prefix D H Cpre n t) {c₁ C₁ : ℝ} {m : ℕ} (hA : (par D).Admissible N c₁ C₁ m)
    (hL : 3 ≤ logScale N ^ 2) (j : Fin N) {V τ : ℝ} {c : Phase} (hK : lngB_K1 D H n t V j c τ)
    (hWr : (par D).Wr ≤ V) (hV0 : 0 ≤ V) (u : ℝ) (hu : u < τ) :
    Sparse.level (par D) (before D H n) (entry D H) D.γ u c ≤ 12 * V := by
  have htτ : τ ≤ t := hK.1.2
  have hz := lngB_mark_level D H hH hD hN hP.1 j htτ hK.2.1 u hu
  have hut : u ≤ 2 * (par D).H := by
    have h1 : t ≤ D.tf := hP.1.2.2.1
    have h2 : D.tf ≤ 2 * sc xT N := hD.range.2
    have h3 : (par D).H = sc xT N := rfl
    rw [h3]
    linarith [hu, htτ, hK.1.1]
  have hlip := sl_lip (par D) (before D H n) (entry D H) D.γ c₁ C₁ m hA hN hL u hut c
    (Sparse.mark (par D).H 0 0 (D.γ 0 j))
  have h1 := (abs_sub_le_iff.1 hlip).1
  have h2 := hK.2.2.2.2
  rw [norm_sub_rev] at h1
  linarith

/-- **One first-family class.** Let `J` be a finite set of labels, each with a centre `cen j` and a time
`τf j` satisfying `lngB_K1` at the size `V ≤ R₁`. Assume the `mk_small` bound (`hsm`, for `V ≤ R_flat`) and
the `mk_large1` bound (`hlg`, for `V ≥ R_flat`) for the centres chosen as in `mkr_pick`, and the fibre
bound `hfib`. Then `#J · n(V) ≤ (2 C_s + C_l) k M`. -/
theorem lngB_mkr_class1 (D : Block N) (H : Entries N) (hH : IsHistory D H) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (n : ℕ) {t : ℝ} (hP : Prefix D H Cpre n t) {c₁ C₁ : ℝ} {m : ℕ} (hA : (par D).Admissible N c₁ C₁ m)
    (hL : 3 ≤ logScale N ^ 2) (V : ℝ) (hV : (par D).IsSize N V) (hVR : V ≤ (par D).R1 N)
    (J : Finset (Fin N)) (cen : Fin N → Phase) (τf : Fin N → ℝ)
    (hJ : ∀ j ∈ J, lngB_K1 D H n t V j (cen j) (τf j))
    (Cs Cl M : ℝ) (hCs : 0 ≤ Cs) (hCl : 0 ≤ Cl) (hM : 0 ≤ M)
    (hsm : V ≤ (par D).Rflat N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        (par D).crowd N V ≤ ((Sparse.near (before D H n) (par D).H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ) ∧
        ∀ u, 0 ≤ u → u < τ c → Sparse.level (par D) (before D H n) (entry D H) D.γ u c ≤ 12 * V) →
      (𝒞.card : ℝ) * (par D).crowd N V ≤
        Cs * (D.k + Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t (logScale N * (par D).Rflat N)))
    (hlg : (par D).Rflat N ≤ V → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        (par D).crowd N V ≤ ((Sparse.near (before D H n) (par D).H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * (par D).crowd N V ≤ Cl * D.k)
    (hSp : V ≤ (par D).Rflat N → Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t
      (logScale N * (par D).Rflat N) ≤ D.k)
    (hfib : ∀ c : Phase, ((J.filter fun j => cen j = c).card : ℝ) ≤ M) :
    (J.card : ℝ) * (par D).crowd N V ≤ (2 * Cs + Cl) * D.k * M := by
  obtain ⟨hp, hk1, -, -, hWr0, hW0⟩ := hA.pos
  have hWr : 0 ≤ (par D).Wr := hWr0.le
  have hVWr : (par D).Wr ≤ V := mkr_size_ge (par D) hWr hV
  have hV0 : 0 ≤ V := hWr.trans hVWr
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsup : 0 < (par D).sup N := ChaosF.Proofs.sup_pos (par D) hNr hW0 hp
  have hR0 : 0 < (par D).R0 N := by
    unfold Sparse.Params.R0
    have hk : (0 : ℝ) < D.k := by linarith [(show (1 : ℝ) ≤ D.k from hk1)]
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hNr _) hk) (pow_pos hsup 2)) hWr0
  have hcrowd : 0 ≤ (par D).crowd N V := ChaosF.Proofs.crowd_nonneg (par D) hNr hsup hR0 hW0 hV0
  have hk : 0 ≤ D.k := by linarith [(show (1 : ℝ) ≤ D.k from hk1)]
  obtain ⟨τ', hτ'⟩ := mkr_pick J cen τf
  have hcov := mkr_fiber J cen M hfib
  have hbound : ((J.image cen).card : ℝ) * (par D).crowd N V ≤ (2 * Cs + Cl) * D.k := by
    by_cases hR : V ≤ (par D).Rflat N
    · have hs := hsm hR (J.image cen) τ' (by
        intro c hc
        obtain ⟨j, hj, hcj, hτc⟩ := hτ' c hc
        obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := hJ j hj
        subst hcj
        refine ⟨hK3, ?_, ?_, ?_⟩
        · rw [hτc]; exact hK1
        · rw [hτc]; exact hK4
        · intro u hu0 hu
          rw [hτc] at hu
          exact lngB_mkr_level_bound D H hH hD hN n hP hA hL j (hJ j hj) hVWr hV0 u hu)
      have hsp := hSp hR
      nlinarith
    · have hR' : (par D).Rflat N ≤ V := le_of_lt (not_le.1 hR)
      have hl := hlg hR' (J.image cen) τ' (by
        intro c hc
        obtain ⟨j, hj, hcj, hτc⟩ := hτ' c hc
        obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := hJ j hj
        subst hcj
        refine ⟨hK3, ?_, ?_⟩
        · rw [hτc]; exact hK1
        · rw [hτc]; exact hK4)
      nlinarith
  have := mul_le_mul_of_nonneg_right hcov hcrowd
  nlinarith

theorem lngB_mkr_class2 (D : Block N) (H : Entries N) (n : ℕ) {t : ℝ} (V : ℝ) (l : ℕ)
    (J : Finset (Fin N)) (cen : Fin N → Phase) (τf : Fin N → ℝ)
    (hJ : ∀ j ∈ J, lngB_K2 D H n t V l j (cen j) (τf j))
    (Cl2 M : ℝ) (hCl2 : 0 ≤ Cl2) (hM : 0 ≤ M)
    (hlg : ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc ((l : ℝ) * (par D).HV N V) ((l : ℝ) * (par D).HV N V + (par D).HV N V) ∩ Icc 0 t ∧
        (par D).crowd N V ≤ ((Sparse.near (before D H n) ((par D).HV N V) ((l : ℝ) * (par D).HV N V) (τ c)
          (Sparse.bigRadius N V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * (par D).crowd N V ≤ Cl2 * logScale N ^ 12 * D.k)
    (hcrowd : 0 ≤ (par D).crowd N V) (hk : 0 ≤ D.k)
    (hfib : ∀ c : Phase, ((J.filter fun j => cen j = c).card : ℝ) ≤ M) :
    (J.card : ℝ) * (par D).crowd N V ≤ Cl2 * logScale N ^ 12 * D.k * M := by
  obtain ⟨τ', hτ'⟩ := mkr_pick J cen τf
  have hcov := mkr_fiber J cen M hfib
  have hs := hlg (J.image cen) τ' (by
    intro c hc
    obtain ⟨j, hj, hcj, hτc⟩ := hτ' c hc
    obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6⟩ := hJ j hj
    subst hcj
    refine ⟨hK3, ?_, ?_⟩
    · rw [hτc]; exact ⟨hK4, hK1⟩
    · rw [hτc]; exact hK5)
  have h1 := mul_le_mul_of_nonneg_right hcov hcrowd
  nlinarith

end ChaosF.Proofs
