module

public import ChaosF.Section7.Proofs.OutAffineMulti
public import ChaosF.Section7.Proofs.OutAffinePeak
public import ChaosF.Section7.Proofs.OutAffineGap
public import ChaosF.Section7.Proofs.OutAffineDyadic

/-! # Separating the system on a dyadic band (L6222–6240) -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

noncomputable def out_affine_steps (n : ℕ) : ℕ :=
  ⌈(Fintype.card (Fin 6 × Fin n) : ℝ) * (896 * (n : ℝ)^2 * (n + 1))⌉₊ + 1

def out_affine_Sep {n : ℕ} (X : ℝ → Fin n → Pos) (d l r : ℝ) : Prop :=
  ∃ A : Finset (Fin n), A.Nonempty ∧ Aᶜ.Nonempty ∧
    ∀ t ∈ Icc l r, ∀ i ∈ A, ∀ j ∉ A, d ≤ ‖X t i - X t j‖

theorem out_affine_split {n : ℕ} {a b l r d R : ℝ} (X : ℝ → Fin n → Pos)
    (p : Fin 6 → Fin n → ℝ → ℝ) (hd : 0 < d) (hR : 4 * (n + 1 : ℝ) * d ≤ R)
    (hab : l ≤ r) (hsub : Icc l r ⊆ Icc a b)
    (h : ∀ j, out_affine_RankData a b (p j))
    (hlo : ∀ t ∈ Icc l r, ∀ j, ∃ i, p j i t ≤ R / 2)
    (hhi : ∀ t ∈ Icc l r, ∃ j i, R ≤ p j i t)
    (hp : ∀ t ∈ Icc l r, ∀ j i, |p j i t| ≤ 7 * R)
    (hx : ∀ t ∈ Icc l r, ∀ j i k, p j i t - p j k t ≤ ‖X t i - X t k‖) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ out_affine_steps n ∧
      (∀ z ∈ S, l ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ r ∧ out_affine_Sep X d z.1 z.2) ∧
      ∀ t ∈ Icc l r, ∃ z ∈ S, t ∈ Icc z.1 z.2 := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  let δ := R / 2 / (4 * (n + 1 : ℝ))
  let C := 896 * (n : ℝ)^2 * (n + 1)
  have he : C * δ = 2 * n * (8 * (n * (7 * R))) := by
    unfold C δ
    field_simp
    ring
  obtain ⟨S, hs, hctrl, hcov⟩ := out_affine_multi (C := C) (r := δ) hab
    (by unfold δ; positivity) (by unfold C; positivity) (fun j : Fin 6 × Fin n => p j.1 j.2)
    (fun j => ((h j.1).cont j.2).mono hsub)
    (fun j m t hm ht => by
      rw [he]
      exact out_affine_rank_bound (h j.1) hsub (R := 7*R) (by positivity)
        (fun u hu => hp u hu j.1) j.2 m t hm ht)
  refine ⟨S, hs, ?_, hcov⟩
  intro z hz
  obtain ⟨hl, hle, hu, hmov⟩ := hctrl z hz
  have hsub' : Icc z.1 z.2 ⊆ Icc l r := Icc_subset_Icc hl hu
  have hstart := left_mem_Icc.mpr hle
  obtain ⟨j, i, hi⟩ := hhi z.1 (hsub' hstart)
  obtain ⟨k, hk⟩ := hlo z.1 (hsub' hstart) j
  obtain ⟨A, hA, hB, hgap⟩ := out_affine_gap_stable
    (fun t m => p j m t - R / 2) (R / 2) (by positivity) hle
    ⟨k, sub_nonpos.mpr hk⟩ ⟨i, by linarith⟩
    (fun t ht m => by simpa only [sub_sub_sub_cancel_right] using hmov (j,m) z.1 hstart t ht)
  refine ⟨hl, hle, hu, A, hA, hB, ?_⟩
  intro t ht v hv w hw
  have hδ : d ≤ R / 2 / (2 * (n + 1 : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  rw [norm_sub_rev]
  exact le_trans (by linarith [hgap t ht v hv w hw] : d ≤ p j w t - p j v t)
    (hx t (hsub' ht) j w v)

end ChaosF.Proofs
