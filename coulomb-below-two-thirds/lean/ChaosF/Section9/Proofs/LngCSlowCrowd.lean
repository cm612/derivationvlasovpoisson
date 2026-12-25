module

public import ChaosF.Section3.Proofs.EncCountB
public import ChaosF.Section3.Proofs.SparseDlow
public import ChaosF.Section3.Proofs.SparseNum

/-! A larger cell controls the coefficient of the spatial error (L10582–10602). -/

@[expose] public section

namespace ChaosF.Proofs

open Sparse Set Classical

lemma lngC_slow_crowd {N : ℕ} (P : Params) {c C₁ : ℝ} {m : ℕ} (hN : 2 ≤ N)
    (hc : 0 ≤ c) (hν : 0 ≤ P.ν) (hA : P.Admissible N c C₁ m)
    {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N}
    {u U : ℝ} (hu : u ∈ Icc 0 (2*P.H)) (hU : P.Wr / 4 ≤ U) (hR : 32*U ≤ P.R1 N)
    (i : Fin N) (hi : level P A entry γ u (mark P.H 0 u (γ u i)) ≤ 10*U) :
    charge N / P.ε *
      (((members A entry u).filter (fun l => relSize P.H (γ u i) (γ u l) ≤ U)).card : ℝ)
      ≤ 128 * C₁^4 * (N:ℝ)^(-P.ν) * U^2 := by
  obtain ⟨_, _, hε, hH, hw, hW⟩ := hA.pos
  have hU0 : 0 < U := by linarith
  have hm := sd_R1_le_Rmax P N (by exact_mod_cast (by omega : 1 ≤ N)) hW c hc hν hA.W_R0
  obtain ⟨V,hV,hlo,hhi⟩ := sp_size_exists P N hw (x := 16*U) (by linarith) (by linarith)
  have hV0 : 0 < V := by linarith
  have hVR : V ≤ P.R1 N := by linarith
  obtain ⟨p,hp,hd⟩ := sp_nearest hV0 (mark P.H 0 u (γ u i))
  have hnt : ((near (members A entry u) P.H 0 u (10 * V) p (γ u)).card : ℝ) < P.crowd N V := by
    by_contra! h
    have hb := sl_crowd1 P A entry γ u V p (mark P.H 0 u (γ u i)) hw hH
      (sn_R1_pos P N hN hW) ⟨hV,hVR,hp,u,⟨hu.1,le_rfl⟩,h⟩
    linarith
  have hsub : (members A entry u).filter (fun l => relSize P.H (γ u i) (γ u l) ≤ U) ⊆
      near (members A entry u) P.H 0 u (10*V) p (γ u) := by
    intro l hl
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_filter.mpr ⟨hl, ?_⟩
    have hd' := ec_mark_diff_le P.H u hH hu.1 hu.2 (γ u i) (γ u l)
    rw [norm_sub_rev] at hd'
    exact (norm_sub_le_norm_sub_add_norm_sub _ (mark P.H 0 u (γ u i)) _).trans (by linarith)
  have hq := div_nonneg (ec_charge_nonneg N) hε.le
  have h3 := sn_3 P N hN hc hν hA hV0 hVR
  rw [Real.sq_sqrt hq, div_le_iff₀ (mul_pos hw hV0)] at h3
  calc
    _ ≤ charge N / P.ε * P.crowd N V := by
      apply mul_le_mul_of_nonneg_left _ hq
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) hnt.le
    _ ≤ _ := h3.trans (by
      rw [show 128 * C₁^4 * (N:ℝ)^(-P.ν) * U^2 =
         C₁^4 * (N:ℝ)^(-P.ν) * (4*U * (32*U)) by ring]
      gcongr <;> linarith)

end ChaosF.Proofs
