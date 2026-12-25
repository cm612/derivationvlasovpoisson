module

public import ChaosF.Section7.Proofs.PthThirdCount
public import ChaosF.Section7.Proofs.PthThirdClosest
public import ChaosF.Section7.Proofs.PthThirdSparseScale
public import ChaosF.Section7.Proofs.PthShortPoint
public import ChaosF.Section6.Proofs.GuardRows

/-! # Column bound for third-label errors from the large interactions -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
variable (S : Finset (Fin N)) (κ : ℝ) (b : Bool) (z : ℝ)

noncomputable def pth_third_T := Tw F L b (Z (L.I.from' b)) (Icc F.α F.θ)

theorem pth_third_nonneg (hN : 2 ≤ N) (i k : Fin N) :
    0 ≤ pth_third_T F L Z b i k := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact le_min zero_le_one (guard_B_nonneg _ _ _ _ _
    (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _))

noncomputable def pth_third_B (Λ : ℝ) :=
  80000 * logScale N ^ 2 * Λ ^ 2 * (charge N / z^2 / L.I.h^3 + 2 * N * scTau N / L.I.h)

theorem pth_third_column (hN : 2 ≤ N) (hs : L.I.Scales) (hh : 0 < L.I.h)
    (hz : z ∈ Icc (F.E.ε N) (scRho N)) (Λ : ℝ) (hl : 0 ≤ Λ)
    (h : Tubes F L b (Z (L.I.from' b)) (yv F L Z U b) κ Λ S)
    (R : Finset (ℝ × ℝ)) (hr : (R.card : ℝ) ≤ 8 * logScale N)
    (hp : ∀ p ∈ R, pth_third_shell N p) (K e : ℝ) (hv : pth_third_valid F L Z S K e R)
    (C : Finset Pos) (x : Pos) :
    let Q := Kept F L Z K e S (pth_third_drop F L Z S C R)
    pth_total S Q (fun i j => pth_W F L Z U κ b z i j *
      ∑ k ∈ ((S.erase i).erase j).filter (pth_third_big F L Z b i),
        pth_third_T F L Z b i k * pth_short_g L Z b k x) ≤ pth_third_B L z Λ := by
  intro Q
  let E := pth_third_edges F L Z U S κ b z Q
  let D (a : Fin N × Fin N) := ((S.erase a.1).erase a.2).filter (pth_third_big F L Z b a.1)
  let T (a : Fin N × Fin N) := pth_third_T F L Z b a.1
  let X (k : Fin N) := (Z (L.I.from' b) k).1
  let M := pth_third_mass L z Λ
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hg : 0 ≤ powScale 20000 N := Real.rpow_nonneg hn.le _
  have hlo := st_logScale_one hN
  have hlo' := zero_le_one.trans hlo
  have hM : 0 ≤ M := by unfold M pth_third_mass; positivity
  have ht (a : Fin N × Fin N) k : 0 ≤ T a k := pth_third_nonneg F L Z b hN _ _
  have hrow (a) (ha : a ∈ E) : ∑ k ∈ D a, T a k ≤ Λ := by
    refine le_trans ?_ (h.row a.1 (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => ht a k)
    intro k hk
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp
      (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2).1, Finset.mem_univ _⟩
  have hc (u : Pos) : ((E.filter fun a => ∃ k ∈ D a, ‖X k - u‖ ≤ L.I.h).card : ℝ) ≤ M := by
    refine le_trans ?_ (pth_third_count F L Z U S κ b z hz Λ hl hh.le h R hr hp u)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro a ha
    obtain ⟨ha',k,hk,hx⟩ := Finset.mem_filter.mp ha
    obtain ⟨haS,hq,hf⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hk',hb⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨haS,⟨k,hk',hx.trans (le_mul_of_one_le_left hh.le (one_le_pow₀ hlo)),
      hv _ _ hq.2.2 k hk' b hb b⟩,hf⟩
  have hz₀ := (Real.rpow_pos_of_pos hn (-F.E.β)).trans_le hz.1
  let q := charge N / z^2
  have hq : 0 ≤ q := by unfold q charge; positivity
  let f := fun (i j : Fin N) => ∑ k ∈ D (i,j), T (i,j) k * pth_short_g L Z b k x
  calc
    _ = q * ∑ a ∈ E, f a.1 a.2 := by
      unfold E
      rw [← pth_third_flat F L Z U S κ b z Q f, ← pth_total_mul]
      apply congrArg (pth_total S Q)
      funext i j
      change (if pth_third_fine F L Z U κ b z i j then q else 0) * f i j = _
      split <;> simp
    _ ≤ q * (Λ * (10000 * M * logScale N / L.I.h ^ 3)) :=
      mul_le_mul_of_nonneg_left (pth_third_closest hN E D X T L.I.h M Λ hh hM hl ht hrow hc x) hq
    _ = 80000 * logScale N ^ 2 * Λ ^ 2 *
        (q * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * powScale 20000 N) / L.I.h ^ 3) := by
      unfold M pth_third_mass
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pth_third_sparse_scale hN L.I hs z hz₀) (by positivity)

end ChaosF.Proofs
