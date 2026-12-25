module

public import ChaosF.Section7.Proofs.ArrTubeWeights
public import ChaosF.Section7.Proofs.ArrTubeDet

/-! # Convert a localized translated matching bound into weighted mass -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem hat_tests_tube_weights {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N)) (κ z : ℝ) (B : Fin N → Prop) :
    ∑ i ∈ S.filter B, ∑ j ∈ S.erase i, Ww F L b Z y κ z (Icc L.I.b L.T') i j =
      ((((S.filter B) ×ˢ S).filter fun e =>
        Fine F L b Z y κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)*(charge N/z^2) := by
  let P (i j : Fin N) := Fine F L b Z y κ z (Icc L.I.b L.T') i j
  let w := charge N/z^2
  have hdiag (i : Fin N) : ¬ P i i := fun h => h.1 rfl
  have he (i : Fin N) (hi : i ∈ S) : ∑ j ∈ S.erase i, (if P i j then w else 0) =
      ∑ j ∈ S, (if P i j then w else 0) := by
    have hh := Finset.sum_erase_add S (fun j => if P i j then w else 0) hi
    simpa only [ite_eq_right (hdiag i),add_zero] using hh
  let R := S.filter B
  let p (e : Fin N × Fin N) := P e.1 e.2
  change (∑ i ∈ R, ∑ j ∈ S.erase i, if P i j then w else 0) =
    (((R ×ˢ S).filter p).card : ℝ)*w
  calc
    _ = ∑ i ∈ R, ∑ j ∈ S, (if P i j then w else 0) :=
      Finset.sum_congr rfl (fun i hi => he i (Finset.mem_filter.mp hi).1)
    _ = ∑ e ∈ R ×ˢ S, (if p e then w else 0) :=
      (Finset.sum_product (s := R) (t := S) (fun e => if p e then w else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter p (fun _ => w)]
      simp only [Finset.sum_const,nsmul_eq_mul]

theorem hat_tests_tube_weight {F : Pred} {N : ℕ} (L : Restart N)
    (Zh Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (S' S : Finset (Fin N)) (κ Λ z K V : ℝ) (B : Fin N → Prop)
    (hN : 2 ≤ N) (hz : 0 < z) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hs : S ⊆ S') (hc : F.Coarse L.I.a Zh 20 Λ S')
    (hf : ∀ i ∈ S, ∀ j ∈ S, Fine F L false Z y κ z (Icc L.I.b L.T') i j →
      (F.cgraph L.I.a Zh 20).Adj i j)
    (hk : ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) →
      (∀ e, M e 0 ∈ S ∧ M e 1 ∈ S ∧ Fine F L false Z y κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧ B (M e 0)) →
        (k:ℝ) ≤ K*(1+(N:ℝ)^2*scTau N*z^2*V)) :
    ∑ i ∈ S.filter B, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j ≤
      (4*K*Λ^2)*(charge N/z^2+N*scTau N*V) := by
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : 0 ≤ K*(1+(N:ℝ)^2*scTau N*z^2*V) := by positivity
  have H := (arr_tube_det F L.I.a Zh S' S Λ _ (Fine F L false Z y κ z (Icc L.I.b L.T')) B
    hs hc hΛ hB hf hk).2
  rw [hat_tests_tube_weights]
  exact arr_tube_weight_bound hN hz (Nat.cast_nonneg _) (by positivity) hV
    (H.trans_eq (by ring))

end ChaosF.Proofs
