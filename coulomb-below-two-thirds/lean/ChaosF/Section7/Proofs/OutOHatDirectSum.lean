module

public import ChaosF.Section7.Proofs.OutOHatDirectDegree
public import ChaosF.Section7.Proofs.OutOHatDirectClass
public import ChaosF.Section7.Proofs.OutODSum

/-! # Direct pair and heavy triple summation on translated visits -/

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

private theorem out_o_hat_direct_split_row {ι : Type*} [DecidableEq ι] (P Q : Finset ι) (hPQ : P ⊆ Q)
    (X : ι → ℝ) (hX : ∀ i, 0 ≤ X i) {d A : ℝ} (hd : 0 < d)
    (hA : ∑ k ∈ Q, min 1 (X k / d) ≤ A) :
    ∑ k ∈ P, X k ≤ A*d + ∑ k ∈ P.filter (fun k => d ≤ X k), X k := by
  have hcap : ∑ k ∈ P, min 1 (X k / d) ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun k _ _ =>
      le_min zero_le_one (div_nonneg (hX k) hd.le))).trans hA
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ k ∈ P, (min 1 (X k / d) * d + if d ≤ X k then X k else 0) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : d ≤ X k
      · rw [if_pos hk]
        exact le_add_of_nonneg_left (mul_nonneg (le_min zero_le_one (div_nonneg (hX k) hd.le)) hd.le)
      · rw [if_neg hk, add_zero, min_eq_right ((div_le_one hd).mpr (le_of_not_ge hk))]
        rw [div_mul_cancel₀ _ hd.ne']
    _ = (∑ k ∈ P, min 1 (X k / d))*d + ∑ k ∈ P, if d ≤ X k then X k else 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcap hd.le) le_rfl

theorem out_o_hat_direct_split {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (S : Finset (Fin N)) (κ z A : ℝ) (hτ : 0 < scTau N)
    (hA : ∀ i ∈ S, ∑ k ∈ S.erase i,
      min 1 (Tw F L false Z (Icc F.α F.θ) i k / scTau N^2) ≤ A)
    (hp : ∀ i j, 0 ≤ out_o_direct F L false Z i j) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * out_o_direct F L false Z i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc F.α F.θ) i k) ≤
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * out_o_direct F L false Z i j) *
        (A*scTau N^2) +
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * out_o_direct F L false Z i j *
        ∑ k ∈ ((S.erase i).erase j).filter
          (fun k => scTau N^2 ≤ Tw F L false Z (Icc F.α F.θ) i k), Tw F L false Z (Icc F.α F.θ) i k) := by
  let J (i : Fin N) := S.erase i
  let W (i j : Fin N) := Ww F L false Z y κ z (Icc L.I.b L.T') i j * out_o_direct F L false Z i j
  let X := Tw F L false Z (Icc F.α F.θ)
  let H (i j : Fin N) := ((S.erase i).erase j).filter (fun k => scTau N^2 ≤ X i k)
  have hX (i k : Fin N) : 0 ≤ X i k :=
    le_min zero_le_one (coarseB_nonneg F N L.I.a (Z i) (Z k))
  have hW (i j : Fin N) : 0 ≤ W i j := by
    apply mul_nonneg _ (hp i j)
    unfold Ww
    split
    · unfold charge
      positivity
    · exact le_rfl
  change (∑ i ∈ S, ∑ j ∈ J i, W i j * ∑ k ∈ (S.erase i).erase j, X i k) ≤
    (∑ i ∈ S, ∑ j ∈ J i, W i j) * (A*scTau N^2) +
      ∑ i ∈ S, ∑ j ∈ J i, W i j * ∑ k ∈ H i j, X i k
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ J i, W i j * (A*scTau N^2 + ∑ k ∈ H i j, X i k) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (out_o_hat_direct_split_row _ _ (Finset.erase_subset _ _) (X i) (hX i) (pow_pos hτ _) (hA i hi))
          (hW i j)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (S : Finset (Fin N)) (κ z A : ℝ)

theorem out_o_hat_direct_heavy (B C M : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (ht : 0 < scTau N) (hd : OutOHatData F L Z y κ A S)
    (hB : ∀ i ∈ S, ∑ k ∈ S.erase i, min 1 (Tw F L false Z (Icc F.α F.θ) i k / scTau N^2) ≤ B)
    (hr : ∀ i ∈ S, ∀ j ∈ S, out_o_rad F L false Z i j ∈ Icc (scRdir N) ((N:ℝ)^6))
    (hc : out_o_hat_DB F L Z y κ C S (n:=1)
      (fun w => min 1 (coarseB F N (L.I.a) (w 0) (w 2))) M) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * out_o_direct F L false Z i j *
        ∑ k ∈ ((S.erase i).erase j).filter
          (fun k => scTau N^2 ≤ Tw F L false Z (Icc F.α F.θ) i k), Tw F L false Z (Icc F.α F.θ) i k) ≤
      C*M*((3*(⌈A⌉₊+⌈B⌉₊)^2:ℕ):ℝ) := by
  let X := Tw F L false Z (Icc F.α F.θ)
  let H (i k : Fin N) := scTau N^2 ≤ X i k
  obtain ⟨U,hU,heq⟩ := out_o_dindex S
    (Fine F L false Z y κ z (Icc L.I.b L.T')) H (charge N/z^2)
      (out_o_direct F L false Z) X
  apply le_trans (le_of_eq heq)
  have hdeg : ∀ v, (U.filter fun e => ∃ i, e i = v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
    apply out_o_hat_direct_degree F L Z y S κ A B z hz ht hd hB U
    intro e he
    obtain ⟨hinj, hm, hf, hx⟩ := hU e he
    exact ⟨hm, hf, fun h => (by decide : (0:Fin 3) ≠ 2) (hinj h), hx⟩
  apply hc z hz U ?_ _ hdeg
  intro e he
  obtain ⟨hinj, hm, hf, hx⟩ := hU e he
  exact ⟨hinj, hm, hf, hr _ (hm 0) _ (hm 1), ⟨hx, min_le_left _ _⟩⟩

open Finset

theorem out_o_hat_direct_light {N : ℕ}
    (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N))
    (κ z A C : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (ht : scTau N ≤ 1)
    (hd : OutOHatData F L Z y κ A S)
    (hr : ∀ i ∈ S, ∀ j ∈ S, out_o_rad F L false Z i j ∈ Icc (scRdir N) ((N:ℝ)^6))
    (hc : out_o_hat_DB F L Z y κ C S (n := 0) (fun _ => 1) 1) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * out_o_direct F L false Z i j) ≤
        C * ((2 * ⌈A⌉₊ : ℕ) : ℝ) := by
  obtain ⟨U,hmember,heq⟩ := arr_ext_index S
    (Fine F L false Z y κ z (Icc L.I.b L.T')) (charge N/z^2)
    (fun e => out_o_direct F L false Z (e 0) (e 1))
  apply le_trans (le_of_eq heq)
  obtain ⟨S', hsub, hco⟩ := hd.coarse
  have hco' : F.Coarse L.I.a Z 20 (A * logScale N ^ (0 : ℕ)) S' := by simpa using hco
  have hdeg (v : Fin N) : (U.filter fun e => ∃ i, e i = v).card ≤ 2 * ⌈A⌉₊ := by
    have he (e : Fin 2 → Fin N) (he : e ∈ U) :
        e 0 ∈ S ∧ e 1 ∈ S ∧ Fine F L false Z y κ z (Icc L.I.b L.T') (e 0) (e 1) :=
      ⟨(hmember e he).2.1 0, (hmember e he).2.1 1, (hmember e he).2.2⟩
    simpa only [pow_zero, mul_one] using
      arr_hat_partner_degree F L Z A 0 S S' hsub hco' U
        (fun e he' => ⟨(he e he').1, (he e he').2.1⟩)
        (fun e he' => hd.adj z hz.2 _ (he e he').1 _ (he e he').2.1 (he e he').2.2) v
  have hτ₀ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hOne : (1 : ℝ) ∈ Icc (scTau N^2) 1 := ⟨pow_le_one₀ hτ₀ ht, le_rfl⟩
  have hprices := hc z hz U
    (fun e he => ⟨(hmember e he).1, (hmember e he).2.1, (hmember e he).2.2, hr _ ((hmember e he).2.1 0) _ ((hmember e he).2.1 1), hOne⟩)
    (2 * ⌈A⌉₊) hdeg
  simpa only [mul_one] using hprices

end ChaosF.Proofs
