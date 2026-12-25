module

public import ChaosF.Section7.Proofs.ArrDirectPair
public import ChaosF.Section7.Proofs.ArrDirectBound

/-! # Bounding the direct-pair price by the retained degree -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7 Classical

theorem arr_direct_light {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (S₀ S : Finset (Fin N))
    (κ z A C : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (ht : scTau N ≤ 1)
    (hd : arr_TubeData F L b Z κ A S) (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (ho : ∃ B, L.Ok F B) (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hc : arr_DBound F L b Z κ C S (n := 0) (fun _ => 1) 1) :
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j) ≤
        C * ((2 * ⌈A⌉₊ : ℕ) : ℝ) := by
  let U := arr_direct_pair_set F L b Z S₀ S κ z
  have hmember (e : Fin 2 → Fin N) (he : e ∈ U) :
      Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      L.I.pr F.E b (Z (e 0)) (Z (e 1)) ∈ Icc (scRdir N) (dPlus L.I.h N) := by
    obtain ⟨_, hi, hs, hf, hnear, hpr⟩ := mem_filter.mp he
    exact ⟨hi, hs, hf, hpr, hnear.2.2.2⟩
  obtain ⟨S', hsub, hco⟩ := hd.coarse
  obtain ⟨B, hB⟩ := ho
  have hco' : F.Coarse (L.I.from' b) Z 20 (A * logScale N ^ (0 : ℕ)) S' := by simpa using hco
  have hdeg (v : Fin N) : (U.filter fun e => ∃ i, e i = v).card ≤ 2 * ⌈A⌉₊ := by
    have he (e : Fin 2 → Fin N) (he : e ∈ U) :
        e 0 ∈ S ∧ e 1 ∈ S ∧ Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (e 0) (e 1) :=
      ⟨(hmember e he).2.1 0, (hmember e he).2.1 1, (hmember e he).2.2.1⟩
    simpa only [pow_zero, mul_one] using
      stg_pair_degree F L b Z P Bs T pad Cf cf κ z B A 0 h hB hκ hρ hz.2 S S' hsub hco' U he v
  have hτ₀ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hOne : (1 : ℝ) ∈ Icc (scTau N^2) 1 := ⟨pow_le_one₀ hτ₀ ht, le_rfl⟩
  have hprices := hc z hz U
    (fun e he => ⟨(hmember e he).1, (hmember e he).2.1, (hmember e he).2.2.1, (hmember e he).2.2.2, hOne⟩)
    (2 * ⌈A⌉₊) hdeg
  rw [arr_direct_pair_index]
  simpa only [U, mul_one] using hprices

end ChaosF.Proofs
