module

public import ChaosF.Section9.Proofs.LngBCompareLift
public import ChaosF.Section9.Proofs.LngBComparePoint
public import ChaosF.Section9.Proofs.LngBCompareReverseBlock

/-! # The reverse comparison over the aligned long block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set MeasureTheory

theorem lngB_compare_reverse (T pad Cf cf : ℝ) (P : Pm) (hp : 1 ≤ P.CR) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        E.T = T → Over pad Cf cf r E R Z te g D → scBigH N / 2 ≤ blockLen E.T N →
        ∀ B : Finset (Fin N), (B.card : ℝ) ≤ P.CR * likelihoodScale N →
          let F := fun u => lngB_compare_reverse_row E (D.γ u) (oldU R E Z te D u) B
          IntervalIntegrable F volume 0 D.tf ∧
            (∫ u in (0 : ℝ)..D.tf, F u) ≤
              4 * (3 * (P.CR * likelihoodScale N) * (N : ℝ) ^ (-(1 / 100 : ℝ)) +
                (N : ℝ) ^ (-c) * likelihoodScale N) * sc xT N := by
  have hp' : 0 < P.CR := zero_lt_one.trans_le hp
  obtain ⟨c, hc, N₀, hBlock⟩ := lngB_compare_reverse_block T pad Cf cf r hr P.CR hp'
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN₀ hN E R Z te g D hT ho hlow B hB F
  let K := 3 * (P.CR * likelihoodScale N) * (N : ℝ) ^ (-(1 / 100 : ℝ)) +
    (N : ℝ) ^ (-c) * likelihoodScale N
  have hK : 0 ≤ K := by
    have hl : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    dsimp only [K]
    positivity
  let G := fun l v => lngB_compare_reverse_row E (Z v) (R.U E Z te l) B
  have hG (l : ℕ) : ContinuousOn (G l) (Icc 0 te) :=
    (lngB_compare_rev_cont hN E ho.good.cut Z ho.sol (R.U E Z te l) B).continuousOn
  have hb (l : ℕ) (hl : l < nSteps (blockLen E.T N) te) (_hg : l / longN E.T N = g)
      (_ha : D.t₀ ≤ startOf (blockLen E.T N) l) (_hb : endOf (blockLen E.T N) te l ≤ D.t₀ + D.tf) :
      (∫ u in startOf (blockLen E.T N) l..endOf (blockLen E.T N) te l, G l u) ≤ K * scBigH N := by
    have hte : te ∈ Icc 0 T := by simpa only [hT] using ho.te_mem
    have hl' : l < nSteps (blockLen T N) te := by simpa only [hT] using hl
    have h := hBlock E ho.good hT N hN₀ hN Z ho.sol te hte R ho.valid l hl' B hB
    simpa only [G, K, ← hT] using h
  have h := lngB_compare_lift hN ho hlow G hG K hK hb
  have hγ : D.γ = fun u => Z (D.t₀ + u) := by rw [ho.eq]; rfl
  change IntervalIntegrable (fun u => lngB_compare_reverse_row E (D.γ u) (oldU R E Z te D u) B)
      volume 0 D.tf ∧
    (∫ u in (0 : ℝ)..D.tf, lngB_compare_reverse_row E (D.γ u) (oldU R E Z te D u) B) ≤
      4 * K * sc xT N
  rw [hγ]
  exact h

end ChaosF.Proofs
