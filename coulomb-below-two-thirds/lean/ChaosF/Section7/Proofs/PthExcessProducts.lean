module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.RestoreProfiles

/-! # Product differences for suffix multipliers and markers -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_excess_products {N : ℕ} (i j : Fin N) (f g : Fin N → Fin N → ℝ)
    (hf : ∀ i k, f i k ∈ Icc (0 : ℝ) 1) (hg : ∀ i k, g i k ∈ Icc (0 : ℝ) 1) :
    |(∏ k ∈ (Finset.univ.erase i).erase j, f i k * f j k) -
      ∏ k ∈ (Finset.univ.erase i).erase j, g i k * g j k| ≤
      ∑ k ∈ (Finset.univ.erase i).erase j, (|f i k - g i k| + |f j k - g j k|) := by
  have hunit {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      a * b ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  refine (restore_prod_diff _ (fun k => f i k * f j k) (fun k => g i k * g j k)
    (fun k _ => hunit (hf i k) (hf j k)) (fun k _ => hunit (hg i k) (hg j k))).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [show f i k * f j k - g i k * g j k =
    (f i k - g i k) * f j k + g i k * (f j k - g j k) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hf j k).1, abs_of_nonneg (hg i k).1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hf j k).2)
    (mul_le_of_le_one_left (abs_nonneg _) (hg i k).2)

theorem pth_excess_mk {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (hp : F.P.Ok) {Λ : ℝ} (ho : L.Ok F Λ) (i j : Fin N) :
    |mk F L Z false i j - mk F L Z true i j| ≤
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (|F.mw L.I.a (Z L.I.a) L.Em i k - F.mw L.I.b (Z L.I.b) L.Em i k| +
          |F.mw L.I.a (Z L.I.a) L.Em j k - F.mw L.I.b (Z L.I.b) L.Em j k|) := by
  let f := fun r k => F.mw L.I.a (Z L.I.a) L.Em r k
  let g := fun r k => F.mw L.I.b (Z L.I.b) L.Em r k
  have hmw (s : ℝ) (r k : Fin N) : F.mw s (Z s) L.Em r k ∈ Icc (0 : ℝ) 1 :=
    pi_markerW_bounds L.Em ho.em_mem F.P.ωm hp.ωm.2.1 F.P.ψm hp.ψm.nonneg hp.ψm.one
      (fun t => (F.rel s (Z s) r k t).1) (scRf N) F.α F.θ
  have hunit {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : 1 - w ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩
  have h := pth_excess_products i j (fun r k => 1 - f r k) (fun r k => 1 - g r k)
    (fun r k => hunit (hmw L.I.a r k)) (fun r k => hunit (hmw L.I.b r k))
  have habs (a b : ℝ) : |1 - a - (1 - b)| = |a - b| := by
    rw [show 1 - a - (1 - b) = b - a by ring, abs_sub_comm]
  simpa only [habs, mk, Pred.mark, Step.from', Bool.false_eq_true, ite_true, ite_false, f, g] using h

theorem pth_excess_mu {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (hp : F.P.Ok) (i j : Fin N) :
    |mu F L Z false i j - mu F L Z true i j| ≤
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (|F.P.χ (gz 2 N * F.Lrow L.I.a (Z L.I.a) i k) - F.P.χ (gz 2 N * F.Lrow L.I.b (Z L.I.b) i k)| +
          |F.P.χ (gz 2 N * F.Lrow L.I.a (Z L.I.a) j k) - F.P.χ (gz 2 N * F.Lrow L.I.b (Z L.I.b) j k)|) := by
  exact pth_excess_products i j
    (fun r k => F.P.χ (gz 2 N * F.Lrow L.I.a (Z L.I.a) r k))
    (fun r k => F.P.χ (gz 2 N * F.Lrow L.I.b (Z L.I.b) r k))
    (fun _ _ => hp.χ.range _) (fun _ _ => hp.χ.range _)

end ChaosF.Proofs
