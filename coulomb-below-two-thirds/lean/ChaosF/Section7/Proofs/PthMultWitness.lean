module

public import ChaosF.Section7.Proofs.PthMultDwell
public import ChaosF.Section7.Proofs.PthCompareSymm

/-! # Localising a change of the multiplier to a factor in either row -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

theorem pth_mult_reg_reverse (S : Finset (Fin N)) (K e : ℝ) (i j : Fin N)
    (hr : RegPair F L Z K e S i j) : RegPair F L Z K e S j i := by
  refine ⟨⟨hr.small.2,hr.small.1⟩,?_,?_⟩
  · intro back
    simpa only [ratio_pr_symm L.I F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j)]
      using hr.direct back
  · intro r hr' k hk hkj hki back t ht
    have hmem : r ∈ ({i, j} : Finset (Fin N)) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using hr'
    exact hr.third r hmem k hk hki hkj back t ht

theorem pth_mult_witness (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hp : F.P.Ok) (hsmall : Cf * scTau N^2 ≤ 1/16)
    (i j : Fin N) (hne : mu F L Z false i j ≠ mu F L Z true i j) :
    ∃ a, ∃ k ∈ (Finset.univ.erase i).erase j, Chg F L a (Z (L.I.from' a)) 64 i k ∨
      Chg F L a (Z (L.I.from' a)) 64 j k := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  by_contra h
  have hone (a : Bool) : mu F L Z a i j = 1 := by
    unfold mu Pred.mult
    apply Finset.prod_eq_one
    intro k hk
    have ha (l : Fin N) (hl : ¬ Chg F L a (Z (L.I.from' a)) 64 l k) :
        F.P.χ (gz 2 N * F.Lrow (L.I.from' a) (Z (L.I.from' a)) l k) = 1 := by
      apply hp.χ.inner
      exact le_of_not_ge fun h' => hl (pth_mult_detect F _ _ P Bs T pad Cf cf (hF a) hp hR hτ
        hsmall l k h')
    rw [ha i (fun hc => h ⟨a,k,hk,.inl hc⟩), ha j (fun hc => h ⟨a,k,hk,.inr hc⟩), one_mul]
  exact hne ((hone false).trans (hone true).symm)

end ChaosF.Proofs
