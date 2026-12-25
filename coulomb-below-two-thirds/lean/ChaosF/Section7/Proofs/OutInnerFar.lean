module

public import ChaosF.Section4.Proofs.MissContinuous

/-! Exterior force differences on a closed contact list. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset

private lemma out_inner_exterior_split {N : ℕ} (I : Step N) (E : Env)
    (Z : ℝ → Config N) (K : Pos → Pos) (back : Bool) (S : Finset (Fin N)) {i : Fin N}
    (hi : i ∈ S) :
    (∑ j ∈ univ.erase i, I.fdiff E Z K back i j) =
      (∑ j ∈ S.erase i, I.fdiff E Z K back i j) + I.miss E Z K back S i := by
  unfold Step.miss
  rw [erase_eq_of_notMem (show i ∉ Sᶜ by simpa using hi)]
  change _ = _ + ∑ j ∈ Sᶜ, I.fdiff E Z K back i j
  apply add_right_cancel (b := I.fdiff E Z K back i i)
  rw [sum_erase_add _ _ (mem_univ i), add_right_comm, sum_erase_add _ _ hi,
    sum_add_sum_compl]

theorem out_inner_far {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (_hN : 2 ≤ N) (hh : 0 < I.h)
    (hd : 0 < I.d) (_he : 0 < E.ε N) (χ : ℝ → ℝ) (_hχ : RadialCutoff χ)
    (Z : ℝ → Config N) (_hZ : E.Solution Z) (back : Bool) (S : Finset (Fin N))
    (Λ δ Cs : ℝ) (m₁ : ℕ) (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : 2 * δ ≤ I.d / 4)
    (hd0 : 0 ≤ δ) (hΛ : 0 ≤ Λ) (hCs : 0 < Cs)
    (hSec : ∀ i l : Fin N,
      (∀ u ∈ Icc I.a I.b, ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ δ) →
      (∀ u ∈ Icc I.a I.b, ‖(Z u l).1 - (I.ref E Z back u l).1‖ ≤ δ) →
        I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i l ≤ Cs * δ * ∫ u in I.a..I.b,
          charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u l).1‖ ^ 3)
    (i : Fin N) (hi : i ∈ S)
    (hmiss : I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i ≤
      I.h * (charge N / I.d ^ 2 + I.h)) :
    (∑ j ∈ univ.erase i, I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i j) ≤
      (1 + Cs * Λ) * (I.h * (I.h + a0 I.d N)) := by
  let K := outForce χ E.ζ (E.ε N) I.d
  let R (j : Fin N) (u : ℝ) :=
    charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ ^ 3
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hR (j : Fin N) (u : ℝ) : 0 ≤ R j u :=
    div_nonneg hq (pow_nonneg (hd.le.trans (le_max_left _ _)) 3)
  have hcont (j : Fin N) : ContinuousOn (R j) (Icc I.a I.b) := by
    have hX (j : Fin N) : ContinuousOn (fun u => (I.ref E Z back u j).1) (Icc I.a I.b) :=
      continuous_fst.comp_continuousOn (miss_ref_cont I E Z hE ht back j)
    exact continuousOn_const.div ((continuousOn_const.sup ((hX i).sub (hX j)).norm).pow 3)
      (fun u _ => (pow_pos (hd.trans_le (le_max_left _ _)) 3).ne')
  have hrow : (∑ j ∈ S.erase i, ∫ u in I.a..I.b, R j u) ≤ Λ * (I.h * charge N / I.d ^ 3) := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_univ _))
      (fun j _ _ => intervalIntegral.integral_nonneg ht.order (fun u _ => hR j u))).trans ?_
    rw [← intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable_of_Icc ht.order)]
    exact (hlist.rows i hi).2 back
  have hkeep : (∑ j ∈ S.erase i, I.fdiff E Z K back i j) ≤ Cs * δ * (Λ * (I.h * charge N / I.d ^ 3)) := by
    calc
      _ ≤ ∑ j ∈ S.erase i, Cs * δ * ∫ u in I.a..I.b, R j u :=
        sum_le_sum fun j hj => hSec i j (fun u hu => hlist.error i hi u hu back)
          (fun u hu => hlist.error j (mem_erase.mp hj).2 u hu back)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hrow (mul_nonneg hCs.le hd0)
  have hδd : δ ≤ I.d := by linarith
  have hcoef : 0 ≤ Cs * Λ := mul_nonneg hCs.le hΛ
  have hcore : 0 ≤ scD N * likelihoodScale N ^ (1 / 3 : ℝ) :=
    mul_nonneg (by unfold scD; positivity)
      (Real.rpow_nonneg (by unfold likelihoodScale; positivity) _)
  have hqbound : 0 ≤ I.h * charge N / I.d^3 := by positivity
  rw [out_inner_exterior_split I E Z K back S hi]
  calc
    _ ≤ Cs * δ * (Λ * (I.h * charge N / I.d ^ 3)) + I.h * (charge N / I.d ^ 2 + I.h) :=
      add_le_add hkeep hmiss
    _ ≤ Cs * I.d * (Λ * (I.h * charge N / I.d ^ 3)) + I.h * (charge N / I.d ^ 2 + I.h) :=
      add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδd hCs.le)
        (mul_nonneg hΛ hqbound)) _
    _ = (Cs * Λ) * (I.h * (charge N / I.d ^ 2)) + I.h * (charge N / I.d ^ 2 + I.h) := by
      field_simp [hd.ne']
    _ ≤ _ := by
      have hbase : I.h * (charge N / I.d ^ 2) ≤ I.h * (I.h + a0 I.d N) := by
        apply mul_le_mul_of_nonneg_left _ hh.le
        unfold a0
        linarith
      have hbase' : I.h * (charge N / I.d ^ 2 + I.h) ≤ I.h * (I.h + a0 I.d N) := by
        apply mul_le_mul_of_nonneg_left _ hh.le
        unfold a0
        linarith
      rw [add_comm 1, add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hbase hcoef) hbase'

end ChaosF.Proofs
