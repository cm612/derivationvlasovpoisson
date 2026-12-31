module

public import RieszChaos.ProofsB.SignCore.SgePathOuterLink
public import RieszChaos.ProofsB.SignCore.SgePathCompare
public import RieszChaos.ProofsB.SignCore.SgePathUpdate

@[expose] public section

open MeasureTheory Set Finset
open scoped Interval

namespace RieszChaos.ProofsB

open G

/-- The actual regularised force update. The separate assumptions give crude
jets for differentiation under the integral and relative-path closeness for
the uniform directional estimate. -/
theorem sge_path_force_update (e : SgePathStep) {α : ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N n W m : ℕ} (hN : 1 ≤ N) (hn : 0 < n)
    {κ' : ℝ} (hκ : 0 ≤ κ') {Φ : ℝ → ℝ → Phase → Phase} {s u : ℝ}
    (Z : Config N) (hu : 0 ≤ u) (huh : u ≤ signH row N)
    {C D A B : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hw : SgeStepWeights (sgeLabelWeight κ' row N Φ s Z) W C D)
    (hW : n*m + (n*m+1) ≤ W)
    (p : Fin N) (S : Finset (Fin N)) (hS : S ⊆ univ.erase p)
    (x : Config N) (a : Fin n → Fin N × {v : Phase // ‖v‖ ≤ 1})
    (P : ℝ → Config N → Phase) (Q : Fin N → ℝ → Config N → Phase)
    (F : PredictionScaledForceDerivInput α χ row N (e.radius row N) n)
    (hcF : ContDiff ℝ n (scaledPredictionQ α χ row N (e.radius row N)
      (signBPrime row N) (signH row N)))
    (hAF : ∀ j, 1 ≤ j → j ≤ n → F.C j * (2 : ℝ)^j * 9 ≤ A)
    (cap : Fin N → ℕ → ℝ)
    (hcap : ∀ q ∈ S, ∀ j ≤ n, 0 ≤ cap q j)
    (hjets : ∀ q ∈ S, SgePathTimeJets (fun y t =>
      sgePathOuter α χ row N (e.radius row N) (signBPrime row N) (signH row N)
        (P t y, Q q t y)) n u (cap q))
    (hP : ∀ t ∈ Icc 0 u, ContDiffAt ℝ n (P t) x)
    (hQ : ∀ q ∈ S, ∀ t ∈ Icc 0 u, ContDiffAt ℝ n (Q q t) x)
    (hleft : ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n →
      ∀ v : Fin j → Fin N × {v : Phase // ‖v‖ ≤ 1},
        ‖iteratedFDeriv ℝ j (P t) x (fun i => Pi.single (v i).1 (v i).2.val)‖ ≤
          (e.inputScale row N * B) * sgwAn (sgeLabelWeight κ' row N Φ s Z) m
            (insert p (sgeDirLabels v)))
    (hright : ∀ q ∈ S, ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n →
      ∀ v : Fin j → Fin N × {v : Phase // ‖v‖ ≤ 1},
        ‖iteratedFDeriv ℝ j (Q q t) x (fun i => Pi.single (v i).1 (v i).2.val)‖ ≤
          (e.inputScale row N * B) * sgwAn (sgeLabelWeight κ' row N Φ s Z) m
            (insert q (sgeDirLabels v)))
    (hcont : ∀ q ∈ S, ContinuousOn
      (fun t => predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q))
      (Icc 0 (signH row N)))
    (hclose : ∀ q ∈ S, ∀ t ∈ Icc 0 u, ∃ ε : ℝ,
      ‖P t x - Q q t x - scalePhase (signBPrime row N) (signH row N)
        (independentRel Φ s t (Z p) (Z q))‖ ≤ ε ∧
      signBPrime row N * ε * (predictionP row + 1) ≤ e.radius row N / 2) :
    ‖iteratedFDeriv ℝ n (fun y => freeScaled (signH row N) u (y p) +
      ∑ q ∈ S, sgePathKick (signBPrime row N) (signH row N) u (fun t =>
        sgePathOuter α χ row N (e.radius row N) (signBPrime row N) (signH row N)
          (P t y, Q q t y))) x (fun i => Pi.single (a i).1 (a i).2.val)‖ ≤
      (2 + (Fintype.card (OrderedFinpartition n) : ℝ) *
        ((A * e.outputScale row N) * B^n) * ((2*C)^n * D * C)) *
        sgwAn (sgeLabelWeight κ' row N Φ s Z) (n*m + (n*m+1)) (insert p (sgeDirLabels a)) := by
  let b := signBPrime row N
  let h := signH row N
  let l := e.radius row N
  let G := sgePathOuter α χ row N l b h
  let M (q : Fin N) (t : ℝ) := predictionMAt row N l Φ s t (Z p) (Z q)
  let H (q : Fin N) (t : ℝ) := sgePathOuterCost e row N A (M q t)
  have hb := signBPrime_pos' row hN
  have hh := signH_pos' row hN
  have hl : 0 < l := by cases e <;> first | exact signB_pos' row hN | exact hb
  have hD₀ := (linkD_pos row hN).le
  have hOut : 0 ≤ e.outputScale row N := by cases e <;> first | exact zero_le_one | exact hD₀
  have hLink : 0 ≤ e.linkScale row N := by
    cases e <;> first | exact zero_le_one | exact hD₀ | exact inv_nonneg.mpr hD₀
  have hMpos (q : Fin N) (t : ℝ) : 0 ≤ M q t :=
    zero_le_one.trans (predictionM_ge_one row hN hl _ _)
  have hG : ContDiff ℝ n G := by
    unfold G sgePathOuter
    exact (hcF.comp (contDiff_fst.sub contDiff_snd)).const_smul _
  have hHi (q : Fin N) (hq : q ∈ S) : IntervalIntegrable (H q) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    have hM' := (hcont q hq).mono (Icc_subset_Icc_right huh)
    exact hM'.const_mul _
  refine sge_path_update_graph hw hD hW hn hB hb hh hu huh p S hS x a
    P Q (fun _ => G) cap hcap hjets hP hQ (fun _ _ _ _ => hG.contDiffAt) hleft hright H
      (mul_nonneg hA hOut) hHi ?_ ?_ ?_
  · intro q _ t _
    exact mul_nonneg (mul_nonneg (mul_nonneg hA hOut) (mul_nonneg hLink
      (div_nonneg hb.le (Nat.cast_nonneg N)))) (hMpos q t)
  · intro q hq t ht j hj hjn
    obtain ⟨ε, hε, hle⟩ := hclose q hq t ht
    exact sge_path_outer_link e hrow hN hj hjn F (hcF.of_le (by exact_mod_cast hjn))
      (P t x, Q q t x) (by norm_num) (hMpos q t) (hAF j hj hjn)
      (sge_path_compare e row hrow hd hN hε hle)
  · intro q hq
    exact sge_path_outer_cost_integral e κ' hκ row hN Φ s Z
      (mem_erase.mp (hS hq)).1.symm hA hu huh (hcont q hq)

#print axioms sge_path_force_update

end RieszChaos.ProofsB
