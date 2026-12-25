module

public import ChaosF.Section7.Proofs.PthShortPair
public import ChaosF.Section4.Proofs.PointwiseDev
public import ChaosF.Section7.Proofs.PthCompareSum

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

private theorem pth_short_total_integral {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    {s t : ℝ} (hst : s ≤ t) (f : Fin N → Fin N → ℝ → ℝ)
    (hf : ∀ i j, ContinuousOn (f i j) (Icc s t)) :
    ContinuousOn (fun u => pth_total S Q (fun i j => f i j u)) (Icc s t) ∧
    (∫ u in s..t, pth_total S Q (fun i j => f i j u)) =
      pth_total S Q (fun i j => ∫ u in s..t, f i j u) := by
  have hrow i : ContinuousOn (fun u => ∑ j ∈ (S.erase i).filter (Q i), f i j u) (Icc s t) :=
    continuousOn_finsetSum _ fun j _ => hf i j
  unfold pth_total
  refine ⟨continuousOn_finsetSum _ fun i _ => hrow i, ?_⟩
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hrow i).intervalIntegrable_of_Icc hst)]
  exact Finset.sum_congr rfl fun i _ =>
    intervalIntegral.integral_finsetSum (fun j _ => (hf i j).intervalIntegrable_of_Icc hst)

/-- Integrate the pointwise weighted omitted-source bound over the step. -/
theorem pth_short_integral {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hZ : F.E.Solution Z) (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (W : Fin N → Fin N → ℝ) (B : ℝ) (hB : 0 ≤ B) (a : Bool)
    (hb : ∀ u ∈ Icc L.I.a L.I.b,
      (∑ k ∈ Sᶜ, pth_total S Q (fun i j => W i j * (charge N * pth_short_diff F L Z a i k u))) ≤ B) :
    pth_total S Q (fun i j => W i j * ∑ k ∈ Sᶜ, L.I.fdiff F.E Z (F.E.K N) a i k) ≤
      L.I.h * B := by
  let f (k i j : Fin N) (u : ℝ) := W i j * (charge N * pth_short_diff F L Z a i k u)
  have hfc k i j : ContinuousOn (f k i j) (Icc L.I.a L.I.b) := by
    obtain ⟨hp, hr⟩ := pointwise_pair_cont hE hN L.I ht Z hZ a i k
    exact continuousOn_const.mul (continuousOn_const.mul (hp.sub hr).norm)
  have hF k := pth_short_total_integral S Q ht.order (f k) (hfc k)
  have hf : ContinuousOn (fun u => ∑ k ∈ Sᶜ, pth_total S Q (fun i j => f k i j u))
      (Icc L.I.a L.I.b) := continuousOn_finsetSum _ fun k _ => (hF k).1
  have hswap :
      (∫ u in L.I.a..L.I.b, ∑ k ∈ Sᶜ, pth_total S Q (fun i j => f k i j u)) =
        pth_total S Q (fun i j => W i j * ∑ k ∈ Sᶜ, L.I.fdiff F.E Z (F.E.K N) a i k) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hF k).1.intervalIntegrable_of_Icc ht.order)]
    simp_rw [fun k => (hF k).2]
    unfold pth_total
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ k ∈ Sᶜ, ∫ u in L.I.a..L.I.b, f k i j u) =
      W i j * ∑ k ∈ Sᶜ, L.I.fdiff F.E Z (F.E.K N) a i k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul (W i j) _
  rw [← hswap]
  calc
    _ ≤ ∫ _u in L.I.a..L.I.b, B := intervalIntegral.integral_mono_on ht.order
      (hf.intervalIntegrable_of_Icc ht.order) intervalIntegrable_const hb
    _ = (L.I.b - L.I.a) * B := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht.length hB

end ChaosF.Proofs
