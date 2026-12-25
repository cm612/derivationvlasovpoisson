module
public import ChaosF.Section7.Proofs.SignedNearLogMargins
public import ChaosF.Section7.Proofs.SignedNearBernsteinArithmetic

@[expose] public section
namespace ChaosF.S7
open S6

/-- Actual near-impulse envelope costs, including a logarithmically
bounded multiplier for the dyadic class count and constants. The smallest
tree mass suffices for all four choices of placement mass. -/
theorem signed_actual_near_bernstein (C : ℝ) (hC : 0 < C) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → 1 ≤ N → ∀ L : Restart N, L.Outer →
      let y := (N:ℝ)^(-0.09:ℝ)
      let q := charge N
      let h := L.I.h
      let A := L.sq
      let Γ := scGam N
      let B := q/scRf N^2
      ∀ W H t : ℝ, (N:ℝ)*scTau N^5*ff N ≤ W → 1 ≤ H →
        0 ≤ t → t*H^2 ≤ C*(logScale N)^m*pPlus h N →
      let D := H*(W*q*h*y+B*(Γ*A))
      let V := H^2*(q*h*W*(W*h*y^2+B))
      t*D ≤ 2*W*A ∧ Real.sqrt (t*V) ≤ Real.sqrt 2*W*A ∧
        (Γ*A)*(t*D) ≤ 2*W*A^2 ∧ (Γ*A)*Real.sqrt (t*V) ≤ Real.sqrt 2*W*A^2 := by
  obtain ⟨N₀,h₀⟩ := signed_near_log_margins C 1 hC (by norm_num) m
  refine ⟨N₀,?_⟩
  intro N hN₀ hN L hOut
  dsimp only
  intro W H t hW hH ht ht'
  have hX : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hX₀ : (0:ℝ) < N := by linarith
  have hG : 1 ≤ scGam N := by
    change 1 ≤ (N:ℝ)^(108819*eta)
    exact Real.one_le_rpow hX (by norm_num [eta])
  have hh : 0 < L.I.h := by rw [hOut.1]; unfold sch1 powScale; positivity
  have hW₀ : 0 < W := by
    apply lt_of_lt_of_le _ hW
    unfold ff scTau scRf powScale
    positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  obtain ⟨hB,hD,hV⟩ := h₀ hN₀ hN L hOut (t*H^2) (by positivity) ht'
  let G := scGam N
  let A := L.sq
  let q := charge N
  let h := L.I.h
  let B := q/scRf N^2
  let y := (N:ℝ)^(-0.09:ℝ)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAq : A^2=q*h := Real.sq_sqrt (mul_nonneg hq hh.le)
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  obtain ⟨hL,hS,hL₂,hS₂⟩ := signed_near_bernstein_arithmetic W B q h y A G (t*H^2)
    hW₀ hB₀ hq hh.le hy hA hG (by positivity) hAq hD hV
    ((hB.trans (by simpa only [one_mul] using hW)))
  let d := W*q*h*y+B*(G*A)
  let v := q*h*W*(W*h*y^2+B)
  have hdd : t*(H*d) ≤ (t*H^2)*d := by
    rw [←mul_assoc]
    have hH₀ : 0≤H := by linarith
    have hHH : H≤H^2 := by nlinarith [mul_nonneg hH₀ (sub_nonneg.mpr hH)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHH ht)
      (add_nonneg (by positivity) (by positivity))
  have hs : t*(H^2*v) = (t*H^2)*v := by ring
  change t*(H*d) ≤ _ ∧ Real.sqrt (t*(H^2*v)) ≤ _ ∧
    (G*A)*(t*(H*d)) ≤ _ ∧ (G*A)*Real.sqrt (t*(H^2*v)) ≤ _
  rw [hs]
  exact ⟨hdd.trans hL,hS,(mul_le_mul_of_nonneg_left hdd (by positivity)).trans hL₂,hS₂⟩

end ChaosF.S7
