module
public import ChaosF.Section7.Proofs.SignedActualNearBernstein
public import ChaosF.Section7.Proofs.SignedNearMomentScale
public import ChaosF.Section7.Proofs.SignedColourCapScale

@[expose] public section
namespace ChaosF.S7
open S6

/-- Translate the physical Bernstein parameters into the linear and
square impulse units. This handles the same replacement variance for
both objectives and for the clipped-source flags. -/
theorem signed_near_tail_thresholds (C : ℝ) (hC : 0 < C) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → 1 ≤ N → ∀ L : Restart N, L.Outer →
      let b := (N:ℝ)^(-0.09:ℝ)
      let q := charge N
      let h := L.I.h
      let A := L.sq
      let p := T0 L
      let B := q/scRf N^2
      ∀ W H t V D : ℝ, (N:ℝ)*scTau N^5*ff N ≤ W → 1 ≤ H →
        0 ≤ t → t*H^2 ≤ C*(logScale N)^m*pPlus h N →
        0 ≤ V → 0 ≤ D →
        V ≤ H^2*(q*h*W*(W*h*b^2+B)) →
        D ≤ H*(W*q*h*b+B*p) →
      let E := Real.sqrt (2*V*t)+2*D*t/3
      E ≤ 4*W*A ∧ p*E ≤ 4*W*A^2 := by
  obtain ⟨N₀,h₀⟩ := signed_actual_near_bernstein C hC m
  refine ⟨N₀,?_⟩
  intro N hN₀ hN L hL
  dsimp only
  intro W H t V D hW hH ht htC hV hD hV' hD'
  let b := (N:ℝ)^(-0.09:ℝ)
  let q := charge N
  let h := L.I.h
  let A := L.sq
  let p := T0 L
  let B := q/scRf N^2
  let V' := H^2*(q*h*W*(W*h*b^2+B))
  let D' := H*(W*q*h*b+B*p)
  obtain ⟨hLin,hRoot,hLin₂,hRoot₂⟩ := h₀ hN₀ hN L hL W H t hW hH ht htC
  change t*D'≤2*W*A at hLin
  change Real.sqrt (t*V')≤Real.sqrt 2*W*A at hRoot
  change p*(t*D')≤2*W*A^2 at hLin₂
  change p*Real.sqrt (t*V')≤Real.sqrt 2*W*A^2 at hRoot₂
  have hA : 0≤A := Real.sqrt_nonneg _
  have hp : 0≤p := by unfold p T0 scGam powScale; positivity
  have hL₁ : t*D≤2*W*A := (mul_le_mul_of_nonneg_left hD' ht).trans hLin
  have hL₂ : p*(t*D)≤2*W*A^2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' ht) hp).trans hLin₂
  have hroot : Real.sqrt (2*V*t) ≤ Real.sqrt 2*Real.sqrt (t*V') := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.sqrt_le_sqrt (by calc
      2*V*t = 2*(t*V) := by ring
      _ ≤ _ := by gcongr)
  have hS₁ : Real.sqrt (2*V*t)≤2*W*A := by
    refine hroot.trans ((mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [←mul_assoc,←mul_assoc,Real.mul_self_sqrt (by norm_num)]
  have hS₂ : p*Real.sqrt (2*V*t)≤2*W*A^2 := by
    refine (mul_le_mul_of_nonneg_left hroot hp).trans ?_
    rw [show p*(Real.sqrt 2*Real.sqrt (t*V'))=Real.sqrt 2*(p*Real.sqrt (t*V')) by ring]
    refine (mul_le_mul_of_nonneg_left hRoot₂ (Real.sqrt_nonneg _)).trans_eq ?_
    rw [←mul_assoc,←mul_assoc,Real.mul_self_sqrt (by norm_num)]
  change Real.sqrt (2*V*t)+2*D*t/3 ≤ _ ∧ p*(Real.sqrt (2*V*t)+2*D*t/3) ≤ _
  constructor
  · nlinarith [mul_nonneg ht hD]
  · nlinarith [mul_nonneg hp (mul_nonneg ht hD)]

end ChaosF.S7
