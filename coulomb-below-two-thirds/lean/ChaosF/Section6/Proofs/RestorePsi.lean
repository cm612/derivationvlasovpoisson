module

public import ChaosF.Section6.Proofs.RestoreProfileWeights

@[expose] public section
namespace ChaosF.S6

open Set
open scoped NNReal

theorem restore_psi_triple (a a' b b' c c' : ℝ)
    (ha : a ∈ Icc (0:ℝ) 1) (ha' : a' ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hb' : b' ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) :
    |(a+(1-a)*b*c)-(a'+(1-a')*b'*c')| ≤
      |a-a'| + |b-b'| + b'* |c-c'| := by
  have he : (a+(1-a)*b*c)-(a'+(1-a')*b'*c') =
      (a-a')*(1-b*c)+(1-a')*(b-b')*c+(1-a')*b'*(c-c') := by ring
  have hbc : b*c ≤ 1 := (mul_le_of_le_one_right hb.1 hc.2).trans hb.2
  have hbc₀ : 0 ≤ b*c := mul_nonneg hb.1 hc.1
  have ha'₀ : 0 ≤ 1-a' := sub_nonneg.mpr ha'.2
  have ha'₁ : 1-a' ≤ 1 := by linarith [ha'.1]
  have h1 : |(a-a')*(1-b*c)| ≤ |a-a'| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hbc)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have h2 : |(1-a')*(b-b')*c| ≤ |b-b'| := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha'₀,abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_right (mul_nonneg ha'₀ (abs_nonneg _)) hc.2).trans
      (mul_le_of_le_one_left (abs_nonneg _) ha'₁)
  have h3 : |(1-a')*b'*(c-c')| ≤ b'* |c-c'| := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha'₀ hb'.1),mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hb'.1 (abs_nonneg _)) ha'₁
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

theorem restore_psi_weight (F : Pred) {N : ℕ} {L : ℝ≥0}
    (hP : F.P.Ok) (hL : LipschitzWith L F.P.φ)
    (R r : ℝ) (x y v w : Pos) (hR : 0 < R) (hr : 0 ≤ r)
    (hRf : R ≤ scYf N) (hRv : R ≤ scYv N) (hVU : scYv N ≤ scUv N)
    (hx : |‖x‖-r| ≤ 4*R) (hy : |‖y‖-r| ≤ 4*R)
    (hv : |‖v‖-‖w‖| ≤ 8*R) :
    |F.Psi N x v-F.Psi N y w| *(R+r) ≤ 168*(L:ℝ)*R := by
  let a := F.P.φ (‖x‖/scYf N)
  let a' := F.P.φ (‖y‖/scYf N)
  let b := F.P.φ (‖x‖/scYv N)
  let b' := F.P.φ (‖y‖/scYv N)
  let c := F.P.φ (‖v‖/scUv N)
  let c' := F.P.φ (‖w‖/scUv N)
  have hm := restore_psi_triple a a' b b' c c' (hP.φ.range _) (hP.φ.range _)
    (hP.φ.range _) (hP.φ.range _) (hP.φ.range _)
  have h₁ : |a-a'| *(R+r) ≤ 56*(L:ℝ)*R :=
    restore_position_cutoff_weight hP.φ hL R (scYf N) r ‖x‖ ‖y‖ hR hRf hr hx hy
  have h₂ : |b-b'| *(R+r) ≤ 56*(L:ℝ)*R :=
    restore_position_cutoff_weight hP.φ hL R (scYv N) r ‖x‖ ‖y‖ hR hRv hr hx hy
  have h₃ : b'* |c-c'| *(R+r) ≤ 56*(L:ℝ)*R :=
    restore_velocity_cutoff_weight hP.φ hL R (scYv N) (scUv N) r ‖y‖ ‖v‖ ‖w‖ hR hRv hVU hr hy hv
  change |(a+(1-a)*b*c)-(a'+(1-a')*b'*c')| *(R+r) ≤ _
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [add_mul,add_mul]
  linarith

end ChaosF.S6
