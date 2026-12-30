module

public import ChaosF.Section9.Proofs.LngBInhData
public import ChaosF.Section9.Proofs.LongVelBridge
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.EnvVel

/-! # The fixed-set form of the signed work -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

lemma lngB_score_members {N : ℕ} (A : Finset (Fin N)) {u : ℝ} (hu : 0 ≤ u) :
    Sparse.members A (fun _ => 0) u = A := by
  simp [Sparse.members, hu]

lemma lngB_score_data {N : ℕ} {ζ : ℝ → ℝ} {P : Work.Pars} {A : Finset (Fin N)}
    {γ : ℝ → Config N} {t C : ℝ} {e : Fin N → ℝ}
    (h : Work.Data ζ P (1/10000) C 3 A e γ t) :
    Work.Data ζ P (1/10000) C 3 A (fun _ => 0) γ t := by
  refine ⟨h.pos,h.poly,h.card,h.small,h.horizon,h.system,h.box,h.exterior,?_,h.outside,h.outside_small⟩
  refine le_trans (le_of_eq ?_) h.exterior
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.horizon.1]
  intro u hu
  dsimp only
  rw [lngB_score_members A hu.1]

lemma lngB_score_set {N : ℕ} (E : Env) (D : Block N) (A : Finset (Fin N))
    (hζ : D.ζ = E.ζ) (hβ : D.β = E.β) (ht : 0 ≤ D.tf) :
    setWork E D A = Work.ZB D.ζ (lngB_inh_par D) A (fun _ => 0) D.γ D.tf
      (fun u z => E.s (D.t₀ + u) z) := by
  rw [setWork_eq_vel]
  unfold Work.ZB Work.pairs
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro u hu
  dsimp only
  rw [lngB_score_members A hu.1]
  unfold pairSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_comm]
  simp only [pairS, lngB_inh_par, Env.K, Env.ε, Block.ε, hζ, hβ]

end ChaosF.Proofs
