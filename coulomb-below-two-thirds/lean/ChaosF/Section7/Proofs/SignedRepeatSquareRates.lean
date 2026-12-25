module
public import ChaosF.Section7.Proofs.SignedRepeatedRateArithmetic
public import ChaosF.Section7.Proofs.SignedTupleScales

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The smallest placement budget also controls the diagonal
second-moment tail at the outer scales. -/
theorem signed_min_mass_le_diagonal (N : ℕ) (hN : 2 ≤ N) :
    (N:ℝ)*scTau N^5*ff N ≤ (N:ℝ)*scTau N^3*gg N := by
  have hx : (1:ℝ)≤N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx₀ : (0:ℝ)<N := by linarith
  have hf : ff N ≤ 1 := by
    unfold ff scTau scRf powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_mul_natCast hx₀.le,←Real.rpow_add hx₀,←Real.rpow_add hx₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num [eta])
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  calc
    _ = ((N:ℝ)*scTau N^3)*(scTau N^2*ff N) := by ring
    _ ≤ ((N:ℝ)*scTau N^3)*gg N := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (sq_nonneg _) hf).trans (signed_tau_sq_le_g N hN)) (by positivity)

/-- At the quadratic scale one may bound a squared suffix edge by the
unsquared suffix edge in the repeated-source term. The mixed first
moment pays the lost diagonal factor even after multiplication by the cap. -/
theorem signed_repeated_square_rates {N : ℕ} (L : Restart N) (hL : L.Outer) (hN : 2 ≤ N) :
    let n := (N:ℝ)
    let q := charge N
    let τ := scTau N
    let R := scRf N
    let A := L.sq
    let B := q/R^2
    let Γ := scGam N
    let W := n*τ^3*gg N
    let p := T0 L
    ∀ u v j h C : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ j → 0 ≤ h → 0 ≤ C →
      u ≤ C*q*R^2 → v ≤ C*q^2*τ → j ≤ C*τ*R^2 → h ≤ C*q*τ^2 →
      (p*(B*(n^3*(u*h))) ≤ C^2*W*A^2 ∧ p*(B*(n^3*(v*j))) ≤ C^2*W*A^2) ∧
      (∀ t : ℝ, 0 ≤ t → t*Γ^2*B ≤ W → p*(t*B*p) ≤ W*A^2) := by
  dsimp only
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : 0 < charge N := by unfold charge; positivity
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  have hg : 0 < gg N := by unfold gg scRf powScale; positivity
  have hp : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hA : 0 < L.sq := by
    unfold Restart.sq
    have hh : 0 < L.I.h := by rw [hL.1]; unfold sch1 powScale; positivity
    exact Real.sqrt_pos.2 (mul_pos hq hh)
  have hqN := (coarse_scale_bounds N hN).2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,hsmall⟩ := signed_impulse_rate_margins L hL (show 1 ≤ N by omega)
  have hr : scGam N*charge N ≤ scTau N*gg N*L.sq := by
    have hpow : (N:ℝ)^(-0.01:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    exact ((div_le_iff₀ (by positivity : 0 < scTau N*gg N*L.sq)).mp
      (hsmall.trans hpow)).trans_eq (one_mul _)
  intro u v j h C hu hv hj hh hC hU hV hJ hH
  have h₁ : T0 L*((charge N/scRf N^2)*((N:ℝ)^3*((C*charge N*scRf N^2)*(C*charge N*scTau N^2)))) =
      C^2*((N:ℝ)*scTau N^2)*L.sq*(scGam N*charge N) := by
    have hR : 0 < scRf N := by unfold scRf powScale; positivity
    calc
      _ = (C^2*((N:ℝ)*scTau N^2)*L.sq*(scGam N*charge N))*((N:ℝ)*charge N)^2 := by
        unfold T0
        field_simp <;> ring
      _ = _ := by rw [hqN,one_pow,mul_one]
  have h₂ : T0 L*((charge N/scRf N^2)*((N:ℝ)^3*((C*charge N^2*scTau N)*(C*scTau N*scRf N^2)))) =
      C^2*((N:ℝ)*scTau N^2)*L.sq*(scGam N*charge N) := by
    rw [←h₁]
    ring
  have hB : 0 ≤ charge N/scRf N^2 := by positivity
  have hrate : C^2*((N:ℝ)*scTau N^2)*L.sq*(scGam N*charge N) ≤
      C^2*((N:ℝ)*scTau N^3*gg N)*L.sq^2 :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring)
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hU hH hh (by positivity)) (by positivity)) hB) hp).trans (h₁.le.trans hrate)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hV hJ hj (by positivity)) (by positivity)) hB) hp).trans (h₂.le.trans hrate)
  · intro t _ ht
    unfold T0
    exact (show _ = (t*scGam N^2*(charge N/scRf N^2))*L.sq^2 by ring).le.trans
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

end ChaosF.S7
