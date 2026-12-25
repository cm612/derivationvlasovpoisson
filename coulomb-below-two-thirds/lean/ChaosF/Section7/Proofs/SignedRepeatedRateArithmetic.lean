module
public import ChaosF.Section7.Proofs.SignedImpulseRates
public import ChaosF.Section7.Proofs.SignedTupleScales

@[expose] public section
namespace ChaosF.S7
open S6

/-- The mixed near-visit and near-suffix replacement means both cost
the first tree mass times the impulse unit. The same coarse margin
pays the concentration term with the original clipping cap. -/
theorem signed_first_repeated_rate_arithmetic {N : ℕ} (L : Restart N) (hL : L.Outer)
    (hN : 2  ≤  N) :
    let n := (N:ℝ)
    let q := charge N
    let τ := scTau N
    let R := scRf N
    let A := L.sq
    let B := q/R^2
    let Γ := scGam N
    let W := n*τ^3
    ∀ u v j s C : ℝ, 0 ≤ u → 0 ≤ v → 0  ≤  j → 0  ≤  s → 0 ≤ C →
      u ≤ C*q*R^2 → v ≤ C*q^2*τ → j  ≤  C*τ*R^2 → s  ≤  C*q*τ^2 →
      (n^3*B*(u*s)  ≤  C^2*W*A ∧ n^3*B*(v*j)  ≤  C^2*W*A) ∧
      (∀ t : ℝ, 0 ≤ t → t*Γ^2*B ≤ W → t*B*(Γ*A) ≤ W*A) := by
  dsimp only
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx₀ : (0:ℝ)<N := by linarith
  have hq : 0<charge N := by unfold charge; positivity
  have hτ : 0<scTau N := by unfold scTau powScale; positivity
  have hR : 0<scRf N := by unfold scRf powScale; positivity
  have hA : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hΓ : 1 ≤ scGam N := by
    change 1 ≤ (N:ℝ)^(108819*eta)
    exact Real.one_le_rpow hx (by norm_num [eta])
  have hgg : gg N ≤ 1 := by
    unfold gg charge scTau scRf powScale
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hx₀.le,
      ←Real.rpow_add hx₀,←Real.rpow_sub hx₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num [eta])
  have hgg₀ : 0<gg N := by unfold gg; positivity
  have hh : 0<L.I.h := by rw [hL.1]; unfold sch1 powScale; positivity
  have hAs : 0<L.sq := by unfold Restart.sq; positivity
  have hΓ₀ : 0<scGam N := by linarith
  obtain ⟨_,_,_,_,hsmall⟩ := signed_impulse_rate_margins L hL (show 1 ≤ N by omega)
  have hNdec : (N:ℝ)^(-0.01:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hq' := (div_le_iff₀ (by positivity : 0<scTau N*gg N*L.sq)).mp (hsmall.trans hNdec)
  rw [one_mul] at hq'
  have hqA : charge N ≤ scTau N*L.sq := by
    calc
      _  ≤  scGam N*charge N := le_mul_of_one_le_left hq.le hΓ
      _  ≤  _ := hq'
      _  ≤  _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hτ.le hgg) hA
  intro u v j s C hu hv hj hs hC hu' hv' hj' hs'
  have he₁ : (N:ℝ)^3*(charge N/scRf N^2)*((C*charge N*scRf N^2)*(C*charge N*scTau N^2)) =
      C^2*((N:ℝ)*scTau N^2*charge N) := by unfold charge; field_simp
  have he₂ : (N:ℝ)^3*(charge N/scRf N^2)*((C*charge N^2*scTau N)*(C*scTau N*scRf N^2)) =
      C^2*((N:ℝ)*scTau N^2*charge N) := by unfold charge; field_simp
  have hRate : C^2*((N:ℝ)*scTau N^2*charge N)  ≤  C^2*((N:ℝ)*scTau N^3)*L.sq := by
    calc
      _  ≤  C^2*((N:ℝ)*scTau N^2*(scTau N*L.sq)) := by gcongr
      _ = _ := by ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul hu' hs' hs (by positivity)) (by positivity)).trans
      (he₁.le.trans hRate)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul hv' hj' hj (by positivity)) (by positivity)).trans
      (he₂.le.trans hRate)
  · intro t ht ht'
    have hΓ₂ : scGam N ≤ scGam N^2 := by nlinarith [mul_nonneg hΓ₀.le (sub_nonneg.mpr hΓ)]
    calc
      _ = (t*scGam N*(charge N/scRf N^2))*L.sq := by ring
      _  ≤  (t*scGam N^2*(charge N/scRf N^2))*L.sq := by gcongr
      _  ≤  _ := mul_le_mul_of_nonneg_right ht' hA

end ChaosF.S7
