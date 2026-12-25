module
public import ChaosF.Section7.Proofs.W1NearClasses
public import ChaosF.Section7.Proofs.W1NearShellVolume
public import ChaosF.Section7.Proofs.W1NearPastBudget

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

theorem w1_near_actual_prices {N : ℕ} (L : Restart N) (z y u v w : ℝ)
    (hn : 0<N) (hτ : 0<scTau N) (hh : 0<L.I.h)
    (hz : 0<z) (hy : 0<y) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hd : v≤4*dPlus L.I.h N) (hcap : u≤max (4*y/scTau N) (16*logScale N^2+16)) :
    let A := charge N/z^2
    let θ := min (charge N*scTau N/(y^2*u)) (charge N*scTau N^2/y^3)
    let B := charge N/(v*w)
    let m := (N:ℝ)*scTau N*z^2
    let Y := (N:ℝ)*arr_tube_vol N y u
    let lam := (N:ℝ)*L.I.h*v^2*(w*min 1 (w^3))
    0≤A ∧ 0≤θ ∧ 0≤B ∧ 0≤m ∧ 0≤Y ∧ 0≤lam ∧
    A*m= scTau N ∧ θ*Y≤scTau N^2 ∧ B*lam≤4*L.sq ∧
    (scTau N*y^2*(u*min 1 (u^3)))≤(20+16*logScale N^2)*arr_tube_vol N y u := by
  intro A θ B m Y lam
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hq : 0<charge N := inv_pos.mpr hn'
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  have hm : 0≤m := by unfold m; positivity
  have hY : 0≤Y := mul_nonneg hn'.le (arr_tube_vol_nonneg hy.le u)
  have hl : 0≤lam := by unfold lam; positivity
  have H := w1_near_shell_volume N (scTau N) y u (16*logScale N^2+16) hn' hτ hy hu
    (by nlinarith only [sq_nonneg (logScale N)]) hcap
  obtain ⟨hθ,hθY,hvol⟩ := H
  have hAm : A*m=scTau N := by unfold A m charge; field_simp <;> ring
  have hBl : B*lam=L.I.h*v*min 1 (w^3) := by unfold B lam charge; field_simp <;> ring
  have hdp : L.I.h*dPlus L.I.h N=L.sq := by
    unfold dPlus Restart.sq
    have hNh : 0<(N:ℝ)*L.I.h := mul_pos hn' hh
    rw [Real.rpow_neg hNh.le,←Real.sqrt_eq_rpow]
    have hsqrt := Real.sq_sqrt hNh.le
    have hpos := Real.sqrt_pos.mpr hNh
    have hpos' : 0≤L.I.h*(Real.sqrt ((N:ℝ)*L.I.h))⁻¹ := by positivity
    have hp : 0≤charge N*L.I.h := by positivity
    apply (sq_eq_sq₀ hpos' (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hp]
    unfold charge
    field_simp <;> ring
    simpa only [mul_comm (N:ℝ) L.I.h] using hsqrt.symm
  refine ⟨hA,hθ,hB,hm,hY,hl,hAm,hθY,?_ ,?_⟩
  · rw [hBl]
    calc
      _ ≤ L.I.h*v := mul_le_of_le_one_right (by positivity) (min_le_left _ _)
      _ ≤ L.I.h*(4*dPlus L.I.h N) := mul_le_mul_of_nonneg_left hd hh.le
      _ = _ := by rw [←hdp]; ring
  · change _≤(20+16*logScale N^2)*(if y≤scTau N then scTau N*y^2*min 1 (u^4) else y^3)
    refine hvol.trans_eq ?_
    ring

end ChaosF.Proofs
