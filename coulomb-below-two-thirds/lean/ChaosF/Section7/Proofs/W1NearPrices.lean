module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs

/-- The three dyadic mean prices in near_sum. The velocity exponent
min(1,u³) is the phase-volume factor; no negative power of speed
survives the matching count. -/
theorem w1_near_price_products (N h τ y u v w z : ℝ)
    (hN : 0<N) (hh : 0<h) (hτ : 0<τ) (hy : 0<y) (hu : 0<u)
    (hv : 0<v) (hw : 0<w) (hz : 0<z)
    (hd : v≤2*(N*h)^(-(1/2:ℝ))) :
    let q := N⁻¹
    let mz := N*τ*z^2
    let lam := N*h*v^2*w*min 1 (w^3)
    let Λ := N*τ*y^2*u*min 1 (u^3)
    let a := q/z^2
    let θ := q*τ/(y^2*u)
    let b := q/(v*w)
    a*mz=τ ∧ θ*Λ≤τ^2 ∧ b*lam≤2*Real.sqrt (q*h) := by
  intro q mz lam Λ a θ b
  have hq : q*N=1 := inv_mul_cancel₀ hN.ne'
  have hA : a*mz=τ := by unfold a mz q; field_simp <;> ring
  have hT : θ*Λ=τ^2*min 1 (u^3) := by unfold θ Λ q; field_simp <;> ring
  have hB : b*lam=h*v*min 1 (w^3) := by unfold b lam q; field_simp <;> ring
  have hs : h*(N*h)^(-(1/2:ℝ))=Real.sqrt (q*h) := by
    have hNh : 0<N*h := mul_pos hN hh
    rw [Real.rpow_neg hNh.le,←Real.sqrt_eq_rpow]
    have hsqrt := Real.sq_sqrt hNh.le
    have hpos := Real.sqrt_pos.mpr hNh
    have hpos' : 0≤h*(Real.sqrt (N*h))⁻¹ := by positivity
    have hp : 0≤q*h := by unfold q; positivity
    apply (sq_eq_sq₀ hpos' (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hp]
    unfold q
    field_simp <;> ring
    simpa only [mul_comm N h] using hsqrt.symm
  refine ⟨hA,?_ ,?_⟩
  · rw [hT]; exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)
  · rw [hB]
    calc
      _ ≤ h*v := mul_le_of_le_one_right (mul_nonneg hh.le hv.le) (min_le_left _ _)
      _ ≤ h*(2*(N*h)^(-(1/2:ℝ))) := mul_le_mul_of_nonneg_left hd hh.le
      _ = _ := by rw [←hs]; ring

/-- The distant shell uses its spatial ball population rather than a
velocity restriction. Its mean price is again exactly τ². -/
theorem w1_near_far_price (N τ y : ℝ) (hN : 0<N) (hy : 0<y) :
    (N⁻¹*τ^2/y^3)*(N*y^3)=τ^2 := by
  field_simp <;> ring


/-- Abstract scalar combination of each of the three distinct-vertex
regimes. Polynomial logarithmic factors live in the single coefficient
C, not in the population scale itself. -/
theorem w1_near_regime_budget (N m Λ lam a θ b τ s C : ℝ)
    (hN : 0≤N) (hm : 0≤m) (hΛ : 0≤Λ) (hlam : 0≤lam)
    (ha : 0≤a) (hθ : 0≤θ) (hb : 0≤b) (hτ : 0≤τ) (hs : 0≤s) (hC : 0≤C)
    (hA : a*m≤τ) (hT : θ*Λ≤τ^2) (hB : b*lam≤s) (Q : ℝ)
    (hQ : 0≤Q)
    (hcount : Q≤C*(N*m*Λ*lam)) :
    a*θ*b*Q≤C*(N*τ^3*s) := by
  calc
    _ ≤ a*θ*b*(C*(N*m*Λ*lam)) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = C*N*((a*m)*(θ*Λ)*(b*lam)) := by ring
    _ ≤ C*N*(τ*τ^2*s) := mul_le_mul_of_nonneg_left (by gcongr) (mul_nonneg hC hN)
    _ = _ := by ring

/-- Dense incidences absorb the additive unit in the corresponding
tube count. The labels counted are witness participants only. -/
theorem w1_near_dense_count (x y C X : ℝ)
    (hx : 0≤x) (hy : 0≤y) (hC : 0≤C) (hX : 0≤X)
    (hdense : 1≤x*y) : C*(1+x*y)*X≤2*C*(x*y)*X := by
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show 1+x*y≤2*(x*y) by linarith) hC) hX).trans_eq (by ring)

end ChaosF.Proofs
