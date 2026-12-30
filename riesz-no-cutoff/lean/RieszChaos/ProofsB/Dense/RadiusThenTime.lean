module

public import RieszChaos.ProofsB.Dense.OffDiagonal

/-! # Exact effect of the two velocity-ball estimates on the positive spectrum -/

@[expose] public section
namespace RieszChaos.Proofs
open Set Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- First choose the velocity radius using constants uniform in that
radius, then choose the horizon so velocities do not leave the chosen
balls. No shared time for arbitrarily small radii is assumed. -/
theorem dense_two_ball_gain_radius_then_time (c C ξ₀ : ℝ) (hc : 0<c) (hC : 0≤C)
    (hξ₀ : 0<ξ₀)
    (data : ∀ ξ ∈ Ioc (0:ℝ) ξ₀, ∃ K T : ℝ, 0≤K ∧ 0<T ∧
      ∀ t ∈ Ioc (0:ℝ) T, ∃ m₀ : ℕ, ∀ m ≥ m₀,
        ∃ (n : ℕ) (X Z : Mat n) (side : Fin n→Bool),
          IsSelfAdjoint X ∧ IsSelfAdjoint Z ∧ (∀ i j, side i=side j → Z i j=0) ∧
          c*t*ξ^6*Real.log m ≤ matrixHSSq Z/2 ∧
          matrixHSSq (X-Z) ≤ C*t*ξ^7*Real.log m+K) :
    ∃ ξ c' T : ℝ, ξ∈Ioc (0:ℝ) ξ₀ ∧ 0<c' ∧ 0<T ∧
      ∀ t ∈ Ioc (0:ℝ) T, ∃ m₀ : ℕ, ∀ m ≥ m₀,
        ∃ (n : ℕ) (X Z : Mat n) (side : Fin n→Bool),
          IsSelfAdjoint X ∧ IsSelfAdjoint Z ∧ (∀ i j, side i=side j → Z i j=0) ∧
          c*t*ξ^6*Real.log m ≤ matrixHSSq Z/2 ∧
          matrixHSSq (X-Z) ≤ C*t*ξ^7*Real.log m+
            (c/8)*t*ξ^6*Real.log m ∧
          c'*t*Real.log m ≤ matrixHSSq (matrixPositivePart X) := by
  let ξ := min ξ₀ (c/(8*(1+C)))
  have hξ : 0<ξ := lt_min hξ₀ (div_pos hc (by positivity))
  have hξmem : ξ∈Ioc (0:ℝ) ξ₀ := ⟨hξ,min_le_left _ _⟩
  let c' := c*ξ^6/4
  have hc' : 0<c' := by dsimp [c']; positivity
  obtain ⟨K,T,hK,hT,H⟩ := data ξ hξmem
  have hξC : C*ξ≤c/8 := by
    have h := (le_div_iff₀ (show 0<8*(1+C) by positivity)).mp
      (show ξ≤c/(8*(1+C)) from min_le_right _ _)
    nlinarith only [h,hξ.le]
  refine ⟨ξ,c',T,hξmem,hc',hT,?_⟩
  intro t ht
  obtain ⟨m₀,h⟩ := H t ht
  let a := (c/8)*t*ξ^6
  have ht0 := ht.1
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨m₀+⌈Real.exp (K/a)⌉₊+2,?_⟩
  intro m hm
  obtain ⟨n,X,Z,side,hX,hZ,hZero,hOff,hErr⟩ := h m (by omega)
  have hmpos : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hl : 0≤Real.log m := Real.log_nonneg (by exact_mod_cast (show 1≤m by omega))
  have hm' : Real.exp (K/a)≤(m:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (K/a)⌉₊≤m by omega))
  have hK' : K≤a*Real.log m := by
    have H := Real.log_le_log (Real.exp_pos _) hm'
    rw [Real.log_exp] at H
    exact ((div_le_iff₀ ha).mp H).trans_eq (mul_comm _ _)
  have hErr' : matrixHSSq (X-Z) ≤ C*t*ξ^7*Real.log m+a*Real.log m :=
    hErr.trans (add_le_add le_rfl hK')
  have hFirst : C*t*ξ^7*Real.log m ≤ a*Real.log m := by
    have H := mul_le_mul_of_nonneg_right hξC
      (mul_nonneg (mul_nonneg ht0.le (pow_nonneg hξ.le 6)) hl)
    dsimp [a]
    nlinarith only [H,show C*t*ξ^7*Real.log m=(C*ξ)*(t*ξ^6*Real.log m) by ring]
  let b := Real.sqrt (c*t*ξ^6*Real.log m)
  have hb : 0≤b := Real.sqrt_nonneg _
  have hba : b^2=c*t*ξ^6*Real.log m := Real.sq_sqrt (by positivity)
  refine ⟨n,X,Z,side,hX,hZ,hZero,hOff,hErr',?_⟩
  have hlower : b^2≤matrixHSSq Z/2 := hba.le.trans hOff
  have hupper : matrixHSSq (X-Z)≤b^2/4 := by
    rw [hba]
    refine hErr'.trans ?_
    dsimp [a] at *
    nlinarith only [hFirst]
  have hOut := dense_positive_from_offDiagonal X Z hX hZ side hZero b hb hlower hupper
  have he : b^2/4 = c'*t*Real.log m := by rw [hba]; dsimp [c']; ring
  rw [he] at hOut
  exact hOut

end RieszChaos.Proofs
