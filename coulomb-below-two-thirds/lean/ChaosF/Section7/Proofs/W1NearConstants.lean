module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace ChaosF.Proofs

/-- A single logarithmic bound dominates all the test constants, the
degree, their products, and the final union over the grid. -/
theorem w1_near_uniform_budget (B ell : ℝ) (r : ℕ) (hB : 1≤B) (hL : 1≤ell) (hr : 2≤r) :
    let M := B*ell^r
    let C := (34359738368:ℝ)*101^5*B^15+10*B^2
    ∃ D : ℕ,1≤D ∧ M≤D ∧ 20+16*ell^2≤D ∧
      (∀ A Λ : ℝ, 0≤A→A≤M→0≤Λ→Λ≤M→2*(12*ell^2*(1+A)*(1+Λ))≤D) ∧
      (∀ Λ : ℝ,0≤Λ→Λ≤M→2*Λ*ell≤4*(D:ℝ)) ∧
      (34359738368:ℝ)*ell^4*(D:ℝ)^5≤C*ell^(15*r+4) ∧
      (2+M)*M+3*M≤C*ell^(15*r+4) := by
  intro M C
  have hM : 1≤M := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hL)
  have hM₀ : 0≤M := zero_le_one.trans hM
  have hL2 : ell^2≤M := by
    unfold M
    exact (pow_le_pow_right₀ hL hr).trans (le_mul_of_one_le_left (by positivity) hB)
  have hLM : ell≤M := (by nlinarith only [mul_nonneg (show 0≤ell by linarith) (show 0≤ell-1 by linarith)] : ell≤ell^2).trans hL2
  let D := ⌈100*M^3⌉₊
  have hD : 100*M^3≤(D:ℝ) := Nat.le_ceil _
  have hD' : (D:ℝ)≤101*M^3 := by
    have H := (Nat.ceil_lt_add_one (show 0≤100*M^3 by positivity)).le
    have H' : 1≤M^3 := one_le_pow₀ hM
    unfold D
    linarith
  have hpow : M≤M^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hM (by norm_num : 1≤(3:ℕ))
  have hM2 : M^2≤M^3 := pow_le_pow_right₀ hM (by norm_num)
  have hD1 : 1≤D := by exact_mod_cast (show (1:ℝ)≤(D:ℝ) by linarith)
  refine ⟨D,hD1,by linarith,by linarith,?_ ,?_ ,?_ ,?_⟩
  · intro A Λ hA hAM hΛ hΛM
    calc
      _ ≤ 2*(12*M*(2*M)*(2*M)) := by gcongr <;> linarith
      _ = 96*M^3 := by ring
      _ ≤ _ := by linarith
  · intro Λ hΛ hΛM
    calc
      _ ≤ 2*M*M := by gcongr
      _ ≤ _ := by nlinarith only [hM2,hD]
  · calc
      _ ≤ (34359738368:ℝ)*ell^4*(101*M^3)^5 := by gcongr <;> positivity
      _ = (34359738368:ℝ)*101^5*B^15*ell^(15*r+4) := by
        unfold M
        simp only [mul_pow,←pow_mul]
        rw [show 15*r+4=4+(r*3)*5 by omega,pow_add]
        ring
      _ ≤ _ := by unfold C; apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hLpow : ell^(2*r)≤ell^(15*r+4) := pow_le_pow_right₀ hL (by omega)
    have hM2' : M^2=B^2*ell^(2*r) := by unfold M; rw [mul_pow,←pow_mul,Nat.mul_comm r 2]
    calc
      _ ≤ 6*M^2 := by nlinarith only [mul_nonneg hM₀ (show 0≤M-1 by linarith)]
      _ = 6*B^2*ell^(2*r) := by rw [hM2']; ring
      _ ≤ 10*B^2*ell^(15*r+4) := by gcongr <;> norm_num
      _ ≤ _ := by unfold C; apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end ChaosF.Proofs
