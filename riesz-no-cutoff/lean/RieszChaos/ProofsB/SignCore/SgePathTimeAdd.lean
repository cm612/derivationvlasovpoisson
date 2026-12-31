module

public import RieszChaos.ProofsB.SignCore.SgePathTimeOps

@[expose] public section
open Set Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem SgePathTimeJets.sum {ι : Type*} (S : Finset ι) {P : ι → E → ℝ → F}
    {n : ℕ} {u : ℝ} {B : ι → ℕ → ℝ} (h : ∀ q ∈ S, SgePathTimeJets (P q) n u (B q)) :
    SgePathTimeJets (fun x r => ∑ q ∈ S, P q x r) n u (fun j => ∑ q ∈ S, B q j) := by
  have hD (j : ℕ) (hj : j ≤ n) (r : ℝ) (hr : r ∈ Icc 0 u) (x : E) :
      iteratedFDeriv ℝ j (fun y => ∑ q ∈ S, P q y r) x =
        ∑ q ∈ S, iteratedFDeriv ℝ j (fun y => P q y r) x := by
    apply iteratedFDeriv_fun_sum_apply
    intro q hq
    exact (((h q hq).smooth r hr).of_le (by exact_mod_cast hj)).contDiffAt
  refine ⟨fun r hr => ContDiff.sum (fun q hq => (h q hq).smooth r hr), ?_, ?_⟩
  · intro j hj x
    exact (continuousOn_finsetSum S (fun q hq => (h q hq).time j hj x)).congr
      (fun r hr => hD j hj r hr x)
  · intro j hj r hr x
    rw [hD j hj r hr x]
    exact (norm_sum_le _ _).trans (sum_le_sum fun q hq => (h q hq).bound j hj r hr x)

/-- Adding a uniformly bounded kick to a path needs no uniform bound on
the value of the underlying path. -/
theorem sge_path_time_add {P Q : E → ℝ → F} {n : ℕ} {u R : ℝ} {B : ℕ → ℝ}
    (hR : 1 ≤ R) (hB : ∀ j ≤ n, 0 ≤ B j) (hP : SgePathTimeReg P n u R)
    (hQ : SgePathTimeJets Q n u B) :
    ∃ C : ℝ, 1 ≤ C ∧ SgePathTimeReg (fun x r => P x r + Q x r) n u C := by
  let A := R + ∑ j ∈ range (n+1), B j
  have hsum : 0 ≤ ∑ j ∈ range (n+1), B j :=
    sum_nonneg fun j hj => hB j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hRA : R ≤ A := le_add_of_nonneg_right hsum
  have hA : 1 ≤ A := hR.trans hRA
  have hD (j : ℕ) (hj : j ≤ n) (r : ℝ) (hr : r ∈ Icc 0 u) (x : E) :
      iteratedFDeriv ℝ j (fun y => P y r + Q y r) x =
        iteratedFDeriv ℝ j (fun y => P y r) x + iteratedFDeriv ℝ j (fun y => Q y r) x := by
    exact iteratedFDeriv_add_apply
      (((hP.smooth r hr).of_le (by exact_mod_cast hj)).contDiffAt)
      (((hQ.smooth r hr).of_le (by exact_mod_cast hj)).contDiffAt)
  refine ⟨2*A, by linarith, fun r hr => (hP.smooth r hr).add (hQ.smooth r hr), ?_, ?_⟩
  · intro j hj x
    exact ((hP.time j hj x).add (hQ.time j hj x)).congr (fun r hr => hD j hj r hr x)
  · intro j hj hjn r hr x
    rw [hD j hjn r hr x]
    have hBA : B j ≤ A :=
      (single_le_sum (fun k hk => hB k (Nat.le_of_lt_succ (mem_range.mp hk)))
        (mem_range.mpr (by omega))).trans (le_add_of_nonneg_left (zero_le_one.trans hR))
    have hpow : A ≤ A^j := by simpa only [pow_one] using pow_le_pow_right₀ hA hj
    have hpow2 : (2 : ℝ) ≤ 2^j := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
    calc
      _ ≤ R^j + B j := (norm_add_le _ _).trans (add_le_add
        (hP.bound j hj hjn r hr x) (hQ.bound j hjn r hr x))
      _ ≤ A^j + A^j := add_le_add (pow_le_pow_left₀ (zero_le_one.trans hR) hRA _) (hBA.trans hpow)
      _ = 2 * A^j := by ring
      _ ≤ 2^j * A^j := mul_le_mul_of_nonneg_right hpow2 (pow_nonneg (zero_le_one.trans hA) _)
      _ = (2*A)^j := by rw [mul_pow]

#print axioms SgePathTimeJets.sum
#print axioms sge_path_time_add

end RieszChaos.ProofsB
