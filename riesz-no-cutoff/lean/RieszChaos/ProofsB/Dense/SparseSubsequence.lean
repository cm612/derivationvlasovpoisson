module

public import RieszChaos.ProofsB.Dense.SparseWindows

/-! # A single smooth sparse perturbation scale for marginal observations -/

@[expose] public section
namespace RieszChaos
open Filter
open scoped Topology

theorem dense_sparse_windows_subsequence (k : ℕ→ℕ) (r : ℕ→ℝ) (hk : ∀ N, k N≤N)
    (hFrac : Tendsto (fun N : ℕ => (k N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hr : ∀ᶠ N in atTop, 1≤r N)
    (hRatio : Tendsto (fun N=>r N/denseRN k N) atTop (𝓝 0))
    (ε D : ℝ) (hε : 0<ε) (hε' : ε≤(1:ℝ)/10000) (hD : 0≤D) :
    ∃ s h : ℕ→ℕ, StrictMono s ∧ StrictMono h ∧ ∀ j : ℕ, 2≤s j ∧ 1≤r (s j) ∧
      let m := (2^(h j):ℕ)
      (m:ℝ) ≤ (s j:ℝ)^((1:ℝ)/10000) ∧
      (s j:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(D+(j:ℝ)+1)) ∧
      Real.log (m:ℝ)≤denseRN k (s j)/6 ∧ ((j:ℝ)+1)^2*r (s j)≤Real.log (m:ℝ) := by
  let step (j : ℕ) (q : ℕ × ℕ) :=
    dense_next_sparse_window k r hk hFrac hr hRatio ε D hε hε' hD j q.2 (q.1+1)
  let pair (j : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
    (Classical.choose (step j q),Classical.choose (Classical.choose_spec (step j q)))
  have hpair (j : ℕ) (q : ℕ × ℕ) := Classical.choose_spec (Classical.choose_spec (step j q))
  let xs : ℕ → ℕ × ℕ := fun j => Nat.rec (pair 0 (0,0)) (fun r prev => pair (r+1) prev) j
  refine ⟨fun j=> (xs j).1,fun j=> (xs j).2,?_ ,?_ ,?_⟩
  · exact strictMono_nat_of_lt_succ fun j => (hpair (j+1) (xs j)).1
  · exact strictMono_nat_of_lt_succ fun j => (hpair (j+1) (xs j)).2.1
  · intro j
    cases j with
    | zero => exact (hpair 0 (0,0)).2.2
    | succ n => exact (hpair (n+1) (xs n)).2.2

end RieszChaos
