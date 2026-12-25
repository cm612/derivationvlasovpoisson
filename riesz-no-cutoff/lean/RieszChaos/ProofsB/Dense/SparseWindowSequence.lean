module

public import RieszChaos.ProofsB.Dense.SparseWindows

/-! # One increasing sequence satisfying every dense posterior mesh bound -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

/-- A single sequence of populations and dyadic exponents suffices for
both choices of reference and all positive observation times. -/
theorem dense_sparse_window_sequence (k : ℕ→ℕ) (r : ℕ→ℝ) (hk : ∀ N,k N≤N)
    (hfrac : Tendsto (fun N : ℕ=>(k N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hr : ∀ᶠ N in atTop,1≤r N)
    (hrat : Tendsto (fun N=>r N/denseRN k N) atTop (𝓝 0))
    {D : ℝ} (hD : 0≤D) :
    ∃ s h : ℕ→ℕ,StrictMono s ∧ StrictMono h ∧
      ∀ j, 2≤s j ∧ 0<h j ∧ 1≤r (s j) ∧
        let m := (2^h j:ℕ)
        (m:ℝ) ≤ (s j:ℝ)^((1:ℝ)/10000) ∧
        (s j:ℝ)^(-(1:ℝ)/100)≤(m:ℝ)^(-(D+(j:ℝ)+1)) ∧
        Real.log (m:ℝ)≤denseRN k (s j)/6 ∧ ((j:ℝ)+1)^2*r (s j)≤Real.log (m:ℝ) := by
  have H := dense_next_sparse_window k r hk hfrac hr hrat (1/10000) D (by norm_num) le_rfl hD
  choose N h hstep using H
  let F : ℕ→ℕ×ℕ := fun j => Nat.rec (0,0)
    (fun n p=>(N n p.2 (p.1+1),h n p.2 (p.1+1))) j
  let s (j : ℕ) := (F (j+1)).1
  let a (j : ℕ) := (F (j+1)).2
  have hF (j : ℕ) : F (j+1) = (N j (F j).2 ((F j).1+1),h j (F j).2 ((F j).1+1)) := rfl
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun j=>by
    change (F (j+1)).1 < (F ((j+1)+1)).1
    rw [hF (j+1)]
    exact (hstep (j+1) (F (j+1)).2 ((F (j+1)).1+1)).1
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun j=>by
    change (F (j+1)).2 < (F ((j+1)+1)).2
    rw [hF (j+1)]
    exact (hstep (j+1) (F (j+1)).2 ((F (j+1)).1+1)).2.1
  refine ⟨s,a,hs,ha,?_⟩
  intro j
  have H' := hstep j (F j).2 ((F j).1+1)
  have hns : N j (F j).2 ((F j).1+1)=s j := congrArg Prod.fst (hF j).symm
  have hna : h j (F j).2 ((F j).1+1)=a j := congrArg Prod.snd (hF j).symm
  rw [hns,hna] at H'
  exact ⟨H'.2.2.1,zero_le.trans_lt H'.2.1,H'.2.2.2⟩

end RieszChaos.ProofsB
