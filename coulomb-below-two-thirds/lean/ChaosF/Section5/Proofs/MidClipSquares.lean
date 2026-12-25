module
public import ChaosF.Section5.MidDefs
public import ChaosF.Section5.Proofs.MidColourGuard

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

/-- The two absolute edge-square tests imply the clipped per-row
and total-square bounds needed by the fixed-list Rademacher guard.
The source sums are over all original labels, including deleted ones. -/
theorem mid_clip_square {N : ℕ} (S : Finset (Fin N)) (a : Fin N→Fin N→Phase)
    (U : Fin N→Fin N→ℝ) (g : Phase→Phase×ℝ) (ell ts e b K h : ℝ)
    (hell : 0<ell) (hts : 0≤ts) (he : 0≤e) (hb : 0≤b) (hK : 0≤K) (hh : 0≤h)
    (hg : IsClip ell ts g) (hdiag : ∀ i,a i i=0)
    (hU : ∀ i∈S,∀ j≠i,‖a i j‖≤U i j ∧ U i j≤b)
    (hdeg : ∀ i∈S,(((univ.erase i).filter (fun k=>ts<U i k)).card:ℝ)≤K)
    (hsmall : ∀ i∈S,∑ j∈univ.erase i,min ((U i j)^2) (ts^2)≤K*ts^2)
    (hsmallTot : ∑ i∈S,∑ j∈univ.erase i,min ((U i j)^2) (ts^2)≤K*h)
    (hbigTot : ∑ i∈S,∑ j∈(univ.erase i).filter (fun j=>ts<U i j),U i j^2≤K*h) :
    let d := min (ell+ts+e) (b+ts+e)
    (∀ i∈S,∑ j,‖g (a i j)‖^2≤5*K*d^2) ∧
    ∑ i∈S,∑ j,‖g (a i j)‖^2≤2*K*h := by
  intro d
  have hd : 0≤d := by unfold d; positivity
  have htsd : ts≤d := le_min (by linarith) (by linarith)
  have hg0 : g 0=0 := by rw [hg.small (0:Phase) (by simpa using hts)]; rfl
  have hrow (i : Fin N) : (∑ j,‖g (a i j)‖^2)=∑ j∈univ.erase i,‖g (a i j)‖^2 := by
    rw [←sum_erase_add univ (fun j=>‖g (a i j)‖^2) (mem_univ i),hdiag i,hg0,norm_zero]
    simp
  have hbound (i j : Fin N) (hi : i∈S) (hj : j≠i) : ‖g (a i j)‖≤2*d := by
    rw [show 2*d=min (2*(ell+ts+e)) (2*(b+ts+e)) by unfold d; rw [mul_min_of_nonneg _ _ (by norm_num : 0≤(2:ℝ))]]
    exact le_min ((hg.bound _).trans (by linarith)) (((hg.linear _).trans (hU i hi j hj).1).trans ((hU i hi j hj).2.trans (by linarith)))
  have hsmall' (i : Fin N) (hi : i∈S) :
      ∑ j∈(univ.erase i).filter (fun j=>¬ts<U i j),‖g (a i j)‖^2≤
        ∑ j∈univ.erase i,min ((U i j)^2) (ts^2) := by
    calc
      _ ≤ ∑ j∈(univ.erase i).filter (fun j=>¬ts<U i j),min ((U i j)^2) (ts^2) := by
        apply sum_le_sum
        intro j hj
        have hji := (mem_erase.mp (mem_filter.mp hj).1).1
        have hU0 := (norm_nonneg _).trans (hU i hi j hji).1
        have h := pow_le_pow_left₀ (norm_nonneg _) ((hg.linear _).trans (hU i hi j hji).1) 2
        exact le_min h (h.trans (pow_le_pow_left₀ hU0 (le_of_not_gt (mem_filter.mp hj).2) 2))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _=>le_min (sq_nonneg _) (sq_nonneg _))
  have hbig' (i : Fin N) (hi : i∈S) :
      (∑ j∈(univ.erase i).filter (fun j=>ts<U i j),‖g (a i j)‖^2)≤4*K*d^2 := by
    calc
      _ ≤ ∑ _j∈(univ.erase i).filter (fun j=>ts<U i j),(2*d)^2 := sum_le_sum fun j hj=>
        pow_le_pow_left₀ (norm_nonneg _) (hbound i j hi (mem_erase.mp (mem_filter.mp hj).1).1) 2
      _ = (((univ.erase i).filter (fun j=>ts<U i j)).card:ℝ)*(2*d)^2 := by simp
      _ ≤ K*(2*d)^2 := mul_le_mul_of_nonneg_right (hdeg i hi) (sq_nonneg _)
      _ = _ := by ring
  have hsplit (i : Fin N) :
      (∑ j∈univ.erase i,‖g (a i j)‖^2)=
       (∑ j∈(univ.erase i).filter (fun j=>ts<U i j),‖g (a i j)‖^2)+
       (∑ j∈(univ.erase i).filter (fun j=>¬ts<U i j),‖g (a i j)‖^2) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  constructor
  · intro i hi
    rw [hrow,hsplit]
    have h := (hsmall' i hi).trans (hsmall i hi)
    have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts htsd 2) hK)
    linarith only [h',hbig' i hi]
  · simp_rw [hrow,hsplit,sum_add_distrib]
    have H₁ : (∑ i∈S,∑ j∈(univ.erase i).filter (fun j=>ts<U i j),‖g (a i j)‖^2)≤K*h :=
      (sum_le_sum fun i hi=>sum_le_sum fun j hj=>pow_le_pow_left₀ (norm_nonneg _)
        ((hg.linear _).trans (hU i hi j (mem_erase.mp (mem_filter.mp hj).1).1).1) 2).trans hbigTot
    have H₂ := (sum_le_sum hsmall').trans hsmallTot
    linarith only [H₁,H₂]

end ChaosF.Proofs
