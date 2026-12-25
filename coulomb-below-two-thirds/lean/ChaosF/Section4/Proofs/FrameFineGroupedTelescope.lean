module
public import ChaosF.Section4.Proofs.FrameFinePartition
public import ChaosF.Section4.Proofs.FrameFineReindex
public import ChaosF.Section4.Proofs.FrameFineTelescoping

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- The exact two-level group telescope. Inner and outer groups may
end in clipped intervals, and an averaging group may be empty. -/
theorem frame_fine_grouped_telescope (n m a b g : ℕ) (ha : 0<a) (hb : 0<b) (hmap : ∀ j<n,j/b<m)
    (forecast current : ℕ→ℝ) (innerForecast : ℕ→ℕ→ℝ)
    (f B C D : ℕ→ℝ)
    (hOuter : ∀ j<min a (m-g*a),|forecast j-current j-forecast (j+1)|≤ B (g*a+j))
    (hStart : ∀ j<min a (m-g*a),|current j-innerForecast j 0|≤ C (g*a+j))
    (hEnd : ∀ j<min a (m-g*a),innerForecast j (min b (n-(g*a+j)*b))=0)
    (hInner : ∀ j<min a (m-g*a),∀ i<min b (n-(g*a+j)*b),
      |innerForecast j i-f ((g*a+j)*b+i)-innerForecast j (i+1)|≤ D ((g*a+j)*b+i)) :
    |∑ j∈(range n).filter (fun j=>j/(a*b)=g),f j|≤
      |forecast 0|+|forecast (min a (m-g*a))|+
      (∑ j∈(range m).filter (fun j=>j/a=g),B j)+
      (∑ j∈(range m).filter (fun j=>j/a=g),C j)+
      ∑ j∈(range n).filter (fun j=>j/(a*b)=g),D j := by
  let p := min a (m-g*a)
  let q := fun j : ℕ=>min b (n-(g*a+j)*b)
  have hsum (w : ℕ→ℝ) :
      (∑ k∈(range n).filter (fun k=>k/(a*b)=g),w k)=
        ∑ j∈range p,∑ i∈range (q j),w ((g*a+j)*b+i) := by
    rw [←frame_fine_fiber_sum n m a b g hmap w]
    rw [frame_fine_reindex m a g ha]
    apply sum_congr rfl
    intro j hj
    exact frame_fine_reindex n b (g*a+j) hb w
  rw [hsum f]
  refine (frame_fine_double_telescope p q forecast current (fun j=>B (g*a+j)) (fun j=>C (g*a+j))
    innerForecast (fun j i=>f ((g*a+j)*b+i)) (fun j i=>D ((g*a+j)*b+i))
    hOuter hStart hEnd hInner).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,←frame_fine_reindex m a g ha B,←frame_fine_reindex m a g ha C,←hsum D]
  ring
end ChaosF.Proofs
