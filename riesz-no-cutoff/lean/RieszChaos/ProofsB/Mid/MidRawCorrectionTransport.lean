module

public import RieszChaos.ProofsB.Mid.MidRawCorrection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 650000

/-- Transport regularity of the actual shifted correction follows
from joint within-interval differentiability of p and A. The
condition is on their time/phase kernels, not an assumed derivative
of the correction or a stronger particle-flow interface. -/
theorem mid_raw_correction_transport {N : ℕ} {α T : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (p : ℝ → Phase → Phase → ℝ) (A : ℝ → Phase → Phase → Pos)
    (hp : ∀ q ∈ profileTimeInterval T ×ˢ (univ : Set (Phase×Phase)),
      DifferentiableWithinAt ℝ (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2)
        (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) q)
    (hA : ∀ q ∈ profileTimeInterval T ×ˢ (univ : Set (Phase×Phase)),
      DifferentiableWithinAt ℝ (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2)
        (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) q) :
    TransportDifferentiable T S (midRawCorrection p A) := by
  intro s hs X hX
  let I := profileTimeInterval T
  let x (i : Fin N) (t : ℝ) := S (t-s) X i
  have hdiff : DifferentiableAt ℝ (fun t : ℝ=>t-s) s := differentiableAt_id.sub (differentiableAt_const s)
  have hpath : DifferentiableAt ℝ (fun t=>S (t-s) X) s :=
    (hS.deriv (s-s) X hX).differentiableAt.comp s (f:=fun t : ℝ=>t-s) hdiff
  have hx (i : Fin N) : DifferentiableWithinAt ℝ (x i) I s := by
    have H := (ContinuousLinearMap.proj (R:=ℝ) i).differentiableAt.comp s hpath
    exact H.differentiableWithinAt
  have hApath (i k : Fin N) : DifferentiableWithinAt ℝ (fun t=>A t (x i t) (x k t)) I s := by
    have hmap : DifferentiableWithinAt ℝ (fun t=>(t,x i t,x k t)) I s :=
      differentiableWithinAt_id.prodMk ((hx i).prodMk (hx k))
    exact (hA _ ⟨hs,mem_univ _⟩).comp s hmap (fun t ht=>⟨ht,mem_univ _⟩)
  let xplus (i k : Fin N) (t : ℝ) := ((x i t).1,(x i t).2+(N:ℝ)⁻¹•A t (x i t) (x k t))
  have hxplus (i k : Fin N) : DifferentiableWithinAt ℝ (xplus i k) I s := by
    have hAs : DifferentiableWithinAt ℝ (fun t=>(N:ℝ)⁻¹•A t (x i t) (x k t)) I s := by
      convert (hApath i k).const_smul ((N:ℝ)⁻¹) using 1 <;> rfl
    exact (hx i).fst.prodMk ((hx i).snd.add hAs)
  have hp0 (i j : Fin N) : DifferentiableWithinAt ℝ (fun t=>p t (x i t) (x j t)) I s := by
    exact (hp _ ⟨hs,mem_univ _⟩).comp s
      (differentiableWithinAt_id.prodMk ((hx i).prodMk (hx j))) (fun t ht=>⟨ht,mem_univ _⟩)
  have hpplus (i j k : Fin N) : DifferentiableWithinAt ℝ (fun t=>p t (xplus i k t) (x j t)) I s := by
    exact (hp _ ⟨hs,mem_univ _⟩).comp s
      (differentiableWithinAt_id.prodMk ((hxplus i k).prodMk (hx j))) (fun t ht=>⟨ht,mem_univ _⟩)
  unfold midRawCorrection midTripleSum
  apply DifferentiableWithinAt.const_mul
  apply DifferentiableWithinAt.fun_sum
  intro i hi
  apply DifferentiableWithinAt.fun_sum
  intro j hj
  apply DifferentiableWithinAt.fun_sum
  intro k hk
  split_ifs
  · exact (hpplus i j k).sub (hp0 i j)
  · exact differentiableWithinAt_const (0:ℝ)

end RieszChaos.ProofsB
