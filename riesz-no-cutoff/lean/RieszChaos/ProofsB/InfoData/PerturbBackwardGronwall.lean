module
public import RieszChaos.ProofsB.InfoData.PerturbIterationBound

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped Interval

/-- The backward variational inequality is first solved on each path
with fixed terminal time t. The source is the previous Picard iterate's
jet bound, never the current highest jet evaluated at a different
terminal time. -/
theorem w1_backward_integral_gronwall {t A K : ℝ} (ht : 0≤t) (hA : 0≤A) (hK : 0≤K)
    (u a : ℝ→ℝ) (hu : ContinuousOn u (Icc 0 t)) (ha : ContinuousOn a (Icc 0 t))
    (hun : ∀ s∈Icc 0 t,0≤u s) (han : ∀ s∈Icc 0 t,0≤a s)
    (h : ∀ s∈Icc 0 t,u s≤A+∫ r in s..t,(a r+K*u r)) :
    ∀ s∈Icc 0 t,u s≤(A+∫ r in 0..t,a r)*Real.exp (K*(t-s)) := by
  let B := A+∫ r in 0..t,a r
  have hi (s : ℝ) (hs : s∈Icc 0 t) : IntervalIntegrable a volume s t :=
    (ha.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
  have huI (s : ℝ) (hs : s∈Icc 0 t) : IntervalIntegrable u volume s t :=
    (hu.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
  have hsource (s : ℝ) (hs : s∈Icc 0 t) : ∫ r in s..t,a r≤∫ r in 0..t,a r := by
    have hh : IntervalIntegrable a volume 0 s := (ha.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    rw [←intervalIntegral.integral_add_adjacent_intervals hh (hi s hs)]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hs.1 (fun r hr=>han r ⟨hr.1,hr.2.trans hs.2⟩))
  have hB : 0≤B := add_nonneg hA (intervalIntegral.integral_nonneg ht han)
  have h' (s : ℝ) (hs : s∈Icc 0 t) : u s≤B+K*∫ r in s..t,u r := by
    have H := h s hs
    rw [intervalIntegral.integral_add (hi s hs) ((huI s hs).const_mul K),intervalIntegral.integral_const_mul] at H
    unfold B
    linarith [hsource s hs]
  let v := fun r=>u (t-r)
  have hmap : MapsTo (fun r : ℝ=>t-r) (Icc 0 t) (Icc 0 t) := fun r hr=>⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hv : ContinuousOn v (Icc 0 t) := hu.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hvn (r : ℝ) (hr : r∈Icc 0 t) : 0≤v r := hun _ (hmap hr)
  have hb (r : ℝ) (hr : r∈Icc 0 t) : v r≤B+K*∫ x in 0..r,v x := by
    have H := h' (t-r) (hmap hr)
    unfold v
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    exact H
  intro s hs
  have hh := w1_integral_gronwall ht hK hv hvn hb (t-s) (hmap hs)
  simpa [v,sub_sub_cancel] using hh

/-- The continuous scalar majorants used in the Picard ladder may
be taken to be explicit recursive primitives rather than suprema over
the unbounded phase variable. They have a uniform bound in the rank. -/
theorem w1_picard_primitive_bound {T A K : ℝ} (hT : 0≤T) (hA : 0≤A) (hK : 0≤K) :
    ∃ u : ℕ→ℝ→ℝ,(∀ n,ContinuousOn (u n) (Icc 0 T)) ∧
      (∀ n t,t∈Icc 0 T→0≤u n t) ∧
      (∀ t,u 0 t=A) ∧
      (∀ n t,u (n+1) t=A+K*∫ r in 0..t,u n r) ∧
      ∀ n t,t∈Icc 0 T→u n t≤A*Real.exp (2*K*t) := by
  let u : ℕ→ℝ→ℝ := fun n=>Nat.rec (fun _=>A) (fun _ f t=>A+K*∫ r in 0..t,f r) n
  have hu (n : ℕ) : ContinuousOn (u n) (Icc 0 T) := by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      have hi : IntervalIntegrable (u n) volume 0 T := ih.intervalIntegrable_of_Icc hT
      have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
      have hp' : ContinuousOn (fun t=>∫ r in 0..t,u n r) (Icc 0 T) := by simpa [Set.uIcc_of_le hT] using hp
      exact continuousOn_const.add (continuousOn_const.mul hp')
  have hn (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : 0≤u n t := by
    induction n generalizing t with
    | zero => exact hA
    | succ n ih =>
      exact add_nonneg hA (mul_nonneg hK (intervalIntegral.integral_nonneg ht.1
        (fun r hr=>ih r ⟨hr.1,hr.2.trans ht.2⟩)))
  have hrec (n : ℕ) (t : ℝ) : u (n+1) t=A+K*∫ r in 0..t,u n r := rfl
  refine ⟨u,hu,hn,fun _=>rfl,hrec,?_⟩
  apply w1_picard_uniform_gronwall hT hA hK u hu hn (fun _ _=>le_rfl)
  intro n t ht
  rw [hrec]
  have hI (n : ℕ) : IntervalIntegrable (u n) volume 0 t :=
    ((hu n).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_add (hI n) (hI (n+1))]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 (fun r hr=>hn (n+1) r ⟨hr.1,hr.2.trans ht.2⟩))) hK) _

end RieszChaos.ProofsB
