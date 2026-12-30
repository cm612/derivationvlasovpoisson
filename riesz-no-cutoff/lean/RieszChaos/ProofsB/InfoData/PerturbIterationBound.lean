module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology MeasureTheory
open scoped Interval

/-- Elementary identity for the scalar Grönwall bound. -/
lemma w1_add_gronwall_zero {K : ℝ} (hK : 0 ≤ K) (A : ℝ) (t : ℝ) :
    A + K * gronwallBound 0 K A t = A * Real.exp (K * t) := by
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · simp [gronwallBound]
  · rw [gronwallBound_of_K_ne_0 (ne_of_gt hKpos)]
    field_simp [ne_of_gt hKpos]
    ring

/-- Scalar integral Grönwall inequality: if
`g(s) ≤ A + K ∫_a^s g(r) dr` on `[a,b]` for a continuous nonnegative `g`,
then `g(s) ≤ A exp(K (s-a))`. -/
lemma w1_integral_gronwall {g : ℝ → ℝ} {a b A K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hgcont : ContinuousOn g (Set.Icc a b))
    (hg_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ g s)
    (hbound : ∀ s ∈ Set.Icc a b, g s ≤ A + K * ∫ r in a..s, g r) :
    ∀ s ∈ Set.Icc a b, g s ≤ A * Real.exp (K * (s - a)) := by
  let G : ℝ → ℝ := fun s => ∫ r in a..s, g r
  have hint : IntervalIntegrable g volume a b := hgcont.intervalIntegrable_of_Icc hab
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    simpa [G, Set.uIcc_of_le hab] using h0
  have hGderiv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt G (g x) (Set.Ici x) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hg_ax : IntervalIntegrable g volume a x := by
      have hcont_ax : ContinuousOn g (Set.Icc a x) :=
        hgcont.mono (Set.Icc_subset_Icc le_rfl hxIcc.2)
      exact hcont_ax.intervalIntegrable_of_Icc hx.1
    let _ : Fact (x ∈ Set.Icc a b) := ⟨hxIcc⟩
    have hstrong : StronglyMeasurableAtFilter g (𝓝[Set.Icc a b] x) :=
      hgcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hd : HasDerivWithinAt (fun u => ∫ r in a..u, g r) (g x) (Set.Icc a b) x :=
      intervalIntegral.integral_hasDerivWithinAt_right hg_ax hstrong
        (hgcont.continuousWithinAt hxIcc)
    exact HasDerivWithinAt.mono_of_mem_nhdsWithin hd (Icc_mem_nhdsGE_of_mem hx)
  have hGnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ G x := by
    intro x hx
    exact intervalIntegral.integral_nonneg hx.1
      (fun r hr => hg_nonneg r ⟨hr.1, hr.2.trans hx.2⟩)
  have hboundG : ∀ x ∈ Set.Icc a b, ‖G x‖ ≤ gronwallBound 0 K A (x - a) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le hGcont hGderiv ?_ ?_
    · simp [G]
    · intro x hx
      have hxIcc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
      have hgx : 0 ≤ g x := hg_nonneg x hxIcc
      have hGx : 0 ≤ G x := hGnonneg x hxIcc
      rw [Real.norm_eq_abs, abs_of_nonneg hgx, Real.norm_eq_abs, abs_of_nonneg hGx]
      simpa [G, add_comm] using hbound x hxIcc
  intro s hs
  have hGs : G s ≤ gronwallBound 0 K A (s - a) := by
    have h := hboundG s hs
    rwa [Real.norm_eq_abs, abs_of_nonneg (hGnonneg s hs)] at h
  calc
    g s ≤ A + K * G s := hbound s hs
    _ ≤ A + K * gronwallBound 0 K A (s - a) := by
      have : K * G s ≤ K * gronwallBound 0 K A (s - a) :=
        mul_le_mul_of_nonneg_left hGs hK
      linarith
    _ = A * Real.exp (K * (s - a)) := w1_add_gronwall_zero hK A (s - a)


/-- The high-order Picard estimate used in eq:perturb: each derivative
level can have a term involving the preceding iterate at the same
order and the current iterate at that order. Taking the maximum up
to any rank gives a uniform bound on the whole sequence, without an
order-dependent small-time assumption. -/
theorem w1_picard_uniform_gronwall {T A K : ℝ} (hT : 0≤T) (hA : 0≤A) (hK : 0≤K)
    (u : ℕ→ℝ→ℝ)
    (hc : ∀ n,ContinuousOn (u n) (Icc 0 T))
    (hn : ∀ n,∀ t ∈ Icc 0 T,0≤u n t)
    (h0 : ∀ t∈Icc 0 T,u 0 t≤A)
    (hrec : ∀ n,∀ t∈Icc 0 T,u (n+1) t≤A+K*∫ s in 0..t,(u n s+u (n+1) s)) :
    ∀ n,∀ t∈Icc 0 T,u n t≤A*Real.exp (2*K*t) := by
  let U : ℕ→ℝ→ℝ := fun n=>Nat.rec (u 0) (fun n f t=>max (f t) (u (n+1) t)) n
  have hU0 : U 0=u 0 := rfl
  have hUs : ∀ n t,U (n+1) t=max (U n t) (u (n+1) t) := fun _ _=>rfl
  have hUc (n : ℕ) : ContinuousOn (U n) (Icc 0 T) := by
    induction n with
    | zero => exact hc 0
    | succ n ih =>
      exact (continuous_max.comp_continuousOn (ih.prodMk (hc (n+1))))
  have hUn (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : 0≤U n t := by
    induction n with
    | zero => exact hn 0 t ht
    | succ n ih => exact ih.trans (le_max_left _ _)
  have hdom (n : ℕ) : ∀ k≤n,∀ t,u k t≤U n t := by
    induction n with
    | zero =>
      intro k hk t
      have he : k=0 := by omega
      subst k
      exact le_rfl
    | succ n ih =>
      intro k hk t
      by_cases h : k=n+1
      · subst k; exact le_max_right _ _
      · exact (ih k (by omega) t).trans (le_max_left _ _)
  have hUrec (n : ℕ) : ∀ t∈Icc 0 T,U n t≤A+(2*K)*∫ s in 0..t,U n s := by
    induction n with
    | zero =>
      intro t ht
      refine (h0 t ht).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) ?_))
      exact intervalIntegral.integral_nonneg ht.1 (fun x hx=>hUn 0 x ⟨hx.1,hx.2.trans ht.2⟩)
    | succ n ih =>
      intro t ht
      have hi (j : ℕ) : IntervalIntegrable (U j) volume 0 t :=
        ((hUc j).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
      have hiu (j : ℕ) : IntervalIntegrable (u j) volume 0 t :=
        ((hc j).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
      have hI : (∫ s in 0..t,U n s)≤∫ s in 0..t,U (n+1) s :=
        intervalIntegral.integral_mono_on ht.1 (hi n) (hi (n+1)) (fun s _=>le_max_left _ _)
      rw [hUs]
      apply max_le
      · exact (ih t ht).trans (add_le_add (le_refl A) (mul_le_mul_of_nonneg_left hI (show 0≤2*K by positivity)))
      · have hmono : (∫ s in 0..t,(u n s+u (n+1) s))≤∫ s in 0..t,(U (n+1) s+U (n+1) s) :=
          intervalIntegral.integral_mono_on ht.1 ((hiu n).add (hiu (n+1))) ((hi (n+1)).add (hi (n+1)))
            (fun s _=>add_le_add (hdom (n+1) n (by omega) s) (hdom (n+1) (n+1) le_rfl s))
        calc
          _ ≤ A+K*(∫ s in 0..t,(u n s+u (n+1) s)) := hrec n t ht
          _ ≤ A+K*(∫ s in 0..t,(U (n+1) s+U (n+1) s)) :=
            add_le_add (le_refl A) (mul_le_mul_of_nonneg_left hmono hK)
          _ = _ := by rw [intervalIntegral.integral_add (hi (n+1)) (hi (n+1))]; ring
  intro n t ht
  have hg := w1_integral_gronwall hT (show 0≤2*K by positivity) (hUc n) (hUn n) (hUrec n) t ht
  exact (hdom n n le_rfl t).trans (by simpa using hg)

end RieszChaos.ProofsB
