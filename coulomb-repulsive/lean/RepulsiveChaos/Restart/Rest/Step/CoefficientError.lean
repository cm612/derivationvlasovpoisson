module
public import RepulsiveChaos.Restart.Rest.Coefficient.Assembly

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- RT1, forward and backward impulse identification. -/
theorem impulse_eq_fullImpulse (T pad Cdata cdata : ℝ) {N : ℕ} (s : PhysicalStep N)
    (hRD : RepulsiveData T pad Cdata cdata s.f) (hTR : TransportsReference T pad s.f s.φ)
    (ha : s.a ∈ Icc 0 T) (hb : s.b ∈ Icc s.a T) (back : Bool) (i j : Fin N) (hij : i ≠ j) :
    impulseAtEnd s.δ s.σ N back s.f s.φ s.a s.b
        (if back then physical s s.b i else refStep s false s.b i)
        (if back then physical s s.b j else refStep s false s.b j) =
      fullImpulse s back i j := by
  cases back
  · simp only [Bool.false_eq_true,if_false]
    unfold impulseAtEnd fullImpulse
    rw [if_neg hij]
    simp only [stepLaunch,stepFinish,Bool.false_eq_true,if_false]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hb.1] at hu
    have hw (v : ℝ) (hv : v∈Icc s.a s.b) : v∈paddedWindow T pad :=
      stop_padded hRD ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
    have he (k : Fin N) : s.φ u s.b (refStep s false s.b k)=refStep s false u k := by
      unfold refStep stepLaunch
      simp only [Bool.false_eq_true,if_false]
      exact hTR.1.comp u (hw u hu) s.b (hw s.b ⟨hb.1,le_rfl⟩) s.a (hw s.a ⟨le_rfl,hb.1⟩) _
    simp only [he,forceRow,if_neg hij]
  · unfold impulseAtEnd fullImpulse
    rw [if_neg hij]
    simp only [stepLaunch,stepFinish,refStep,forceRow,if_neg hij,Bool.true_eq,if_true]

/-- RT2, algebraic clipping alternative. If a flag vanishes all source
impulses were kept; if it is nonzero the norm is at least ell. -/
theorem coefficient_vs_error (T pad Cdata cdata : ℝ) {N : ℕ} (s : PhysicalStep N)
    (hRD : RepulsiveData T pad Cdata cdata s.f) (hTR : TransportsReference T pad s.f s.φ)
    (ha : s.a ∈ Icc 0 T) (hb : s.b ∈ Icc s.a T) (back : Bool) (ell bound : ℝ) (hell : 0 < ell) (hbound : 0 ≤ bound)
    (i : Fin N) :
    let Y : Config N := if back then physical s s.b else refStep s false s.b
    let c := coefficient s.δ s.σ back ell bound s.f s.φ s.a s.b Y Finset.univ i
    (c.2 = 0 → ‖scaledError s back (stepFinish s back) i - c.1‖ ≤ stepRemainder s back i) ∧
    (c.2 ≠ 0 → ell ≤ ‖c‖) := by
  intro Y c
  let J := Finset.univ.filter (fun j : Fin N=>j≠i)
  let A := fun j=>impulseAtEnd s.δ s.σ N back s.f s.φ s.a s.b (Y i) (Y j)
  let W := fun j=>clipImpulse ell bound (A j)
  have hc : c=∑ j∈J,W j := rfl
  have hflag (j : Fin N) : (W j).2=0 ∨ (W j).2=ell := (clip_bounds ell bound hell.le hbound (A j)).2.1
  have hnon (j : Fin N) : 0≤(W j).2 := by rcases hflag j with h|h <;> rw [h] <;> linarith
  have hc₂ : c.2=∑ j∈J,(W j).2 := by rw [hc,Prod.snd_sum]
  constructor
  · intro hzero
    have hall (j : Fin N) (hj : j∈J) : (W j).2=0 := by
      have h := Finset.single_le_sum (f:=fun j=>(W j).2) (fun j _=>hnon j) hj
      rw [← hc₂,hzero] at h
      exact le_antisymm h (hnon j)
    have hW (j : Fin N) (hj : j∈J) : W j=(A j,0) := by
      unfold W clipImpulse
      split_ifs with h
      · rfl
      · have hh := hall j hj
        unfold W clipImpulse at hh
        rw [if_neg h] at hh
        exact (hell.ne' hh).elim
    have hc₁ : c.1=∑ j∈J,A j := by
      rw [hc,Finset.sum_congr rfl hW,Prod.fst_sum]
    have hA (j : Fin N) (hj : j∈J) : A j=fullImpulse s back i j := by
      have hi : i≠j := (Finset.mem_filter.mp hj).2.symm
      have h := impulse_eq_fullImpulse T pad Cdata cdata s hRD hTR ha hb back i j hi
      cases back <;> simpa [A,Y] using h
    rw [hc₁,Finset.sum_congr rfl hA]
    unfold stepRemainder
    have he : (∑ j∈J,fullImpulse s back i j)=∑ j,fullImpulse s back i j := by
      apply Finset.sum_subset (Finset.subset_univ J)
      intro j hj hnot
      have he : j=i := by simpa [J] using hnot
      simp [fullImpulse,he]
    rw [he]
  · intro hne
    obtain ⟨j,hj,hn⟩ : ∃ j∈J,(W j).2≠0 := by
      by_contra! hh
      exact hne (hc₂.trans (Finset.sum_eq_zero hh))
    have he : (W j).2=ell := (hflag j).resolve_left hn
    have hh := Finset.single_le_sum (f:=fun j=>(W j).2) (fun j _=>hnon j) hj
    rw [he,← hc₂] at hh
    exact hh.trans ((le_abs_self c.2).trans (le_max_right _ _))

end RepulsiveChaos.RestartRest
