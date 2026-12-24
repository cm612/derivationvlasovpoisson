module

public import RepulsiveChaos.Final.Example.Datum

/-!
# Non-stationarity of the example (FE7)

If `f t = f 0` on `(0,T]` then the equation at `t = 0` gives `E f 0 x = -x` (repulsive sign), which
contradicts the bound `‖E f 0 x‖ ≤ C` of `RepulsiveData`.
-/

@[expose] public section

namespace RepulsiveChaos.FinalProofs

open MeasureTheory Set Filter

/-- (FE7) Non-stationarity of the example. -/
theorem example_nonstationary {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (h0 : f 0 = exampleDensity) :
    ∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z := by
  by_contra hcon
  have hconst : ∀ t ∈ Ioc 0 T, ∀ z, f t z = f 0 z := by
    intro t ht z
    by_contra hne
    exact hcon ⟨t, ht, z, hne⟩
  have hT : 0 < T := hf.T_pos
  have hpad : 0 < pad := hf.pad_pos
  have h0mem : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hU : ∀ z : Phase, DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, z) := by
    intro z
    have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
    have hmem : ((0:ℝ), z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨h0mem, mem_univ _⟩
    exact ((hf.smooth.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by norm_num))
  -- the time derivative at 0 vanishes
  have hdt : ∀ z : Phase, fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, z) (1, 0) = 0 := by
    intro z
    have hline : HasDerivAt (fun t : ℝ => ((t, z) : ℝ × Phase)) ((1:ℝ), (0:Phase)) 0 :=
      (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
    have hg : HasDerivAt (fun t : ℝ => f t z)
        (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, z) (1, 0)) 0 :=
      (hU z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h2 : HasDerivWithinAt (fun t : ℝ => f t z) 0 (Ioi 0) 0 := by
      refine (hasDerivWithinAt_const (0:ℝ) (Ioi 0) (f 0 z)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      exact hconst t ⟨ht.1, ht.2.le⟩ z
    exact UniqueDiffWithinAt.eq_deriv (Ioi 0) (uniqueDiffWithinAt_Ioi 0) hg.hasDerivWithinAt h2
  -- the field is bounded at time 0
  have hbd : ∀ x : Pos, ‖RepulsiveChaos.E f 0 x‖ ≤ C := by
    intro x
    have hb := hf.field_score_derivatives 0 h0mem (x, 0) 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hb
    linarith [norm_nonneg (score f 0 (x, 0))]
  -- the equation at time 0 forces E f 0 x = -x
  have hspace : ∀ x : Pos, RepulsiveChaos.E f 0 x = -x := by
    intro x
    have key : ∀ u : Pos, inner ℝ x u + inner ℝ u (RepulsiveChaos.E f 0 x) = 0 := by
      intro u
      have heq := hf.equation 0 h0mem (x, u)
      have hsplit : fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, (x, u)) (1, (u, RepulsiveChaos.E f 0 x))
          = fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, (x, u)) (1, 0)
            + fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, (x, u)) (0, (u, RepulsiveChaos.E f 0 x)) := by
        rw [← map_add]
        congr 1
        ext <;> simp
      have hsp0 : fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, (x, u)) (0, (u, RepulsiveChaos.E f 0 x)) = 0 := by
        have h' : fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, (x, u)) (1, (u, RepulsiveChaos.E f 0 x)) = 0 := heq
        rw [hsplit, hdt] at h'
        simpa using h'
      -- the derivative along the spatial direction is the derivative of exampleDensity
      have hline2 : HasDerivAt (fun s : ℝ => ((0:ℝ), (x, u) + s • (u, RepulsiveChaos.E f 0 x)))
          ((0:ℝ), (u, RepulsiveChaos.E f 0 x)) 0 := by
        have h3 : HasDerivAt (fun s : ℝ => (x, u) + s • (u, RepulsiveChaos.E f 0 x))
            (u, RepulsiveChaos.E f 0 x) 0 := by
          have := ((hasDerivAt_id' (0:ℝ)).smul_const (u, RepulsiveChaos.E f 0 x)).const_add (x, u)
          simpa using this
        exact (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk h3
      have hsp : HasDerivAt (fun s : ℝ => exampleDensity ((x, u) + s • (u, RepulsiveChaos.E f 0 x)))
          (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (0, (x, u)) (0, (u, RepulsiveChaos.E f 0 x))) 0 := by
        have hc := (hU (x, u)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline2 (by simp)
        have e : (fun s : ℝ => f 0 ((x, u) + s • (u, RepulsiveChaos.E f 0 x)))
            = fun s : ℝ => exampleDensity ((x, u) + s • (u, RepulsiveChaos.E f 0 x)) := by
          funext s; rw [h0]
        rw [← e]
        exact hc
      have hq : HasDerivAt (fun s : ℝ => exRoot ((x, u) + s • (u, RepulsiveChaos.E f 0 x)))
          (fderiv ℝ exRoot (x, u) (u, RepulsiveChaos.E f 0 x)) 0 := by
        have h3 : HasDerivAt (fun s : ℝ => (x, u) + s • (u, RepulsiveChaos.E f 0 x))
            (u, RepulsiveChaos.E f 0 x) 0 := by
          have := ((hasDerivAt_id' (0:ℝ)).smul_const (u, RepulsiveChaos.E f 0 x)).const_add (x, u)
          simpa using this
        exact (contDiff_exRoot.differentiable (by norm_num) (x, u)).hasFDerivAt.comp_hasDerivAt_of_eq
          0 h3 (by simp)
      have hexp := ((hq.neg).exp).div_const (∫ y, exampleShape y)
      have huniq := hsp.unique hexp
      rw [hsp0] at huniq
      simp only [Pi.neg_apply, zero_smul, add_zero] at huniq
      have hA : Real.exp (-exRoot (x, u)) / (∫ y, exampleShape y) ≠ 0 :=
        div_ne_zero (Real.exp_pos _).ne' exI_pos.ne'
      have hD : fderiv ℝ exRoot (x, u) (u, RepulsiveChaos.E f 0 x) = 0 := by
        have h4 : Real.exp (-exRoot (x, u)) / (∫ y, exampleShape y)
            * (-fderiv ℝ exRoot (x, u) (u, RepulsiveChaos.E f 0 x)) = 0 := by
          rw [div_mul_eq_mul_div, ← huniq]
        rcases mul_eq_zero.1 h4 with h | h
        · exact absurd h hA
        · linarith
      rw [fderiv_exRoot_apply] at hD
      have hr : exRoot (x, u) ≠ 0 := (exRoot_pos _).ne'
      rcases div_eq_zero_iff.1 hD with h | h
      · simpa using h
      · exact absurd h hr
    -- take u = x + E f 0 x
    have hu : inner ℝ (x + RepulsiveChaos.E f 0 x) (x + RepulsiveChaos.E f 0 x) = 0 := by
      have h := key (x + RepulsiveChaos.E f 0 x)
      have h2 : inner ℝ (x + RepulsiveChaos.E f 0 x) (x + RepulsiveChaos.E f 0 x)
          = inner ℝ x (x + RepulsiveChaos.E f 0 x) + inner ℝ (RepulsiveChaos.E f 0 x) (x + RepulsiveChaos.E f 0 x) :=
        inner_add_left x _ _
      have h3 : inner ℝ (RepulsiveChaos.E f 0 x) (x + RepulsiveChaos.E f 0 x)
          = inner ℝ (x + RepulsiveChaos.E f 0 x) (RepulsiveChaos.E f 0 x) :=
        real_inner_comm _ _
      linarith
    have hu0 : x + RepulsiveChaos.E f 0 x = 0 := inner_self_eq_zero.1 hu
    exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact hu0)
  obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ Pos C
  have h1 := hbd x
  rw [hspace x, norm_neg] at h1
  linarith

end RepulsiveChaos.FinalProofs
