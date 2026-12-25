module

public import ChaosF.Section3.WorkDefs

/-! # Part F, Section 3: the large-centre estimates, the data on a shifted window (FILE MkLargeA, prefix `mkl_`)

`mkl_data`: if `Work.Data` holds on `[0,T]` for the fixed set `A`, then for `0 ≤ a ≤ b ≤ T` the shifted path `u ↦ γ (a+u)`
on `[0, b-a]` satisfies `Work.Data` again, with all labels of `A` present from time `0` (`entry = 0`) and with a speed unit
`U ≥ P.U` (the bounds `small` and `exterior` are monotone in `U`).  The time shift of the system is `mkl_system`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The derivative of a shifted path, `u ↦ g (a + u)`, within `s'`. -/
lemma mkl_deriv_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {d : F} {a : ℝ}
    {s s' : Set ℝ} {u : ℝ} (hg : HasDerivWithinAt g d s (a + u)) (hmap : ∀ x ∈ s', a + x ∈ s) :
    HasDerivWithinAt (fun x => g (a + x)) d s' u := by
  have h1 : HasDerivWithinAt (fun x => a + x) 1 s' u := (hasDerivWithinAt_id u s').const_add a
  have h2 := HasDerivWithinAt.scomp u hg h1 (fun x hx => hmap x hx)
  simpa [Function.comp_def] using h2

/-- A time shift of a system with zero external force is a system on the shifted window. -/
lemma mkl_system {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {T a t' : ℝ} {γ : ℝ → Config N}
    (h : Sparse.IsSystem ζ ε A 0 T γ (fun _ _ => 0)) (ha : 0 ≤ a) (_ht' : 0 ≤ t') (hat : a + t' ≤ T) :
    Sparse.IsSystem ζ ε A 0 t' (fun u => γ (a + u)) (fun _ _ => 0) := by
  have hsub : ∀ x ∈ Icc (0 : ℝ) t', a + x ∈ Icc (0 : ℝ) T := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun u hu i hi j hj hij => ?_, fun i hi u hu => ?_, fun i hi u hu => ?_, fun i _ => continuousOn_const⟩
  · exact h.distinct (a + u) (hsub u hu) i hi j hj hij
  · exact mkl_deriv_shift (h.position i hi (a + u) (hsub u hu)) hsub
  · have hv := mkl_deriv_shift (h.velocity i hi (a + u) (hsub u hu)) hsub
    simpa using hv

/-- **The shifted data** (`mkl_data`).  The speed unit is enlarged to `U ≥ P.U`, the window is `[0, b - a]`, the entry
times are all `0`, and the exterior bounds are inherited from the window `[0, T]`. -/
lemma mkl_data {ζ : ℝ → ℝ} {P : Work.Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {T : ℝ} (h : Work.Data ζ P Δ C₀ D A entry γ T) (hκ : P.κ = 0) (hC₀ : 0 ≤ C₀)
    {a b U : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hU : P.U ≤ U) (hUD : U ≤ (N : ℝ) ^ (D : ℝ))
    (hhor : b - a ≤ P.Th * (P.ε / U))
    (hint : IntervalIntegrable (fun u => ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖) volume 0 T) :
    Work.Data ζ ⟨U, P.ε, P.k, P.Th, 0⟩ Δ C₀ D A (fun _ => 0) (fun u => γ (a + u)) (b - a) := by
  have hU0 : 0 < U := lt_of_lt_of_le h.pos.1 hU
  have hk1 : 1 ≤ P.k := h.pos.2.2.1
  have hk0 : 0 ≤ P.k := by linarith
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hb0 : 0 ≤ b - a := by linarith
  -- the exterior bound on the window
  have key : ∫ u in (0 : ℝ)..(b - a), ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ (a + u)) i‖ ≤ C₀ * P.k * U := by
    have e1 : ∫ u in (0 : ℝ)..(b - a), ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ (a + u)) i‖ =
        ∫ u in a..b, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ := by
      have := intervalIntegral.integral_comp_add_left (fun u => ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖) a
        (a := 0) (b := b - a)
      simp only [add_zero, add_sub_cancel] at this
      exact this
    have e2 : ∫ u in a..b, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ ≤
        ∫ u in (0 : ℝ)..T, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ :=
      intervalIntegral.integral_mono_interval ha hab hbT
        (Filter.Eventually.of_forall fun u => Finset.sum_nonneg fun i _ => norm_nonneg _) hint
    have e3 := h.exterior
    have e4 : C₀ * P.k * P.U ≤ C₀ * P.k * U :=
      mul_le_mul_of_nonneg_left hU (mul_nonneg hC₀ hk0)
    rw [e1]
    linarith
  refine
    { pos := ⟨hU0, h.pos.2.1, hk1, le_rfl⟩
      poly := ⟨le_trans h.poly.1 hU, hUD, h.poly.2.2.1, h.poly.2.2.2⟩
      card := h.card
      small := ?_
      horizon := ⟨by linarith, hhor, h.horizon.2.2.1, h.horizon.2.2.2⟩
      system := mkl_system h.system ha hb0 (by linarith)
      box := ?_
      exterior := key
      exteriorB := ?_
      outside := ?_
      outside_small := ?_ }
  · have hdiv : charge N / P.ε / U ^ 2 ≤ charge N / P.ε / P.U ^ 2 :=
      div_le_div_of_nonneg_left (div_nonneg hc h.pos.2.1.le) (pow_pos h.pos.1 2) (pow_le_pow_left₀ h.pos.1.le hU 2)
    exact le_trans (mul_le_mul_of_nonneg_left hdiv hk0) h.small
  · intro i t ht
    exact h.box i (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hm : ∀ u ∈ Icc (0 : ℝ) (b - a), Sparse.members A (fun _ => 0) u = A :=
      fun u hu => Finset.filter_true_of_mem (fun i _ => hu.1)
    refine le_trans (le_of_eq ?_) key
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) (b - a) := by rwa [uIcc_of_le hb0] at hu
    simp only [hm u hu']
  · intro i hi t₁ ht₁ t₂ ht₂
    have h1 := h.outside i hi (a + t₁) ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩ (a + t₂)
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have e := intervalIntegral.integral_comp_add_left
      (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ A), ((1 + ‖(γ u i).1 - (γ u l).1‖ / P.ε) ^ 3)⁻¹) a
      (a := t₁) (b := t₂)
    refine le_trans (le_of_eq e) (le_of_le_of_eq h1 ?_)
    simp only [hκ, zero_mul, add_zero]
    ring_nf
  · show (0 : ℝ) * Real.sqrt (charge N / P.ε / U ^ 2) ≤ (N : ℝ) ^ (-Δ)
    rw [zero_mul]
    positivity

end ChaosF.Proofs
