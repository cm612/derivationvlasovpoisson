module

public import ChaosF.Section9.Proofs.LngCCapDefs

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block Entries)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
variable {P : Pm} {D : Block N} {H : Entries N} {z U bound α β γ : ℝ} {m : ℕ}

private lemma lngC_cap_shell_add (D : Block N) (hD : S9.Physical D T pad f)
    (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N) (U : ℝ) (j : Fin N)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ D.tf) :
    shellB D H U a c j = shellB D H U a b j + shellB D H U b c j := by
  have hp : 0 < pad := hD.range.1.trans_lt hpad
  have hend : D.t₀ + D.tf < T + pad := add_lt_add_of_le_of_lt hD.start.2 hpad
  have h := lngC_shell_integrable D hD hN hp hend H U j ⟨ha.trans (hab.trans hbc), hc⟩
  have hi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ c) :
      IntervalIntegrable (lngC_shell D H U j) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (h.mono_set (Ioc_subset_Ioc hx hy))
  simp only [lngC_shell_eq]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi ha hab hbc)
    (hi (ha.trans hab) hbc le_rfl)).symm

/-- Enlarge the weight budget while keeping the same family. -/
theorem lngC_cap_mono {b b' : ℝ} (h : lngC_cap_Fam P D H z U m b α β)
    (hle : b ≤ b') : lngC_cap_Fam P D H z U m b' α β := by
  obtain ⟨n, τ, ω, hτ, hb, hcov⟩ := h
  exact ⟨n, τ, ω, hτ, hb.trans hle, hcov⟩

/-- A window of length zero. -/
lemma lngC_cap_point_fam (hb : 0 ≤ bound) : lngC_cap_Fam P D H z U m bound α α := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun e => e.elim0, by simpa using hb, fun j _ t₁ ht₁ t₂ ht₂ _ => ?_⟩
  have h1 : t₁ = α := le_antisymm ht₁.2 ht₁.1
  have h2 : t₂ = α := le_antisymm ht₂.2 (h1 ▸ ht₂.1)
  subst h1 h2
  simp [lngC_shell_eq]

/-- Adjacent windows. -/
lemma lngC_cap_append {b₁ b₂ : ℝ} (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad)
    (h₁ : lngC_cap_Fam P D H z U m b₁ α β) (h₂ : lngC_cap_Fam P D H z U m b₂ β γ)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hγ : γ ≤ D.tf) :
    lngC_cap_Fam P D H z U m (b₁ + b₂) α γ := by
  obtain ⟨n₁, τ₁, ω₁, p₁, s₁, d₁⟩ := h₁
  obtain ⟨n₂, τ₂, ω₂, p₂, s₂, d₂⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append τ₁ τ₂, Fin.append ω₁ ω₂, ?_, ?_, ?_⟩
  · intro e
    refine Fin.addCases (fun i => ?_) (fun i => ?_) e
    · simpa only [Fin.append_left] using p₁ i
    · simpa only [Fin.append_right] using p₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith
  · intro j hj t₁ ht₁ t₂ ht₂ hte
    set S₁ := Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, lngC_ShellTubeHit P D U j (τ₁ e) u) with hS₁
    set S₂ := Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, lngC_ShellTubeHit P D U j (τ₂ e) u) with hS₂
    have hsum : ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂,
        lngC_ShellTubeHit P D U j (Fin.append τ₁ τ₂ e) u), Fin.append ω₁ ω₂ e = ∑ e ∈ S₁, ω₁ e + ∑ e ∈ S₂, ω₂ e := by
      rw [hS₁, hS₂, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    have n1 : 0 ≤ ∑ e ∈ S₁, ω₁ e := Finset.sum_nonneg fun e _ => (p₁ e).1
    have n2 : 0 ≤ ∑ e ∈ S₂, ω₂ e := Finset.sum_nonneg fun e _ => (p₂ e).1
    rw [hsum]
    -- the two parts
    have part₁ : ∀ s ∈ Icc α β, ∀ s' ∈ Icc s β, s' ≤ entry D H j → t₁ ≤ s → s' ≤ t₂ →
        shellB D H U s s' j ≤ ∑ e ∈ S₁, ω₁ e := by
      intro s hs s' hs' hse h1 h2
      refine (d₁ j hj s hs s' hs' hse).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => (p₁ e).1)
      simp only [hS₁, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨u, hu, hh⟩ := he
      exact ⟨u, ⟨h1.trans hu.1, hu.2.trans h2⟩, hh⟩
    have part₂ : ∀ s ∈ Icc β γ, ∀ s' ∈ Icc s γ, s' ≤ entry D H j → t₁ ≤ s → s' ≤ t₂ →
        shellB D H U s s' j ≤ ∑ e ∈ S₂, ω₂ e := by
      intro s hs s' hs' hse h1 h2
      refine (d₂ j hj s hs s' hs' hse).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => (p₂ e).1)
      simp only [hS₂, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨u, hu, hh⟩ := he
      exact ⟨u, ⟨h1.trans hu.1, hu.2.trans h2⟩, hh⟩
    by_cases h2β : t₂ ≤ β
    · have := part₁ t₁ ⟨ht₁.1, ht₂.1.trans h2β⟩ t₂ ⟨ht₂.1, h2β⟩ hte le_rfl le_rfl
      linarith
    · have hβ2 : β ≤ t₂ := (not_le.1 h2β).le
      by_cases h1β : β ≤ t₁
      · have := part₂ t₁ ⟨h1β, ht₁.2⟩ t₂ ht₂ hte le_rfl le_rfl
        linarith
      · have h1β' : t₁ ≤ β := (not_le.1 h1β).le
        have A := part₁ t₁ ⟨ht₁.1, h1β'⟩ β ⟨h1β', le_rfl⟩ (hβ2.trans hte) le_rfl hβ2
        have B := part₂ β ⟨le_rfl, hβγ⟩ t₂ ⟨hβ2, ht₂.2⟩ hte h1β' le_rfl
        rw [lngC_cap_shell_add D hD hN hpad H U j (hα.trans ht₁.1) h1β' hβ2 (ht₂.2.trans hγ)]
        linarith

/-- A chain of slabs of length `h` starting at `x`. -/
lemma lngC_cap_chain (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) {t h b x : ℝ}
    (ht : t ≤ D.tf) (hh : 0 ≤ h) (hb : 0 ≤ b) (hx : x ∈ Icc 0 t)
    (hS : ∀ σ ∈ Icc 0 t, lngC_cap_Fam P D H z U m b σ (min t (σ + h))) :
    ∀ n : ℕ, lngC_cap_Fam P D H z U m (n * b) x (min t (x + n * h)) := by
  intro n
  induction n with
  | zero =>
    have e : min t (x + ((0:ℕ):ℝ) * h) = x := by
      rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right hx.2]
    rw [e]
    exact lngC_cap_point_fam (by simp)
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * b = n * b + b := by push_cast; ring
    have eh : x + ((n + 1 : ℕ) : ℝ) * h = (x + n * h) + h := by push_cast; ring
    rw [e, eh]
    have hxn : x ≤ x + n * h := le_add_of_nonneg_right (mul_nonneg n.cast_nonneg hh)
    by_cases hc : x + n * h ≤ t
    · rw [min_eq_right hc] at ih
      have h2 := hS (x + n * h) ⟨hx.1.trans hxn, hc⟩
      exact lngC_cap_append hD hN hpad ih h2 hx.1 hxn (le_min hc (le_add_of_nonneg_right hh))
        ((min_le_left _ _).trans ht)
    · have hc' : t ≤ x + n * h := (not_le.1 hc).le
      rw [min_eq_left hc'] at ih
      rw [min_eq_left (hc'.trans (le_add_of_nonneg_right hh))]
      exact lngC_cap_mono ih (le_add_of_nonneg_right hb)

end ChaosF.Proofs
