module

public import ChaosF.Section3.Proofs.RfDefs
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.Proofs.MxPath

/-! # Part F, Section 3: families of weighted tubes (FILE RfFam, prefix `rf_`)

Concatenation of dominating families over adjacent time windows. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The integrand of `shellImpulse` is integrable on the block. -/
lemma rf_shell_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (U : ℝ) (j : Fin N) :
    IntegrableOn (fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
      U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U), D.F u i j) (Icc 0 D.tf) := by
  have hbar : ContinuousOn (fun u => (D.bar u j).2) (Icc 0 D.tf) := fun u hu =>
    (mx_bar_snd_hasDeriv D hD hpad j hu).continuousAt.continuousWithinAt
  have hr : ∀ i, ContinuousOn (fun u => D.r u i j) (Icc 0 D.tf) := fun i =>
    ((phys_gamma D hD i).sub (phys_gamma D hD j)).norm
  have hw : ∀ i, ContinuousOn (fun u => ‖(D.γ u i).2 - (D.bar u j).2‖) (Icc 0 D.tf) := fun i =>
    ((phys_vel D hD i).sub hbar).norm
  have hm : ∀ i, MeasurableSet (Icc 0 D.tf ∩ {u | i ∈ H.cur D u ∧ (D.r u i j ≤ D.bj j ∧
      U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U)}) := by
    intro i
    have h1 := ((hr i).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := D.bj j))).measurableSet
    have h2 := ((hw i).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := U / 2))).measurableSet
    have h3 := ((hw i).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 2 * U))).measurableSet
    refine (((mem_cur_meas D H i).inter h1).inter (h2.inter h3)).congr ?_
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, mem_Ici]
    tauto
  have e : (fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
      U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U), D.F u i j) =
      fun u => ∑ i : Fin N, if i ∈ H.cur D u ∧ (D.r u i j ≤ D.bj j ∧
      U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U) then D.F u i j else 0 := by
    funext u
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  rw [e]
  refine integrable_finsetSum _ fun i _ => ?_
  have hI : IntegrableOn (fun u => D.F u i j) (Icc 0 D.tf) volume :=
    ContinuousOn.integrableOn_Icc (phys_F D hD hN i j)
  refine (hI.indicator (hm i)).congr_fun ?_ measurableSet_Icc
  intro u hu
  by_cases h : i ∈ H.cur D u ∧ (D.r u i j ≤ D.bj j ∧
    U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U)
  · rw [Set.indicator_of_mem (show u ∈ Icc 0 D.tf ∩ _ from ⟨hu, h⟩)]
    exact (ite_eq_left h).symm
  · rw [Set.indicator_of_notMem (s := Icc 0 D.tf ∩ {u | i ∈ H.cur D u ∧ (D.r u i j ≤ D.bj j ∧ U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U)}) (fun h' => h h'.2)]
    exact (ite_eq_right h).symm

/-- Additivity of `shellImpulse` on the block. -/
lemma rf_shell_add (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (U : ℝ) (j : Fin N) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ D.tf) :
    H.shellImpulse D U a c j = H.shellImpulse D U a b j + H.shellImpulse D U b c j := by
  have h := rf_shell_int D hD hN hpad H U j
  have hi : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ D.tf → IntervalIntegrable
      (fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
      U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U), D.F u i j) volume x y := by
    intro x y hx hxy hy
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
    exact h.mono_set (Icc_subset_Icc hx hy)
  unfold Entries.shellImpulse
  rw [intervalIntegral.integral_add_adjacent_intervals (hi a b ha hab (hbc.trans hc))
    (hi b c (ha.trans hab) hbc hc)]

variable {D : Block N} {H : Entries N} {K' U len W' M bound α β γ : ℝ}

/-- A window of length zero. -/
lemma rf_Fam_point (hb : 0 ≤ bound) : rf_Fam D H K' U len W' M bound α α := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun e => e.elim0, by simpa using hb, fun j _ t₁ ht₁ t₂ ht₂ _ => ?_⟩
  have h1 : t₁ = α := le_antisymm ht₁.2 ht₁.1
  have h2 : t₂ = α := le_antisymm ht₂.2 (h1 ▸ ht₂.1)
  subst h1 h2
  simp [Entries.shellImpulse]

/-- An empty window. -/
lemma rf_Fam_empty (hb : 0 ≤ bound) (h : β < α) : rf_Fam D H K' U len W' M bound α β := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun e => e.elim0, by simpa using hb, fun j _ t₁ ht₁ t₂ _ _ => ?_⟩
  exact absurd (ht₁.1.trans ht₁.2) (not_le.2 h)

/-- Change of the constants. -/
lemma rf_Fam_mono {K₁ K₂ X M' bound' α' β' : ℝ} (h : rf_Fam D H K₁ U len (K₁ * X) M bound α β)
    (hK : K₁ ≤ K₂) (hX : 0 ≤ X) (hU : 0 ≤ U) (hM : M ≤ M') (hb : bound ≤ bound') (hα : α ≤ α') (hβ : β' ≤ β) :
    rf_Fam D H K₂ U len (K₂ * X) M' bound' α' β' := by
  obtain ⟨n', τ, ω, h1, h2, h3⟩ := h
  refine ⟨n', fun e => ⟨(τ e).path, (τ e).start, (τ e).len, K₂ * X, (τ e).U⟩, ω, fun e => ?_, h2.trans hb, ?_⟩
  · obtain ⟨hω, ⟨z, hz, hp⟩, hs, hsl, hl, -, hu⟩ := h1 e
    exact ⟨hω, ⟨z, hz.trans hM, hp⟩, hs, hsl, hl, rfl, hu⟩
  · intro j hj t₁ ht₁ t₂ ht₂ hte
    refine (h3 j hj t₁ ⟨hα.trans ht₁.1, ht₁.2.trans hβ⟩ t₂ ⟨ht₂.1, ht₂.2.trans hβ⟩ hte).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => (h1 e).1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨u, hu, hhit⟩ := he
    obtain ⟨-, -, -, -, -, hB, hUe⟩ := h1 e
    refine ⟨u, hu, hhit.1, hhit.2.1.trans ?_, hhit.2.2.trans ?_⟩
    · show (τ e).B ≤ K₂ * X
      rw [hB]; exact mul_le_mul_of_nonneg_right hK hX
    · show K₁ * (τ e).U ≤ K₂ * (τ e).U
      rw [hUe]; exact mul_le_mul_of_nonneg_right hK hU

/-- Adjacent windows. -/
lemma rf_Fam_append {b₁ b₂ : ℝ} (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad)
    (h₁ : rf_Fam D H K' U len W' M b₁ α β) (h₂ : rf_Fam D H K' U len W' M b₂ β γ)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hγ : γ ≤ D.tf) :
    rf_Fam D H K' U len W' M (b₁ + b₂) α γ := by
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
    set S₁ := Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, (τ₁ e).Hit D.φ D.t₀ K' u (D.γ 0 j)) with hS₁
    set S₂ := Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, (τ₂ e).Hit D.φ D.t₀ K' u (D.γ 0 j)) with hS₂
    have hsum : ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂,
        (Fin.append τ₁ τ₂ e).Hit D.φ D.t₀ K' u (D.γ 0 j)), Fin.append ω₁ ω₂ e = ∑ e ∈ S₁, ω₁ e + ∑ e ∈ S₂, ω₂ e := by
      rw [hS₁, hS₂, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    have n1 : 0 ≤ ∑ e ∈ S₁, ω₁ e := Finset.sum_nonneg fun e _ => (p₁ e).1
    have n2 : 0 ≤ ∑ e ∈ S₂, ω₂ e := Finset.sum_nonneg fun e _ => (p₂ e).1
    rw [hsum]
    -- the two parts
    have part₁ : ∀ s ∈ Icc α β, ∀ s' ∈ Icc s β, s' ≤ H.entry D j → t₁ ≤ s → s' ≤ t₂ →
        H.shellImpulse D U s s' j ≤ ∑ e ∈ S₁, ω₁ e := by
      intro s hs s' hs' hse h1 h2
      refine (d₁ j hj s hs s' hs' hse).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => (p₁ e).1)
      simp only [hS₁, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨u, hu, hh⟩ := he
      exact ⟨u, ⟨h1.trans hu.1, hu.2.trans h2⟩, hh⟩
    have part₂ : ∀ s ∈ Icc β γ, ∀ s' ∈ Icc s γ, s' ≤ H.entry D j → t₁ ≤ s → s' ≤ t₂ →
        H.shellImpulse D U s s' j ≤ ∑ e ∈ S₂, ω₂ e := by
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
        rw [rf_shell_add D hD hN hpad H U j (hα.trans ht₁.1) h1β' hβ2 (ht₂.2.trans hγ)]
        linarith

/-- A chain of slabs of length `h` starting at `x`. -/
lemma rf_Fam_chain (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) {t h b x : ℝ}
    (ht : t ≤ D.tf) (hh : 0 ≤ h) (hb : 0 ≤ b) (hx : x ∈ Icc 0 t)
    (hS : ∀ σ ∈ Icc 0 t, rf_Fam D H K' U len W' M b σ (min t (σ + h))) :
    ∀ n : ℕ, rf_Fam D H K' U len W' M (n * b) x (min t (x + n * h)) := by
  intro n
  induction n with
  | zero =>
    have e : min t (x + ((0:ℕ):ℝ) * h) = x := by
      rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right hx.2]
    rw [e]
    exact rf_Fam_point (by simp)
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * b = n * b + b := by push_cast; ring
    have eh : x + ((n + 1 : ℕ) : ℝ) * h = (x + n * h) + h := by push_cast; ring
    rw [e, eh]
    have hxn : x ≤ x + n * h := le_add_of_nonneg_right (mul_nonneg n.cast_nonneg hh)
    by_cases hc : x + n * h ≤ t
    · rw [min_eq_right hc] at ih
      have h2 := hS (x + n * h) ⟨hx.1.trans hxn, hc⟩
      exact rf_Fam_append hD hN hpad ih h2 hx.1 hxn (le_min hc (le_add_of_nonneg_right hh))
        ((min_le_left _ _).trans ht)
    · have hc' : t ≤ x + n * h := (not_le.1 hc).le
      rw [min_eq_left hc'] at ih
      rw [min_eq_left (hc'.trans (le_add_of_nonneg_right hh))]
      obtain ⟨n', τ, ω, p, s, d⟩ := ih
      exact ⟨n', τ, ω, p, s.trans (le_add_of_nonneg_right hb), d⟩

end ChaosF.Proofs
