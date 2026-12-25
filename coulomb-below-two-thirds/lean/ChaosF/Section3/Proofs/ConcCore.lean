module

public import ChaosF.Section3.Proofs.ConcBuild
public import ChaosF.Section3.Proofs.ConcCont
public import ChaosF.Section3.Proofs.ConcMono

/-! # Part F, Section 3: the deterministic core of `groups:conclusion` (prefix `cc_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- **Core of `groups:conclusion`.** For one history on one block, the outcomes of the tests (the push, mark, encounter and reach
statements, and the second forest estimate) give the count and the impulse bound at the end. -/
theorem cc_core (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H_hist : H.IsHistory D)
    (m₀ m : ℕ) (K Λ γ c : ℝ) (hγ : 0 < γ) (hγ4 : γ ≤ 4)
    (hk0 : 0 < D.k) (hk2 : 2 * (m₀ : ℝ) ≤ D.k)
    (hsize : ∀ i, i ∉ D.O → (D.grp i).card ≤ m₀)
    (hO0 : (D.O.card : ℝ) ≤ γ / 4 * D.k)
    (hc : 0 < c) (hεlt : (N : ℝ) ^ (-c) < 1)
    (hsmall : ((m₀ : ℝ) + 3) * (N : ℝ) ^ (-c) ≤ 3 / 4 * γ)
    (hforest : ForestOK₂ D.φ D.t₀ D.β D.k (D.γ 0) m m₀ K Λ γ)
    (hpush : ∀ n t, H.Prefix D n t → ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : ℕ → Finset VisitTest),
      (Ex.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (Aux.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m) ∧
        ForestLists N D.β D.k m K Λ lists ∧
        ∀ i < H.len, i ≤ n → H.time i ≤ t → H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
          ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar K (lists l) (D.grp (H.rep i)) v ∧
            (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2))
    (hmarks : ∀ n t, H.Prefix D n t → ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k)
    (henc : ∀ n t, H.Prefix D n t → ((H.enteredBy D (H.ByEncounter D) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k)
    (hreach : ∀ n t, H.Prefix D n t → H.Y D t ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N)) :
    ((H.before D H.len).card : ℝ) ≤ D.k ∧ H.Y D D.tf ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N) := by
  have hsH : 0 < sc eH N := cc_sc_pos _ _ (by omega)
  have hsd : 0 ≤ sc eds N := cc_sc_nonneg _ _
  have hmin0 : 0 ≤ min (sc eH N) (sc eds N) := le_min hsH.le hsd
  have hmin_le : min (sc eH N) (sc eds N) ≤ sc eH N := min_le_left _ _
  have hε0 : 0 ≤ (N : ℝ) ^ (-c) := cc_sc_nonneg _ _
  set ε := (N : ℝ) ^ (-c) with hεdef
  set c₀ := ε * D.k * min (sc eH N) (sc eds N) with hc₀def
  set K0 := D.k * sc eH N with hK0def
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hc₀K : c₀ < K0 := by
    have h1 : c₀ ≤ ε * D.k * sc eH N := by
      rw [hc₀def]
      exact mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hε0 hk0.le)
    have h2 : ε * D.k * sc eH N < D.k * sc eH N := by
      have : ε * (D.k * sc eH N) < 1 * (D.k * sc eH N) :=
        mul_lt_mul_of_pos_right hεlt (mul_pos hk0 hsH)
      nlinarith
    linarith
  have hK0pos : 0 < K0 := by positivity
  have hcont := cc_Y_contOn D H hD hN H_hist
  -- the reach bound in the form used by the continuity argument
  have hreach' : ∀ t ∈ Icc 0 D.tf, ((H.before D (cc_cnt H t)).card : ℝ) ≤ D.k → H.Y D t ≤ K0 → H.Y D t ≤ c₀ := by
    intro t ht hcard hY
    have hP : H.Prefix D (cc_cnt H t) t :=
      ⟨cc_current_cnt D H H_hist ht, hcard, hY⟩
    exact hreach _ _ hP
  by_cases hcase : ((H.before D H.len).card : ℝ) ≤ D.k
  · refine ⟨hcase, ?_⟩
    exact cc_cont_Y D H hcont D.k K0 c₀ (by positivity) hc₀0 hc₀K hreach' H.len le_rfl hcase D.tf
      ⟨hD.range.1, le_rfl⟩ (fun h => absurd h (lt_irrefl _))
  exfalso
  push_neg at hcase
  have hex : ∃ m', D.k < ((H.before D m').card : ℝ) := ⟨H.len, hcase⟩
  have hm₁ := Nat.find_spec hex
  have hm₁min : ∀ m' < Nat.find hex, ((H.before D m').card : ℝ) ≤ D.k :=
    fun m' hm' => not_lt.1 (Nat.find_min hex hm')
  have hm₁len : Nat.find hex ≤ H.len := Nat.find_min' hex hcase
  have hO0k : ((D.O.card : ℕ) : ℝ) ≤ D.k := by
    have : (0 : ℝ) ≤ D.k := hk0.le
    nlinarith
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    have := hm₁
    rw [h0] at this
    have hb0 : H.before D 0 = D.O := by
      unfold Entries.before; simp
    rw [hb0] at this
    linarith
  obtain ⟨N₁, hN₁⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hbefN : ((H.before D N₁).card : ℝ) ≤ D.k := hm₁min N₁ (by omega)
  have hgt : D.k < ((H.before D (N₁ + 1)).card : ℝ) := by
    have h' := hm₁
    rw [hN₁] at h'
    exact h'
  have hlt : N₁ < H.len := by omega
  have hsucc := cc_card_before_succ D H N₁ hlt m₀
    (fun x hx => (cc_mem_before D H N₁ x).2 (Or.inl hx)) (H_hist.new N₁ hlt) hsize
  have hk1 : D.k / 2 ≤ ((H.before D N₁).card : ℝ) := by linarith
  have hT' : H.time N₁ ∈ Icc 0 D.tf := H_hist.range N₁ hlt
  have hYN : H.Y D (H.time N₁) ≤ c₀ :=
    cc_cont_Y D H hcont D.k K0 c₀ hK0pos hc₀0 hc₀K hreach' N₁ hlt.le hbefN (H.time N₁) hT' (fun _ => le_rfl)
  have hPre : H.Prefix D N₁ (H.time N₁) := by
    refine ⟨⟨hlt.le, hT'.1, hT'.2, fun i hi => H_hist.mono i N₁ hi.le hlt, fun _ => le_rfl⟩, hbefN, ?_⟩
    linarith
  obtain ⟨Ex, Aux, lists, hEx, hAuxc, hAuxn, hL, hpushP⟩ := hpush N₁ (H.time N₁) hPre
  obtain ⟨n', T', R, hB, hRsub⟩ := cc_build D H H_hist hD.omitted m₀ m K lists Ex Aux N₁ hlt.le hsize hAuxn
    (fun i hi hP => hpushP i (by omega) hi.le (H_hist.mono i N₁ hi.le hlt) hP)
  have hfor := hforest lists hL (H.before D N₁) R Aux n' T' hB hk1 (by exact_mod_cast hbefN)
  have hRcard : (R.card : ℝ) ≤ (D.O.card : ℝ) + ((H.enteredBy D (H.ByMark D) N₁).card : ℝ) +
      ((H.enteredBy D (H.ByEncounter D) N₁).card : ℝ) + (Ex.card : ℝ) := by
    have h1 := Finset.card_le_card hRsub
    have h2 := Finset.card_union_le (D.O ∪ H.enteredBy D (H.ByMark D) N₁ ∪ H.enteredBy D (H.ByEncounter D) N₁) Ex
    have h3 := Finset.card_union_le (D.O ∪ H.enteredBy D (H.ByMark D) N₁) (H.enteredBy D (H.ByEncounter D) N₁)
    have h4 := Finset.card_union_le D.O (H.enteredBy D (H.ByMark D) N₁)
    have : R.card ≤ D.O.card + (H.enteredBy D (H.ByMark D) N₁).card + (H.enteredBy D (H.ByEncounter D) N₁).card + Ex.card := by
      omega
    exact_mod_cast this
  have hA := cc_enteredBy_mark_card D H H_hist hD.omitted m₀ hsize hlt.le (fun i hi => H_hist.mono i N₁ hi.le hlt)
  have hMle : ((Finset.univ.filter fun j => H.Marked D N₁ (H.time N₁) j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k :=
    hmarks N₁ (H.time N₁) hPre
  have hMle' := mul_le_mul_of_nonneg_left hMle (Nat.cast_nonneg (α := ℝ) m₀)
  have hE := henc N₁ (H.time N₁) hPre
  have hprod : ((m₀ : ℝ) + 3) * (N : ℝ) ^ (-c) * D.k ≤ 3 / 4 * γ * D.k :=
    mul_le_mul_of_nonneg_right hsmall hk0.le
  have hexp1 : ((m₀ : ℝ) + 3) * (N : ℝ) ^ (-c) * D.k = (m₀ : ℝ) * ((N : ℝ) ^ (-c) * D.k) + 3 * ((N : ℝ) ^ (-c) * D.k) := by ring
  have hexp2 : γ / 4 * D.k = 1 / 4 * (γ * D.k) := by ring
  have hexp3 : 3 / 4 * γ * D.k = 3 / 4 * (γ * D.k) := by ring
  linarith

end ChaosF.Proofs
