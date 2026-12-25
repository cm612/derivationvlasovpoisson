module

public import ChaosF.Section9.Proofs.LngCShell
public import ChaosF.Section9.Proofs.LngCScales
public import ChaosF.Section9.Proofs.LngCAssemble

/-! Assemble local shell impulse estimates into the long-interval weighted tube list. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open S3 (Block Entries VisitTest sc eW)
open S9
open scoped BigOperators

/-- Geometry of a straight-line test in the shell list. -/
def lngC_ShellTubeOk {N : ℕ} (P : Pm) (z U : ℝ) (m₁ : ℕ) (τ : VisitTest) : Prop :=
  (∃ ζ : Phase, ‖ζ‖ ≤ (N : ℝ) ^ m₁ ∧ τ.path = fun u => (ζ.1 + u • ζ.2, ζ.2)) ∧
    0 ≤ τ.start ∧ τ.start + τ.len ≤ 3 * sc xT N ∧ τ.len = lngC_slabLen N z U ∧ τ.U = U ∧
      τ.B = P.Lv N * lngC_width N z U

/-- The hit is measured against the actual path at the time of the contribution. -/
def lngC_ShellTubeHit {N : ℕ} (P : Pm) (D : Block N) (U : ℝ) (i : Fin N)
    (τ : VisitTest) (u : ℝ) : Prop :=
  u ∈ Icc τ.start (τ.start + τ.len) ∧
    ‖(τ.path u).1 - (D.γ u i).1‖ ≤ τ.B ∧ ‖(τ.path u).2 - (D.γ u i).2‖ ≤ P.Lv N * U

private abbrev lngC_ShellQuery {N : ℕ} (D : Block N) (H : Entries N) (t : ℝ) :=
  {q : Fin N × ℝ × ℝ // q.1 ∉ D.O ∧ q.2.1 ∈ Icc 0 t ∧ q.2.2 ∈ Icc q.2.1 t ∧
    q.2.2 ≤ entry D H q.1}

private lemma lngC_shell_query_time {N : ℕ} {D : Block N} {H : Entries N} {t : ℝ}
    (q : lngC_ShellQuery D H t) : 0 ≤ q.val.2.1 ∧ q.val.2.1 ≤ q.val.2.2 ∧ q.val.2.2 ≤ t :=
  ⟨q.property.2.1.1, q.property.2.2.1.1, q.property.2.2.1.2⟩

/-- Local shell contributions with the stated geometry and weight budget imply the frozen tube conclusion. -/
theorem lngC_shell_assemble {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (P : Pm) (D : Block N) (H : Entries N) (n : ℕ) (t z U : ℝ) (m₁ : ℕ) (Cs : ℝ)
    (hN : 2 ≤ N) (hD : Physical D T pad f) (hpad : 0 < pad) (hend : D.t₀ + D.tf < T + pad)
    (hpre : Prefix D H Cs n t)
    (k : Fin (lngC_slabCount t (lngC_slabLen N z U)) → ℕ)
    (τ : ∀ j, Fin (k j) → VisitTest) (w : ∀ j, Fin (k j) → ℝ)
    (hok : ∀ j e, 0 ≤ w j e ∧ lngC_ShellTubeOk (N := N) P z U m₁ (τ j e))
    (hm : ∑ j, ∑ e, w j e ≤ P.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U))
    (g : Fin N → ∀ j, Fin (k j) → ℝ → ℝ)
    (hg : ∀ i, i ∉ D.O → ∀ j e, IntegrableOn (g i j e) (Ioc 0 t))
    (hn : ∀ i, i ∉ D.O → ∀ j e, ∀ u ∈ Ioc 0 t, 0 ≤ g i j e u)
    (hcap : ∀ i, i ∉ D.O → ∀ (j : Fin (lngC_slabCount t (lngC_slabLen N z U))) e,
      (∫ u in (j.val : ℝ) * lngC_slabLen N z U..
        min t ((j.val : ℝ) * lngC_slabLen N z U + lngC_slabLen N z U), g i j e u) ≤ w j e)
    (hloc : ∀ i, i ∉ D.O → ∀ (j : Fin (lngC_slabCount t (lngC_slabLen N z U))),
      ∀ u ∈ Ioc ((j.val : ℝ) * lngC_slabLen N z U)
          (min t ((j.val : ℝ) * lngC_slabLen N z U + lngC_slabLen N z U)),
        u ≤ entry D H i → lngC_shell D H U i u ≤ ∑ e, g i j e u ∧
          ∀ e, 0 < g i j e u → lngC_ShellTubeHit P D U i (τ j e) u) :
    ∃ (n' : ℕ) (τ' : Fin n' → VisitTest) (ω : Fin n' → ℝ),
      (∀ e, 0 ≤ ω e ∧ (∃ ζ : Phase, ‖ζ‖ ≤ (N : ℝ) ^ m₁ ∧
          (τ' e).path = fun u => (ζ.1 + u • ζ.2, ζ.2)) ∧
        0 ≤ (τ' e).start ∧ (τ' e).start + (τ' e).len ≤ 3 * sc xT N ∧
        (τ' e).len = sc (xT - z) N / max 1 U ∧ (τ' e).U = U ∧
        (τ' e).B = P.Lv N * (if logScale N ^ 4 * sc eW N ≤ U then sc (xT - 4 * z / 3 + eW) N
          else sc (xT - z) N * U / max 1 U)) ∧
      ∑ e, ω e ≤ P.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) ∧
      ∀ i, i ∉ D.O → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ entry D H i →
        shellB D H U t₁ t₂ i ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂,
          u ∈ Icc (τ' e).start ((τ' e).start + (τ' e).len) ∧
          ‖((τ' e).path u).1 - (D.γ u i).1‖ ≤ (τ' e).B ∧
          ‖((τ' e).path u).2 - (D.γ u i).2‖ ≤ P.Lv N * U), ω e := by
  let I := lngC_ShellQuery D H t
  have ht : t ∈ Icc 0 D.tf := ⟨hpre.1.2.1, hpre.1.2.2.1⟩
  obtain ⟨n', τ', ω, hok', hm', hbound⟩ := lngC_assemble (I := I) (lngC_slabLen_pos hN z U)
    (fun q => q.val.2.1) (fun q => q.val.2.2) lngC_shell_query_time
    (fun q => lngC_shell D H U q.val.1)
    (fun q => lngC_shell_integrable D hD hN hpad hend H U q.val.1 ht)
    (fun q u _ => lngC_shell_nonneg D H U q.val.1 u)
    k τ w (lngC_ShellTubeOk (N := N) P z U m₁) (fun q => lngC_ShellTubeHit P D U q.val.1) hok hm
    (fun q => g q.val.1) (fun q => hg q.val.1 q.property.1)
    (fun q => hn q.val.1 q.property.1) (fun q => hcap q.val.1 q.property.1)
    (fun q j u hu hq => hloc q.val.1 q.property.1 j u hu (hq.2.trans q.property.2.2.2))
  refine ⟨n', τ', ω, ?_, hm', ?_⟩
  · intro e
    simpa only [lngC_ShellTubeOk, lngC_slabLen, lngC_width] using hok' e
  · intro i hi t₁ ht₁ t₂ ht₂ hentry
    let q : I := ⟨(i, t₁, t₂), hi, ht₁, ht₂, hentry⟩
    rw [lngC_shell_eq]
    have hb := hbound q
    refine le_trans hb (le_of_eq ?_)
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

end ChaosF.Proofs
